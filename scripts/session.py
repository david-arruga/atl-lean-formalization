"""Record ATL sessions. No network calls, credentials or automatic pushes."""
import argparse
import collections
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import signal
import subprocess as sp
import time

ROOT = Path('sessions')
CURRENT = ROOT / 'current.json'
CHECKS = [('build', ['lake', 'build']),
          ('dependencies', ['lake', 'env', 'lean', 'checks/KernelDependencies.lean']),
          ('audit', ['lake', 'env', 'lean', 'Audit.lean']),
          ('replay', ['lake', 'env', 'leanchecker', '-v', 'ATL'])]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args):
    return sp.check_output(['git', *args], text=True).strip()


def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')


def age(stamp):
    return int((dt.datetime.now(dt.timezone.utc) - dt.datetime.fromisoformat(stamp)).total_seconds())


def atomic(path, content):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(content)
    os.replace(tmp, path)


def sources():
    # Fingerprint tracked inputs. Session records and narrative docs can change after checks.
    files = git('ls-files', '-s', '--', '*.lean', 'lean-toolchain', 'lakefile.toml',
                'lake-manifest.json', 'scripts/session.py')
    return hashlib.sha256(files.encode()).hexdigest()


def clean():
    require(not git('status', '--porcelain', '--untracked-files=all', '--', '.', ':(exclude)sessions'),
            'Commit a safe snapshot first. Keep unfinished changes in a separate worktree.')


def audit(text, source):
    requested = collections.Counter(re.findall(r"^#print axioms\s+(\S+)", source, re.M))
    reports = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text, re.M)
    names = collections.Counter(name for name, _ in reports)
    deps = {a.strip() for _, xs in reports for a in xs.split(',') if a.strip()}
    return dict(reports=len(reports), requested=sum(requested.values()),
                unexpected=sorted(deps - ALLOWED), complete=bool(requested) and names == requested)


def check(name, cmd, folder, timeout):
    log = folder / (name + '.log')
    start = time.monotonic()
    with log.open('wb') as out:
        try:
            proc = sp.Popen(cmd, stdout=out, stderr=sp.STDOUT, start_new_session=True)
            try:
                code = proc.wait(timeout=timeout)
            except sp.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                code = 124
        except OSError as exc:
            out.write(str(exc).encode())
            code = 127
    data = log.read_bytes()
    text = data.decode(errors='replace')
    info = dict(check=name, command=cmd, seconds=round(time.monotonic()-start, 3),
                exit=code, log_sha256=hashlib.sha256(data).hexdigest(),
                ok=code == 0 and 'declaration uses `sorry`' not in text)
    if name == 'dependencies':
        match = re.search(r'roots=([0-9]+), visited=([0-9]+), axioms=\[([^\]]*)\]', text)
        if match:
            info.update(roots=int(match[1]), visited=int(match[2]),
                        axioms=sorted(a.strip() for a in match[3].split(',') if a.strip()))
        info['ok'] &= bool(match and info['roots'] and info['visited'] >= info['roots']
                           and set(info['axioms']) <= ALLOWED)
    if name in ('audit','queries'):
        info.update(audit(text, Path('Audit.lean').read_text()))
        info['ok'] &= info['complete'] and not info['unexpected']
    if name in ('replay','module-replay'):
        modules = set(re.findall(r'^replaying (\S+)', text, re.M))
        info.update(modules=len(modules))
        info['ok'] &= cmd[-1] in modules
    print(json.dumps(info), flush=True)
    return info


def valid_checks(run):
    events = run['events']
    if run['state'] == 'checks-passed':
        events = events[:-1]
    if len(events) < len(CHECKS):
        return False
    for event, (name, cmd) in zip(events[-len(CHECKS):], CHECKS):
        r = event.get('result', {})
        if (event.get('inputs') != sources() or r.get('command') != cmd
                or r.get('exit') != 0 or r.get('ok') is not True):
            return False
        if name == 'audit' and (not r.get('complete') or r.get('unexpected') != []):
            return False
    return events[-1].get('verified') is True


def save(run, note, **extra):
    now = utc()
    previous = run['events'][-1]['at'] if run['events'] else now
    gap = age(previous)
    run['events'].append(dict(at=now, elapsed_s=age(run['start']), gap_s=gap, note=note,
                              source_tree=git('rev-parse','HEAD^{tree}'), **extra))
    run['max_gap_s'] = max(gap, run.get('max_gap_s', 0))
    data = json.dumps(run, indent=2, ensure_ascii=False) + '\n'
    atomic(ROOT / (run['id'] + '.json'), data)
    atomic(CURRENT, data)
    rows = ['# ATL session monitor', '', 'All timestamps are UTC. Elapsed time includes waits.',
            '', 'See the [protocol](../SESSION_PROTOCOL.md) and [scientific handoff](../ESTADO.md).',
            '', '| Last event | State | Minutes | Longest gap (min) | Goal | Evidence |', '|---|---|---:|---:|---|---|']
    for path in sorted(ROOT.glob('20*.json'), reverse=True)[:30]:
        item = json.loads(path.read_text())
        last = item['events'][-1]
        goal = item['goal'].replace('|', '/')
        rows.append(f"| {last['at']} | {item['state']} | {last['elapsed_s']/60:.1f} | {item['max_gap_s']/60:.1f} | {goal} | [record]({path.name}) |")
    rows += ['', '## Latest session', '', '| UTC | Elapsed (min) | Event |', '|---|---:|---|']
    for e in run['events']:
        rows.append(f"| {e['at']} | {e['elapsed_s']/60:.1f} | {e['note'].replace('|','/')} |")
    atomic(ROOT / 'README.md', '\n'.join(rows)+'\n')
    print(run['id'], run['state'], note, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['start','mark','focus','queries','checkpoint','verify','finish','blocked','recover','status'])
    parser.add_argument('note', nargs='?', default='')
    parser.add_argument('--module', help='ATL module to compile for a focused check')
    parser.add_argument('--base', help='Remote main SHA checked by operator')
    parser.add_argument('--tree', help='Remote tree SHA for an independently reconstructed checkout')
    parser.add_argument('--previous', help='Interrupted session ID, only after confirming termination')
    parser.add_argument('--timeout', type=int, default=1800, help='Total verification budget in seconds')
    args = parser.parse_args()
    require(Path(git('rev-parse','--show-toplevel')) == Path.cwd(), 'Run from repository root')
    private = Path(git('rev-parse','--git-path','atl-session'))
    private.mkdir(exist_ok=True)
    lock = (private / 'lock').open('w')
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise SystemExit('Another session command is running in this checkout')
    owner = private / 'owner'
    run = json.loads(CURRENT.read_text()) if CURRENT.exists() else None
    if run is not None:
        require(re.fullmatch(r'[0-9]{8}T[0-9]{6}-[0-9a-f]{8}', run.get('id','')), 'Invalid record ID')
        record = ROOT / (run['id']+'.json')
        require(record.is_file() and json.loads(record.read_text()) == run, 'Record mismatch')
    else:
        require(not any(ROOT.glob('20*.json')), 'Missing current record. Inspect Git history.')
    live = run and run['state'] == 'open'
    if args.action == 'status':
        if not run:
            print('No recorded session')
            return
        if run['state'] == 'focused-only':
            clean()
            require(run['events'][-1]['inputs'] == sources(), 'Inputs changed since focused check')
        if run['state'] == 'checks-passed':
            clean()
            require(valid_checks(run), 'Verification missing or sources changed since closure')
        gap = age(run['events'][-1]['at'])
        print(run['id'], run['state'], 'last event age (s)', gap, run['events'][-1]['note'])
        if live and (gap > 1200 or gap < 0):
            raise SystemExit('Inspect remote and scheduler before recovery')
        return
    require(args.note.strip() and len(args.note) <= 500 and '\n' not in args.note, 'Supply a brief public note')
    require(args.timeout > 0, 'Positive verification budget required')
    ROOT.mkdir(exist_ok=True)
    if args.action == 'start':
        require(not live, 'Unclosed run. Check the previous worker first.')
        require(re.fullmatch('[a-f0-9]{40}',args.base or ''), 'Supply checked remote main SHA')
        clean()
        require(not git('status','--porcelain','--','sessions'), 'Session files have local changes')
        tree = git('rev-parse','HEAD^{tree}')
        require(tree == args.tree if args.tree else git('rev-parse','HEAD') == args.base,
                'Wrong starting revision')
        stamp = utc()
        token = secrets.token_hex(24)
        atomic(owner, token)
        run = dict(id=stamp[:19].replace(':','').replace('-','')+'-'+secrets.token_hex(4),
                   start=stamp, state='open', base=args.base, base_tree=tree, goal=args.note,
                   owner_hash=hashlib.sha256(token.encode()).hexdigest(), events=[])
        save(run, 'Started', inputs=sources())
        return
    require(live, 'No open session')
    if args.action == 'recover':
        require(args.previous == run['id'], 'Identify the interrupted run explicitly')
        clean()
        save(dict(run,state='interrupted'), args.note)
        return
    require(owner.exists() and hashlib.sha256(owner.read_bytes()).hexdigest()==run['owner_hash'],
            'Different worker. Do not write to this session.')
    if args.action == 'blocked':
        save(dict(run,state='blocked'), args.note)
        return
    clean()
    fingerprint = sources()
    if args.action == 'mark':
        save(run, args.note, inputs=fingerprint)
    elif args.action == 'focus':
        require(re.fullmatch(r'ATL(?:[.][A-Za-z0-9_]+)+',args.module or ''), 'Specify --module ATL.…')
        folder = private / (run['id']+'-'+str(len(run['events'])))
        folder.mkdir(exist_ok=True)
        result = check('focus', ['lake','build',args.module], folder, args.timeout)
        clean()
        require(sources()==fingerprint, 'Inputs changed during verification')
        save(run, args.note + (' passed' if result['ok'] else ' failed'), inputs=fingerprint,
             result=result, verified=False)
        if not result['ok']:
            raise SystemExit(1)
    elif args.action == 'queries':
        folder = private / (run['id']+'-'+str(len(run['events'])))
        folder.mkdir(exist_ok=True)
        started = time.monotonic()
        build = check('build', ['lake','build'], folder, args.timeout)
        clean()
        require(sources()==fingerprint, 'Inputs changed during verification')
        save(run, 'Build before axiom queries', inputs=fingerprint, result=build, verified=False)
        remaining = args.timeout - (time.monotonic() - started)
        if not build['ok'] or remaining <= 0:
            raise SystemExit('Build failed or budget exhausted')
        source = Path('Audit.lean').read_text().splitlines()
        query_file = folder / 'Queries.lean'
        query_file.write_text(''.join(line + '\n' for line in source
                                     if line.startswith(('import ', '#print axioms '))))
        result = check('queries', ['lake','env','lean',str(query_file)],folder,remaining)
        clean()
        require(sources()==fingerprint, 'Inputs changed during verification')
        save(run, args.note + (' passed' if result['ok'] else ' failed') + ' (queries only)',
             inputs=fingerprint, result=result, verified=False)
        if not result['ok']:
            raise SystemExit(1)
    elif args.action == 'checkpoint':
        last = run['events'][-1]
        r = last.get('result', {})
        require(r.get('check') == 'focus' and r['ok'] and last['inputs'] == fingerprint,
                'Run focus on the intended module before checkpoint')
        module = r['command'][-1]
        folder = private / (run['id']+'-'+str(len(run['events'])))
        folder.mkdir(exist_ok=True)
        result = check('module-replay', ['lake','env','leanchecker','-v',module],folder,args.timeout)
        clean()
        require(sources()==fingerprint, 'Inputs changed during verification')
        if not result['ok']:
            save(run, 'Module replay failed', inputs=fingerprint, result=result, verified=False)
            raise SystemExit(1)
        save(dict(run,state='focused-only'), args.note, inputs=fingerprint, result=result, verified=False)
    elif args.action == 'verify':
        folder = private / (run['id']+'-'+str(len(run['events'])))
        folder.mkdir(exist_ok=True)
        save(run, 'Checking '+args.note, inputs=fingerprint, verified=False)
        deadline = time.monotonic()+args.timeout
        for name, cmd in CHECKS:
            remaining = deadline-time.monotonic()
            if remaining <= 0:
                save(run, 'Verification budget exhausted', verified=False)
                raise SystemExit(1)
            result = check(name, cmd, folder, remaining)
            clean()
            require(sources()==fingerprint, 'Inputs changed during verification')
            outcome = 'passed' if result['ok'] else 'failed'
            save(run, f"{name} {outcome} ({result['seconds']} s)", inputs=fingerprint,
                 result=result, verified=result['ok'] and name == CHECKS[-1][0])
            if not result['ok']:
                raise SystemExit(1)
    else:
        require(valid_checks(run),
                'Run verify successfully on the final inputs before finish')
        save(dict(run,state='checks-passed'), args.note, inputs=fingerprint)


if __name__ == '__main__':
    main()
