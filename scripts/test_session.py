"""Offline regression tests with a temporary Git repository and a simulated Lake."""
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('session.py').resolve()


class Sessions(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git('init','-q')
        self.git('config','user.name','Local test')
        self.git('config','user.email','test@example.invalid')
        (self.root/'Audit.lean').write_text('#print axioms result\n')
        (self.root/'ATL.lean').write_text('-- example\n')
        (self.root/'scripts').mkdir()
        shutil.copy(SCRIPT,self.root/'scripts')
        self.commit()
        self.head = self.git('rev-parse','HEAD')
        self.bin = self.root/'.git'
        lake = self.bin/'lake'
        lake.write_text("""#!/bin/sh
case "$*" in
build) [ "$MODE" != timeout ] || sleep 10
       [ "$MODE" != broken ] || exit 1 ;;
'env lean checks/KernelDependencies.lean') echo 'roots=3, visited=4, axioms=[propext]' ;;
'build ATL.Test') exit 0 ;;
'env lean Audit.lean'|'env lean '*Queries.lean) [ "$MODE" != missing ] || exit 0
       echo "'result' depends on axioms: [${AXIOM:-propext}]" ;;
'env leanchecker -v ATL.Test') echo 'replaying ATL.Test' ;;
'env leanchecker -v ATL') echo 'replaying ATL'
       [ "$MODE" != replay ] || exit 1 ;;
*) exit 42 ;;
esac
""")
        lake.chmod(0o700)

    def git(self,*args):
        return sp.check_output(['git',*args],cwd=self.root,text=True).strip()

    def commit(self):
        self.git('add','.')
        self.git('commit','-qm','checkpoint')

    def call(self,*args,ok=True,**env):
        res = sp.run([sys.executable,'scripts/session.py',*args],cwd=self.root,
                     env=dict(os.environ,PATH=str(self.bin)+':'+os.environ['PATH'],**env),
                     text=True,capture_output=True,timeout=12)
        self.assertEqual(res.returncode==0,ok,(args,res.stdout,res.stderr))
        self.assertNotIn('Traceback',res.stderr)

    def start(self):
        self.call('start','Example','--base',self.head)

    def record(self):
        return json.loads((self.root/'sessions/current.json').read_text())

    def test_normal_handoff(self):
        self.start()
        self.call('mark','Lemma')
        self.call('focus','Lemma','--module','ATL.Test')
        self.call('finish','Focus only',ok=False)
        self.call('verify','Proof')
        self.call('finish','Next lemma')
        self.assertEqual(self.record()['state'],'checks-passed')
        self.call('status')
        self.commit()
        self.head = self.git('rev-parse','HEAD')
        self.start()
        self.assertEqual(len(list((self.root/'sessions').glob('20*.json'))),2)

    def test_stale_checkout_and_dirty_sources(self):
        self.call('start','Stale','--base','0'*40,ok=False)
        (self.root/'new.lean').touch()
        self.call('start','Dirty','--base',self.head,ok=False)

    def test_overlap_and_recovery(self):
        self.start()
        self.commit()
        self.call('start','Overlap','--base',self.git('rev-parse','HEAD'),ok=False)
        (self.bin/'atl-session/owner').unlink()
        self.call('mark','Wrong owner',ok=False)
        self.call('recover','Ended','--previous','wrong',ok=False)
        self.call('recover','Confirmed stopped','--previous',self.record()['id'])
        self.assertEqual(self.record()['state'],'interrupted')

    def test_fail_closed(self):
        self.start()
        self.call('finish','Premature',ok=False)
        for mode in ('broken','missing','replay','timeout','extra'):
            self.call('verify',mode,'--timeout','1',ok=False,MODE=mode,
                      AXIOM='sorryAx' if mode=='extra' else 'propext')
            self.assertFalse(self.record()['events'][-1]['verified'])
            self.call('finish','Premature',ok=False)
        self.call('blocked','Retry')
        self.assertEqual(self.record()['state'],'blocked')

    def test_corrupt_or_missing_current(self):
        self.start()
        current = self.root/'sessions/current.json'
        data = self.record()
        data['state'] = 'checks-passed'
        current.write_text(json.dumps(data))
        self.call('status',ok=False)
        current.unlink()
        self.call('status',ok=False)

    def test_expired_record(self):
        self.start()
        data = self.record()
        data['events'][-1]['at'] = '2000-01-01T00:00:00+00:00'
        for name in ('current',data['id']):
            (self.root/'sessions'/(name+'.json')).write_text(json.dumps(data))
        self.call('status',ok=False)
        self.assertEqual(self.record()['state'],'open')

    def test_fast_queries(self):
        self.start()
        self.call('queries','Early audit')
        self.assertEqual(self.record()['events'][-1]['result']['reports'],1)
        self.call('finish','Wrong promotion',ok=False)
        self.call('queries','Missing result',MODE='missing',ok=False)
        self.call('queries','Unexpected dependency',AXIOM='other',ok=False)

    def test_partial_checkpoint(self):
        self.start()
        self.call('checkpoint','Too early',ok=False)
        self.call('focus','Lemma','--module','ATL.Test')
        self.call('checkpoint','Pending full audit')
        self.call('status')
        self.assertEqual(self.record()['state'],'focused-only')
        self.assertFalse(self.record()['events'][-1]['verified'])
        self.call('finish','Wrong promotion',ok=False)

    def test_edit_after_checks(self):
        self.start()
        self.call('verify','Proof')
        (self.root/'ATL.lean').write_text('-- changed\n')
        self.call('finish','Dirty',ok=False)
        self.commit()
        self.call('finish','Stale evidence',ok=False)


if __name__ == '__main__':
    unittest.main()
