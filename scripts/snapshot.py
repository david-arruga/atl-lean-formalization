"""Reconstruct an exact checkout from a GitHub recursive tree and cached Git blobs.

Run only inside a dedicated, newly initialized repository. No network or push.
The optional cache is a local Git repository. Supply missing bytes in a directory
outside this checkout, using the expected blob IDs as filenames.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess as sp
import sys


def git(*args, data=None):
    return sp.check_output(['git', *args],input=data).strip().decode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest',type=Path)
    parser.add_argument('--tree',required=True)
    parser.add_argument('--blobs',type=Path,required=True)
    parser.add_argument('--cache',type=Path)
    args = parser.parse_args()
    root = Path.cwd()
    if (Path(git('rev-parse','--show-toplevel')) != root or
            any(x.name != '.git' for x in root.iterdir())):
        sys.exit('Use a new empty repository')
    if git('for-each-ref') or git('ls-files'):
        sys.exit('Existing refs or index found')
    doc = json.loads(args.manifest.read_text())
    if not (doc.get('truncated') is False and doc['sha'] == args.tree and doc['tree']):
        sys.exit('Incomplete or mismatched tree')
    entries = []
    objects = {}
    for entry in doc['tree']:
        if entry['type'] == 'tree':
            continue
        path, mode, sha = entry['path'],entry['mode'],entry['sha']
        if (mode not in ('100644','100755') or entry['type'] != 'blob'
                or not re.fullmatch('[0-9a-f]{40}',sha)
                or any(c in path for c in '\0\n\r\t\\')
                or any(x.lower() in ('','.','..','.git') for x in path.split('/'))):
            sys.exit('Unsafe or unsupported tree entry')
        entries.append(f'{mode} {sha}\t{path}\n')
        objects[sha] = path

    def missing(repo):
        ids = ''.join(x+'\n' for x in objects).encode()
        out = git('-C',str(repo),'cat-file','--batch-check=%(objectname) %(objecttype)',data=ids)
        return {line.split()[0] for line in out.splitlines() if not line.endswith(' blob')}

    needed = missing(root)
    if args.cache:
        cached = needed - missing(args.cache)
        if cached:
            packed = sp.check_output(['git','-C',str(args.cache),'pack-objects','--stdout'],
                                      input=''.join(x+'\n' for x in cached).encode())
            git('unpack-objects','-q',data=packed)
    pending = {}
    for sha in sorted(missing(root)):
        file = args.blobs / sha
        if not file.is_file():
            pending[sha] = objects[sha]
        elif git('hash-object','-w','--stdin',data=file.read_bytes()) != sha:
            sys.exit('Blob mismatch for '+objects[sha])
    if pending:
        print(json.dumps(pending,indent=2))
        return 2
    git('update-index','--index-info',data=''.join(entries).encode())
    if git('write-tree') != args.tree:
        sys.exit('Tree mismatch. Discard only the temporary checkout.')
    git('checkout-index','-a')
    print('Exact tree', args.tree, len(entries), 'files')
    return 0


if __name__ == '__main__':
    sys.exit(main())
