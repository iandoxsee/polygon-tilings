"""Audit the pinned input files and print their Mathlib imports for 'cache get'.

The import scanner is a cross-check. Lake and Lean determine the real dependencies.
"""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

RELEASE = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
root = Path(sys.argv[1]).resolve()
base = root / 'lean'
target = 'OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc'
seen, imports = {}, set()
paths = []
def git(*args):
    return subprocess.check_output(['git', '-C', root, *args]).decode().strip()

def collect(module):
    if not module.startswith('OAI.'):
        if module.startswith('Mathlib.'):
            imports.add(module)
        elif not (module == 'Lean' or module.startswith('Lean.')):
            raise ValueError(module)
        return
    if module in seen:
        return
    path = Path(module.replace('.', '/') + '.lean')
    src = (base/path).read_text()
    seen[module] = src.count('\n')
    paths.append('lean/' + str(path))
    code = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
    if re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|run_tac)\b', code):
        raise ValueError(f'review source manually: {module}')
    for sub in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)',
                          code, re.M):
        collect(sub)

if git('rev-parse', 'HEAD') != RELEASE:
    raise ValueError('Unexpected OpenAI checkout')
collect(target)
paths += ['lean/ComparatorChallenges/SharpHigherABC.' + ext for ext in ['lean','json']]
paths += ['lean/lean-toolchain', 'lean/lakefile.lean', 'lean/lake-manifest.json']
# Compare the raw bytes against the tagged Git tree even if the checkout is sparse.
entries = git('ls-tree', '-r', RELEASE, '--', *paths).splitlines()
if len(entries) != len(paths):
    raise ValueError('Missing Git tree entries')
for line in entries:
    meta, path = line.split('\t')
    blob = (root/path).read_bytes()
    if hashlib.sha1(f'blob {len(blob)}\0'.encode()+blob).hexdigest() != meta.split()[-1]:
        raise ValueError(f'Source drift: {path}')
print(f'{RELEASE}: {len(seen)} OpenAI modules, {sum(seen.values())} newlines, '
      f'{len(imports)} direct Mathlib imports. {len(entries)} blobs matched.', file=sys.stderr)
print(' '.join(sorted(imports)))

