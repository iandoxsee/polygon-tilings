"""Build the rational ABC dependency chain with disjoint Lean identifiers.

Use the original OpenAI math source (Apache 2.0, a2bbc6fd79ca59f967fa6599169d1e688ca75185).
Only imports and names are changed, to coexist with the LucasPrice integral
transport variant. Run in the pinned Lean environment with OAI dependencies.
"""
import os, re, sys, subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter

src,out=[Path(p).resolve() for p in sys.argv[1:3]]
prefix='OAI.NumberTheory.ABC.'
def read(n):
    return (src/(n.replace('.','/')+'.lean')).read_text()
deps={}
def visit(n):
    if n not in deps:
        deps[n]=[m for m in re.findall(r'^(?:public )?import (OAI\.NumberTheory\.ABC\.[\w.]+)',read(n),re.M)
                 if visit(m)]
    return n in (prefix+'Cost.Data',prefix+'Effective.Controlled') or bool(deps[n])
for goal in ['Effective.OneTarget','Effective.Rational.Deduction']:
    visit(prefix+goal)
deps={k:v for k,v in deps.items() if v or k in (prefix+'Cost.Data',prefix+'Effective.Controlled')}
names="""PriceJump Data Controlled NoTransport BoundSpec testSpec price_jump_of noTransport_of
Final small_step scene TailSpec TestSpec markingCost intercept threshold MarkedBound
boundSpec tailSpec prices price_jump no_transport markedBound obstruction height_gap
tall_height transfer_cost_le_card_primes Obstruction""".split()
token=re.compile(r'\b(?:'+'|'.join(names)+r')\b')
def adapt(n):
    lines=[]
    for line in read(n).splitlines(keepends=True):
        if re.match(r'^(?:public )?import ',line):
            for dep in deps[n]:
                if line.split()[-1]==dep:
                    line=line.replace(prefix,'Rational27.')
                    break
        else:
            line=token.sub(lambda m:m.group()+'R27',line)
        lines.append(line)
    return ''.join(lines)

os.environ['LEAN_PATH']=str(out)+':'+os.environ['LEAN_PATH']
def build(n):
    f=out/('Rational27/'+n[len(prefix):].replace('.','/')+'.lean')
    f.parent.mkdir(exist_ok=True,parents=True)
    s=adapt(n)
    if not f.exists() or f.read_text()!=s:
        f.write_text(s)
    o=f.with_suffix('.olean')
    if o.exists() and o.stat().st_mtime > f.stat().st_mtime and all(
        (out/('Rational27/'+m[len(prefix):].replace('.','/')+'.olean')).stat().st_mtime < o.stat().st_mtime for m in deps[n]):
        return
    print('Checking',n,flush=True)
    subprocess.run(['lean','-DwarningAsError=true','-o',str(o),str(f)],cwd=out,check=True)

order=TopologicalSorter(deps)
order.prepare()
with ThreadPoolExecutor(max_workers=4) as pool:
    while order.is_active():
        batch=order.get_ready()
        list(pool.map(build,batch))
        order.done(*batch)
print('Checked',len(deps),'modules')
