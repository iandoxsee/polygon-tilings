"""Derive and check an integral transport version of the one-target price proof.
Adapts Apache-2.0 sources from openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185.
Run with the pinned OAI lean directory and a clean output directory.
LEAN_PATH must already contain its compiled dependencies. Does not edit upstream files.
"""
import os,re,sys,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
src,out=map(lambda x:Path(x).resolve(),sys.argv[1:3])
prefix="OAI.NumberTheory.ABC."
goal=prefix+"Effective.Price.RepeatedTarget"
root=prefix+"Cost.Data"
def source(name):
    return (src/(name.replace('.','/')+'.lean')).read_text()
deps={}
def visit(n):
    if n not in deps:
        deps[n]=[]
        for x in re.findall(r'^.*?\bimport (OAI\.NumberTheory\.ABC\.[\w.]+)',source(n),re.M):
            if visit(x):deps[n].append(x)
    return n in (root,prefix+'Effective.Controlled') or bool(deps[n])
visit(goal)
deps={n:d for n,d in deps.items() if n in (root,prefix+'Effective.Controlled') or d}
def change(n):
    body=source(n)
    def rep(a,b):
        nonlocal body
        assert a in body,(n,a)
        body=body.replace(a,b)
    for dep in sorted(set(deps[n]),key=len,reverse=True):
        rep('import '+dep,'import '+dep.replace(prefix,'LucasPrice.'))
    if n.endswith(".Price.Obstruction"):rep("open ABC","open ABC NumberField")
    if n.endswith('.Controlled'):
        rep('height : d.h = P.height','''height : d.h none = P.height none
  floor (i) : P.height i ≤ d.h i
  gap (ℓ : P.primes) : P.σ.separation * d.h (some ℓ) ≤ d.h none''')
    if n==root:
        rep('Matrix D D ℤ','Matrix D D (𝓞 K)')
        rep(' : |(R i j y x : ℝ)|',' (v : InfinitePlace K) : v (R i j y x)')
        rep('Transport.red p (d.R i j)','(d.R i j).map red')
    if n.endswith('.Stack'):
        rep('(d.R i j (y j) (x j) : A)','f (d.R i j (y j) (x j))')
        rep('map_intCast, map_zero','map_zero')
    if n.endswith(('.RestoreResult','.TailResult','.TailSpec')):
        body=re.sub(r'Transport.red p \(d.R i ([jt])\)',r'(d.R i \1).map r.red',body)
    tp='OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.'
    if n.endswith('.StackBoundApply'):
        start,end='private def transport (','private lemma block ('
        other=source(tp+'UniformBounds')
        body=body[:body.index(start)]+other[other.index(start):other.index(end)]+body[body.index('omit [NumberField K] in',body.index(start)):]
    if n.endswith('.MarkedResult'):
        rep("module\n","module\nimport OAI.NumberTheory.Transcendence.Arith.Place.Value\n")
        other=source(tp+'DistinguishedTerm')
        body=body[:body.index('/-- Integer transport')]+other[other.index('lemma abv_le {x'):other.index('/-- Multiplying the transport')]+body[body.index('/-- Multiplying the transport'):]
    if n.endswith(('.Price.Obstruction','.RepeatedTarget')):
        rep('Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)',
            '∀ y x, (ℓ.val : 𝓞 K) ∣ d.R none j y x - d.R (some ℓ) j y x')
    if n==goal:
        rep('  rw [hc.height]\n  exact tall_height','  apply le_trans _ (hc.floor _)\n  exact tall_height')
        rep('rw [target, hc.height]\n    cases','rw [target]\n    cases')
        rep('exact height_gap p ℓ','exact hc.gap ℓ')
        rep('((map_intCast φ _).symm.trans (hR j _ _)).trans (map_intCast φ _)','hR j _ _')
        body=body[:body.index('    have hR : (d.R')]+ '    exact hr j y z\n\n'+body[body.index('/-- Tall enough'):]
        body+='\n#print axioms OAI.NumberTheory.ABC.Effective.Price.obstruction\n'
    return body
os.environ['LEAN_PATH']=os.pathsep.join([str(out)]+[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x])
def build(n):
    a=out/(n.replace(prefix,"LucasPrice.").replace('.','/')+'.lean')
    a.parent.mkdir(parents=True,exist_ok=True)
    content=change(n)
    o=a.with_suffix('.olean')
    a.write_text(content)
    r=subprocess.run(['lean','-o',str(o),str(a)],cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    a.with_suffix('.log').write_text(r.stdout)
    if r.returncode or 'sorryAx' in r.stdout or 'declaration uses ' in r.stdout:
        print(r.stdout[:3200],flush=True)
        raise RuntimeError(n)
    print(n,flush=True)
    if n==goal:
        assert '[propext, Classical.choice, Quot.sound]' in r.stdout
        print(r.stdout.strip())
print('Modules',len(deps),flush=True)
g=TopologicalSorter(deps)
g.prepare()
with ThreadPoolExecutor(max_workers=2) as pool:
    while g:
        group=g.get_ready()
        list(pool.map(build,group))
        g.done(*group)
