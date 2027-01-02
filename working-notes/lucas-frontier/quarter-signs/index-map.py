"""Generate the offline map from the same support inventory as the CSV."""
import json
import runpy
from pathlib import Path
here=Path(__file__).resolve().parent
c=runpy.run_path(str(here/'index-census.py'))
src=c['inventory']()
primes=sorted({p for n in src for p in c['support'](n)})
for n in range(31,1001):
    if c['odd'](n) not in src:primes.extend(c['support'](n))
page="""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Lucas indices · 31 to 1,000</title>
<style>
*{box-sizing:border-box}body{margin:0 auto;max-width:1090px;padding:4vw 3vw;background:#f7f6f1;color:#162f32;font:16px/1.5 system-ui}
h1{font:normal clamp(34px,6vw,61px)/1.08 Georgia;margin:16px 0}b{font-weight:650}p{max-width:78ch}
header{border-top:4px solid #116960;padding:14px 0 2px;letter-spacing:.14em;font-size:12px;font-weight:bold}
form{background:white;border:1px solid #d1dcd8;border-radius:12px;padding:16px;position:sticky;top:0;z-index:2}
input,button{font:inherit;border:1px solid #adbfbc;border-radius:5px;background:white;padding:6px 10px;color:inherit}
input{width:min(47vw,325px);font-variant-numeric:tabular-nums;margin:0 5px}button{cursor:pointer}form button{color:white;background:#163e42}
#result{display:block;margin-top:9px;font-size:14px}#legend{margin:18px 0;display:flex;flex-wrap:wrap;gap:12px;font-size:14px}
#legend span{border-radius:4px;padding:3px 8px}
#grid{display:grid;grid-template-columns:repeat(25,1fr);gap:3px}
#grid button{padding:5px 0;font:12px/1.35 ui-monospace,monospace;border:0}
.y{background:#d8eae3;color:#164f46}.n{background:#963a24;color:white}.r{background:#375b95;color:white}
#grid button:focus,#grid button:hover,#grid button[aria-current=true]{outline:2px solid #0f252b;outline-offset:1px}
#left button{margin:2px;font-size:14px;padding:4px 6px}
h2{font:normal 26px Georgia;margin-bottom:7px}footer{margin-top:25px;border-top:1px solid #b4c0bd;font-size:14px}
@media(max-width:810px){#grid{grid-template-columns:repeat(15,1fr)}}@media(max-width:510px){#grid{grid-template-columns:repeat(10,1fr)}form{padding:10px}#grid button{font-size:11px}body{font-size:14px}}
</style>
<header>LUCAS SEQUENCES &nbsp; / &nbsp; ODD MULTIPLICITY</header>
<h1 id="headline">Indices 31–1,000</h1>
<p>Coverage for every admissible coefficient pair, counting the project's paper proofs and computational certificates. These arguments still need review. A gap means that the inventory leaves the index unresolved.</p>
<form id="form"><label for="q">Index</label><input id="q" inputmode="numeric" value="679" maxlength="1000" required><button>Check</button><output id="result" aria-live="polite"></output></form>
<h2>Remaining gaps through 1,000</h2><div id="left"></div>
<div id="legend"><span class="y">Covered by drafts</span><span class="r">Recovered by another test</span><span class="n">Unresolved here</span></div>
<div id="grid"></div>
<footer><p>Choose a cell or enter an index above 30, up to 1,000 decimal digits. For larger indices this checks only the listed families, using the product of the distinct odd prime factors. For example, 4,803 and 9,606 have the same odd support. The separate Lean theorem for the remote tail starts beyond this input range.</p>
<p>Admissible pairs have coprime nonzero integer coefficients, distinct characteristic roots, and a root ratio that is not a root of unity. A witness is an odd prime outside the discriminant that first occurs at the indicated index with odd multiplicity.</p></footer>
<script>
const src=SUPPORTS, primes=PRIMES;
const get=id=>document.getElementById(id);
function lookup(n){
 let m=n, s=1n;
 if(n<=30n)return {msg:'Enter a positive integer greater than 30.'};
 while(m%2n===0n)m/=2n;
 for(let v of primes){
  let p=BigInt(v);
  if(m%p===0n){s*=p;while(m%p===0n)m/=p;}
  if(m===1n)break;
 }
 if(m!==1n)return {msg:'Outside this inventory. At least one odd prime factor is absent from the table.'};
 let source=src[s];
 return {source, msg:'Odd support '+s+'. '+(source?'Covered by the paper argument in '+source+'.':'Unresolved in this inventory.')};
}
function choose(value){
 get('q').value=value;
 let past=document.querySelector('[aria-current=true]');if(past)past.removeAttribute('aria-current');
 if(!/^[0-9]+$/.test(value)){get('result').textContent='Enter a positive whole number.';return;}
 let n=BigInt(value),hit=lookup(n),cell=get('c'+n);
 if(cell)cell.setAttribute('aria-current','true');
 get('result').textContent=hit.msg;
}
let total=0;
for(let i=31;i<=1000;i++){
 let hit=lookup(BigInt(i));
 if(hit.source)total++;
 let cell=document.createElement('button');
 cell.textContent=String(i);cell.title=hit.msg;
 cell.className=hit.source?(([709,827,853,937,941].includes(i)||['inertia-reduction','paired-core'].includes(hit.source))?'r':'y'):'n';
 cell.setAttribute('aria-label',i+' '+hit.msg);
 if(!hit.source){let copy=cell.cloneNode(true);copy.onclick=()=>choose(String(i));get('left').append(copy);}
 cell.id='c'+i;cell.onclick=()=>choose(String(i));get('grid').append(cell);
}
if(total===970)get('left').textContent='No gaps in this range under the cited paper arguments.';
get('headline').textContent=total+' of 970 indices covered';
get('form').onsubmit=e=>{e.preventDefault();choose(get('q').value.trim())};
choose('679');
</script></html>"""
(here/'index-map.html').write_text(page.replace('SUPPORTS',json.dumps(src)).replace('PRIMES',json.dumps(sorted(set(primes)))))
