"""Send one enclosing coefficient region per index to the GMP checker."""
import runpy
from pathlib import Path
from contextlib import redirect_stdout
import sys
with redirect_stdout(sys.stderr):
    t=runpy.run_path(str(Path(__file__).with_name('tail-cost.py')))
for n,h in t['regions'](True):
    print(n, 2*t['cap'](h)+1, t['cap'](2*h), int(t['bounds'](h)[1]*1024)+1)
