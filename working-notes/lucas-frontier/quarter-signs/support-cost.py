"""Larger additive constant only at the two bases for each new support."""
from pathlib import Path
import runpy
test=runpy.run_path(str(Path(__file__).with_name("tail-cost.py")))
print("Squarefree odd support >= 651, both bases, C = 640")
test['run'](True)
