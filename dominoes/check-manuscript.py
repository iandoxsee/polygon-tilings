"""Replay the computations independently of any stored binaries.
Run python3 dominoes/check-manuscript.py from anywhere in the repository
using the corresponding relative path. Requires Node.js and GNU C++17.
"""
from pathlib import Path
import json
import re
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
expected = json.loads((here/"manuscript-output.json").read_text())
programs = ["directions","audit-paths","ambiguity","audit-ambiguity",
            "separate","audit-separate","verify53","replay53","cyclo","moments"]

def tokens(s):
    # Node versions can wrap lists differently.
    return re.findall(r"[\w]+|[^\s\w]",s)

with TemporaryDirectory() as tmp:
    binary = Path(tmp)/"cyclo-check"
    subprocess.run(["g++","-O3","-std=c++17",here/"cyclo-check.cpp","-o",binary],check=True)
    for name in programs:
        cmd = [binary] if name=="cyclo" else ["node",here/(name+".js")]
        out = subprocess.check_output(cmd,text=True,cwd=here)
        if tokens(out)!=tokens("\n".join(expected[name])):
            raise SystemExit("Unexpected output from "+name+"\n"+out)
        print(name,"PASS",flush=True)
