"""Extract the pinned comparator statement in an independent namespace."""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
start = "namespace OAI.NumberTheory.Vojta\n"
end = " := by\n  sorry"
assert source.count(start) == source.count(end) == 1
body = source.split(start)[1].split(end)[0]
# Drop the upstream command that resets an elaborator cache. Keep all six
# definitions, with no references to the solution names in their namespace.
body = "\n".join(line for line in body.splitlines()
                 if not line.startswith(("run_cmd ", "-- The solution defines")))
assert body.count("theorem sharp_higher_abc :") == 1
body = body.replace("theorem sharp_higher_abc :", "def expected : Prop :=")
assert "sorry" not in body and "OAI." not in body
print("import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality")
print("noncomputable section\nnamespace Independent")
print(body)
print("""
end Unbounded
end Independent
theorem agrees : Independent.Unbounded.expected =
    OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc := by rfl
#print axioms agrees
""")

