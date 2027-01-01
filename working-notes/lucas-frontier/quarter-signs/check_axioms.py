"""Require exactly the expected axiom reports from the linked proof."""
import re
import sys
from pathlib import Path

permitted = {'propext', 'Classical.choice', 'Quot.sound'}
reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                          Path(sys.argv[1]).read_text()))
for name in ('OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc', 'checked_input',
             'Granville.eventual_simple', 'Granville.eventual_odd', 'Granville.eventual_roots',
             'Granville.finite_exceptions', 'Granville.section_seven',
             'Granville.repeated_pair', 'Granville.literal_counterexample'):
    if name not in reports:
        raise ValueError(f'missing axiom report for {name}')
    extra = set(reports[name].replace(' ', '').replace('\n', '').split(',')) - permitted
    if extra:
        raise ValueError((name, extra))
print('All nine reports are present and use only permitted axioms.')

