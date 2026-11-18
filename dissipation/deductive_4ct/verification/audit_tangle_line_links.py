#!/usr/bin/env python3
"""Check all #L<start>-L<end> line links in tangle_induction/REPORT.md against analyze_tangle_induction.py."""
import re

REPORT = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/REPORT.md"
CODE = "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/tangle_induction/analyze_tangle_induction.py"

rep_lines = open(REPORT).read().splitlines()
code_lines = open(CODE).read().splitlines()

for idx, ln in enumerate(rep_lines, 1):
    for m in re.finditer(r"analyze_tangle_induction\.py#L(\d+)-L(\d+)", ln):
        s, e = int(m.group(1)), int(m.group(2))
        first_def = next((code_lines[k].strip() for k in range(max(0, s - 1), min(len(code_lines), e)) if code_lines[k].strip().startswith(("def ", "# ", "class "))), code_lines[s - 1].strip())
        print(f"REPORT L{idx}: #L{s}-L{e} -> starts='{code_lines[s-1].strip()[:60]}' | def/hdr='{first_def[:60]}'")
