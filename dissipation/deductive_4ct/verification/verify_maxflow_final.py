#!/usr/bin/env python3
import json
import sys

sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow")
import analyze_maxflow_isoperimetric as ami

res = json.load(open("/Users/fulkanjou/GraphColour/dissipation/deductive_4ct/maxflow/maxflow_results.json"))
cfgs_633, cfgs_588, active_588, pool_all = ami.load_compiled_configs()
gb = ami.verify_gauss_bonnet_and_jordan_cuts(cfgs_633, active_588)
assert gb == res["task3_gauss_bonnet_and_jordan_cuts"], "Mismatch in task3_gauss_bonnet_and_jordan_cuts!"
print("task3_gauss_bonnet_and_jordan_cuts exact JSON match verified! [OK]")
print("Submodularity check:", gb["closed_S2_submodularity_check"])
print("Full S2 V hits_633:", gb["certified_pockets"][-1]["hits_633"])
