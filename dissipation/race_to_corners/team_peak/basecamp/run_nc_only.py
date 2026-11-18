import json, sys
sys.path.insert(0, "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp")
import verify_basecamp_all as v
R=v.RULES_DIR
c=v.run_negative_controls(f"{R}/tier_s2_hull_c587_254.txt", f"{R}/tier_plus_s2_hull_c587_191.txt")
json.dump(c, open("/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_peak/basecamp/work/nc_only.json","w"), indent=2)
for k,x in c.items(): print(k, x["observed"])
