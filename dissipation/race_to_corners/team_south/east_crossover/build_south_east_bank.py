#!/usr/bin/env python3
"""Build a 100% kc-verified C=1400 South-East shoulder configuration bank."""
import json
import os
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

POOL_JSON = "/Users/fulkanjou/GraphColour/backgroundMaterial/planemap-structural/longtable/reducibility/discharge/wheeldis/out/job_OUTSIDE2/beat_633/data/pool_configs.json"
KC_BIN = "/Users/fulkanjou/GraphColour/dissipation/swarm_atlas/track4_pareto/work/kc"
OUT_DIR = "/Users/fulkanjou/GraphColour/dissipation/race_to_corners/team_south/east_crossover"


def verify_kc_batch(batch):
    """Run kc on a batch of (id, kc_line) pairs, return list of verified ids."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        for _, line in batch:
            tf.write(line + "\n")
        tmp_path = tf.name
    try:
        p = subprocess.run([KC_BIN, tmp_path], capture_output=True, text=True)
        verified = []
        name_to_id = {line.split()[0]: cid for cid, line in batch}
        for out_line in p.stdout.splitlines():
            if "D=true" in out_line:
                name = out_line.split()[0]
                if name in name_to_id:
                    verified.append(name_to_id[name])
        return verified
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


def main():
    t0 = time.time()
    with open(POOL_JSON) as f:
        cfgs = json.load(f)["configs"]

    rsst_ids = [c["id"] for c in cfgs if c["id"] < 633]
    assert len(rsst_ids) == 633

    # Prioritize smaller ring size E2_CANDs (higher hit rate, lower RotOcc cost)
    e2_cands = [c for c in cfgs if c["id"] >= 633 and c.get("kind") == "D"]
    e2_cands.sort(key=lambda c: (c["ring"], c["id"]))

    # Take first 820 to be sure we get >= 767 kc-verified
    target_cands = [(c["id"], c["kc_line"]) for c in e2_cands[:820]]
    batches = [target_cands[i:i + 20] for i in range(0, len(target_cands), 20)]

    verified_e2 = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        for res in ex.map(verify_kc_batch, batches):
            verified_e2.extend(res)

    verified_e2 = sorted(set(verified_e2))
    print(f"Verified {len(verified_e2)} / {len(target_cands)} E2_CANDs with kc in {time.time()-t0:.2f}s")

    assert len(verified_e2) >= 767, f"Only got {len(verified_e2)} verified E2_CANDs"
    selected_e2 = verified_e2[:767]
    active_1400 = sorted(rsst_ids + selected_e2)
    assert len(active_1400) == 1400

    with open(f"{OUT_DIR}/kc_verified_e2.json", "w") as f:
        json.dump({"verified_e2_ids": verified_e2, "selected_767": selected_e2}, f, indent=2)

    with open(f"{OUT_DIR}/active_1400.txt", "w") as f:
        for cid in active_1400:
            f.write(f"{cid}\n")

    print(f"Wrote {OUT_DIR}/active_1400.txt ({len(active_1400)} configs)")


if __name__ == "__main__":
    main()
