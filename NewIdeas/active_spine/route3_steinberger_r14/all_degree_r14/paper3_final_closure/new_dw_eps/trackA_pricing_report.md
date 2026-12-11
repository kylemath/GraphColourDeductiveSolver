# Track A DW `I`-EP Pricing & Headroom Report

- **Baseline EPs evaluated:** `39`
- **New Track A certified EPs:** `7` (all `audit_one_npz` passed: `True`)

## Headroom Summary Across Dual Barriers

| Barrier | `z_pure` | Best Existing (M=39) | Best Baseline `g^T theta` | Best Track A EP | Best Track A `RC` | Headroom (`RC < -1e-4`) |
| :--- | ---: | :--- | ---: | :--- | ---: | :--- |
| `v5` | `+0.001515` | `p3_dw_ep_01.npz` | `+0.175712` | `trackA_dw_v5_free_al.npz` | `-0.026385` | **YES** |
| `v4` | `+0.000402` | `p3_dw_ep_01.npz` | `+0.185014` | `trackA_dw_v4_free_al.npz` | `-0.029739` | **YES** |
| `v8_live` | `+0.001530` | `joint_HBI_tpl_free_trueg12_box35.npz` | `+0.106384` | `trackA_dw_v8_free_al.npz` | `-0.024571` | **YES** |
| `v8_snap` | `+0.002169` | `p3_dw_ep_01.npz` | `+0.103250` | `trackA_dw_v8_free_al.npz` | `-0.029540` | **YES** |
| `42k` | `n/a` | `joint_HBI_tpl_free42k_box15.npz` | `+0.079279` | `trackA_dw_42k_free_al.npz` | `-0.010085` | **YES** |
| `56k` | `+0.000330` | `joint_HBI_oneshot_r13_dw.npz` | `+0.166257` | `trackA_dw_56k_free_al.npz` | `-0.016048` | **YES** |
| `57k` | `+0.000171` | `joint_HBI_oneshot_r13_dw.npz` | `+0.180175` | `trackA_dw_57k_free_al.npz` | `-0.018580` | **YES** |

## New Track A Certified EPs (`audit_one_npz` at `SCALE = 720,720,000`)

| EP Filename | `ok` | `max_nl` | `max_l` | `max_reop` | `tau` | `max(beta_F)` | `max(beta_E)` | `RC(v5)` | `RC(v4)` | `RC(v8_live)` | `RC(v8_snap)` |
| :--- | :---: | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `trackA_dw_42k_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.06393, 0.03568, 0.08000]` | `0.1590` | `0.2703` | `+0.083688` | `+0.085158` | `+0.065896` | `+0.071268` |
| `trackA_dw_56k_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.08204, 0.01370, 0.02680]` | `0.1329` | `0.2768` | `+0.038132` | `+0.039670` | `+0.043775` | `+0.048714` |
| `trackA_dw_57k_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.08163, 0.01207, 0.02615]` | `0.1889` | `0.3049` | `+0.043053` | `+0.044949` | `+0.049702` | `+0.055352` |
| `trackA_dw_v4_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.07770, 0.02739, 0.03792]` | `0.1196` | `0.2074` | `-0.025718` | `-0.029739` | `-0.006961` | `-0.007080` |
| `trackA_dw_v4_tpl.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.07642, 0.00202, 0.02984]` | `0.1078` | `0.1654` | `+0.003407` | `+0.003063` | `+0.002437` | `+0.002269` |
| `trackA_dw_v5_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.07825, 0.02394, 0.03809]` | `0.1195` | `0.2076` | `-0.026385` | `-0.028998` | `-0.009479` | `-0.009856` |
| `trackA_dw_v8_free_al.npz` | `True` | `-0.000058` | `-0.000059` | `-0.000058` | `[0.08569, 0.01670, 0.08000]` | `0.1078` | `0.2345` | `+0.010172` | `+0.009656` | `-0.024571` | `-0.029540` |
