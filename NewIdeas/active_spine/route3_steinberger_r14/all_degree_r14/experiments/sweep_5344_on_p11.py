#!/usr/bin/env python3
"""
5-second check: Do the 5,344 pure-{5,6,7} verified r<=14 Pure-D configs in
`unified_pured_r14_bank_alldeg.txt` kill ANY additional surviving tiles in
`post_phase11_alive.txt` (144,479), `crown15` (48,981), or `diamond12` (39,506)?
"""
from __future__ import annotations
import subprocess, time
from pathlib import Path

BASE = Path("/Users/kylemathewson/GraphColourDeductiveSolver/NewIdeas/active_spine/route3_steinberger_r14")
EXP = BASE / "all_degree_r14/experiments"


def cut_before_main(src_path: Path) -> str:
    txt = src_path.read_text(encoding="utf-8")
    idx = txt.rfind("\nint main(")
    assert idx != -1
    return txt[:idx]


def main():
    t0 = time.time()
    prefix_t = cut_before_main(BASE / "audit_universe_567.cpp")
    main_t = r"""
static std::vector<PureDConfig> load_cfg_simple(const std::string& path) {
    std::vector<PureDConfig> bank;
    std::ifstream fin(path); std::string line;
    while (std::getline(fin, line)) {
        if (line.rfind("CFG ", 0) != 0) continue;
        std::istringstream iss(line);
        std::string tok, r_s, m_s, s0_s, rd_s, deg_s, ed_s; int id_in;
        iss >> tok >> id_in >> r_s >> m_s >> s0_s >> rd_s >> deg_s >> ed_s;
        int r = std::stoi(r_s.substr(2)), m = std::stoi(m_s.substr(2)), ne = std::stoi(ed_s.substr(6));
        std::string dstr = deg_s.substr(5);
        std::vector<std::pair<int, int>> edges(ne);
        for (int i = 0; i < ne; ++i) { std::string uv; iss >> uv; size_t c = uv.find(':'); edges[i] = {std::stoi(uv.substr(0, c)), std::stoi(uv.substr(c + 1))}; }
        int V = r + m; std::vector<std::set<int>> adj(V);
        for (int i = 0; i < r; ++i) { int j = (i + 1) % r; adj[i].insert(j); adj[j].insert(i); }
        for (auto [u, v] : edges) { adj[u].insert(v); adj[v].insert(u); }
        std::map<std::pair<int, int>, int> dart_opp; std::vector<std::array<int, 3>> q_tris;
        auto add_tri = [&](int a, int b, int c) {
            if (!dart_opp.count({a, b})) { dart_opp[{a, b}] = c; dart_opp[{b, c}] = a; dart_opp[{c, a}] = b; q_tris.push_back({a, b, c}); }
        };
        bool ok = true;
        for (int i = 0; i < r; ++i) {
            int j = (i + 1) % r, uf = -1;
            for (int u = r; u < V; ++u) if (adj[i].count(u) && adj[j].count(u)) { uf = u; break; }
            if (uf == -1) { ok = false; break; }
            add_tri(i, j, uf);
        }
        if (!ok) continue;
        for (size_t qi = 0; qi < q_tris.size(); ++qi) {
            auto tri = q_tris[qi];
            for (int e = 0; e < 3; ++e) {
                int a = tri[e], b = tri[(e + 1) % 3], c = tri[(e + 2) % 3];
                if (a < r && b < r) continue; if (dart_opp.count({b, a})) continue;
                int df = -1; for (int nb : adj[a]) if (nb != c && adj[b].count(nb)) { df = nb; break; }
                if (df != -1) add_tri(b, a, df);
            }
        }
        PureDConfig cfg; cfg.id = id_in; cfg.ring = r; cfg.m = m; cfg.edges = edges;
        cfg.deg.resize(m); cfg.rot.resize(m);
        for (int u = 0; u < m; ++u) {
            int gu = r + u; cfg.deg[u] = dstr[u] - '0';
            if (adj[gu].empty()) { ok = false; break; }
            int start = *adj[gu].begin(), cur = start;
            do {
                cfg.rot[u].push_back(cur < r ? Slot{1, uint8_t(cur)} : Slot{0, uint8_t(cur - r)});
                auto it = dart_opp.find({gu, cur});
                if (it == dart_opp.end()) { ok = false; break; }
                cur = it->second;
                if ((int)cfg.rot[u].size() > cfg.deg[u] + 2) { ok = false; break; }
            } while (cur != start);
            if (!ok || (int)cfg.rot[u].size() != cfg.deg[u]) { ok = false; break; }
        }
        if (!ok) continue;
        finalize_config(cfg);
        bank.push_back(std::move(cfg));
    }
    return bank;
}

int main(int argc, char** argv) {
    std::string base_dir = argv[1], bank_path = argv[2];
    auto bank = load_cfg_simple(bank_path);
    std::vector<DihedralTile> tiles;
    std::vector<int> mids;
    {
        std::ifstream fin(base_dir + "/post_phase11_alive.txt");
        int mid, d; std::string ws, ss;
        while (fin >> mid >> d >> ws >> ss) {
            DihedralTile dt{}; dt.d = d; dt.ws = ws; dt.ss = ss;
            for (int i = 0; i < d; ++i) { dt.w[i] = ws[i]-'0'; dt.s[i] = ss[i]-'0'; }
            precompute_tile_graph(dt);
            tiles.push_back(dt); mids.push_back(mid);
        }
    }
    std::vector<int> killed(tiles.size(), 0);
    std::atomic<size_t> nxt{0};
    std::vector<std::thread> ths;
    for (int th = 0; th < 4; ++th) ths.emplace_back([&]() {
        while (true) {
            size_t s = nxt.fetch_add(256);
            if (s >= tiles.size()) break;
            size_t e = std::min(s + 256, tiles.size());
            for (size_t i = s; i < e; ++i)
                if (tile_killed_by_configs(tiles[i], bank, 0)) killed[i] = 1;
        }
    });
    for (auto& th : ths) th.join();
    int nk = 0, nk5 = 0, nk6 = 0, nk7 = 0;
    for (size_t i = 0; i < tiles.size(); ++i) if (killed[i]) {
        nk++;
        if (tiles[i].d == 5) nk5++; else if (tiles[i].d == 6) nk6++; else nk7++;
    }
    std::cout << "SWEEP_5344_ON_P11 bank_loaded=" << bank.size() << " total_tiles=" << tiles.size()
              << " EXTRA_KILLED=" << nk << " (d5=" << nk5 << ", d6=" << nk6 << ", d7=" << nk7 << ")\n";
    return 0;
}
"""
    cpp = EXP / "_tmp_sweep5344.cpp"; binp = EXP / "_tmp_sweep5344"
    cpp.write_text(prefix_t + main_t)
    subprocess.run(["g++", "-O3", "-std=c++17", "-pthread", str(cpp), "-o", str(binp)], check=True)
    out = subprocess.run(["nice", "-n", "5", str(binp), str(BASE), str(EXP / "alldeg_5344_pure567_bank.txt")], check=True, capture_output=True, text=True)
    print(out.stdout.strip(), f"({time.time()-t0:.1f}s)")
    cpp.unlink(missing_ok=True); binp.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
