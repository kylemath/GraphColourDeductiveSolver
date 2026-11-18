// bimodule_wfsa_engine.cpp
// Team A (@peak-bimodule): Finite-State L * M^k * R tau-Bimodule WFSA / Matrix-Product
// Discharging & Constructive Planar 4-Coloring Benchmark Engine.
//
// Build:
//   clang++ -O3 -march=native -std=c++17 -Wall -Wextra -o bimodule_wfsa_engine bimodule_wfsa_engine.cpp

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;

inline u8 deg_to_code(int d) {
    if (d < 5) return 0;
    if (d >= 9) return 5;
    return (u8)(d - 4); // 5->1, 6->2, 7->3, 8->4, >=9->5
}

inline u8 range_to_mask(int lo, int hi) {
    u8 m = 0;
    for (int d = 5; d <= 8; ++d) {
        if (lo <= d && d <= hi) m |= (u8)(1u << (d - 4));
    }
    if (hi >= 9) m |= (u8)(1u << 5);
    return m;
}

constexpr u8 FULL_MASK = 0x3Eu; // bits 1..5 ([5..9])

// ============================================================================
// 1. Minimal Recursive-Descent JSON Parser (Self-Contained, Zero Dependencies)
// ============================================================================

struct JsonVal {
    enum Type { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } type = J_NULL;
    bool b_val = false;
    double n_val = 0.0;
    i64 i_val = 0;
    std::string s_val;
    std::vector<JsonVal> arr;
    std::map<std::string, JsonVal> obj;

    const JsonVal& at(const std::string& k) const {
        auto it = obj.find(k);
        if (it == obj.end()) {
            std::cerr << "Missing JSON key: " << k << "\n";
            std::exit(2);
        }
        return it->second;
    }
    bool has(const std::string& k) const { return obj.find(k) != obj.end(); }
};

class JsonParser {
    const std::string& s;
    size_t pos = 0;

    void skip_ws() {
        while (pos < s.size() && std::isspace((unsigned char)s[pos])) ++pos;
    }
    char peek() {
        skip_ws();
        return pos < s.size() ? s[pos] : '\0';
    }
    char get() {
        skip_ws();
        return pos < s.size() ? s[pos++] : '\0';
    }
    void expect(char c) {
        char g = get();
        if (g != c) {
            std::cerr << "JSON syntax error at pos " << pos << ": expected '" << c << "', got '" << g << "'\n";
            std::exit(2);
        }
    }
    std::string parse_str() {
        expect('"');
        std::string out;
        while (pos < s.size()) {
            char c = s[pos++];
            if (c == '"') return out;
            if (c == '\\' && pos < s.size()) {
                char e = s[pos++];
                if (e == 'n') out.push_back('\n');
                else if (e == 't') out.push_back('\t');
                else out.push_back(e);
            } else {
                out.push_back(c);
            }
        }
        std::cerr << "Unterminated JSON string\n";
        std::exit(2);
    }

public:
    explicit JsonParser(const std::string& src) : s(src) {}

    JsonVal parse_val() {
        char c = peek();
        if (c == '"') {
            JsonVal v; v.type = JsonVal::J_STR; v.s_val = parse_str(); return v;
        }
        if (c == '[') {
            expect('[');
            JsonVal v; v.type = JsonVal::J_ARR;
            if (peek() == ']') { get(); return v; }
            while (true) {
                v.arr.push_back(parse_val());
                char sep = get();
                if (sep == ']') break;
                if (sep != ',') { std::cerr << "Expected ',' or ']'\n"; std::exit(2); }
            }
            return v;
        }
        if (c == '{') {
            expect('{');
            JsonVal v; v.type = JsonVal::J_OBJ;
            if (peek() == '}') { get(); return v; }
            while (true) {
                std::string k = parse_str();
                expect(':');
                v.obj[k] = parse_val();
                char sep = get();
                if (sep == '}') break;
                if (sep != ',') { std::cerr << "Expected ',' or '}'\n"; std::exit(2); }
            }
            return v;
        }
        if (c == 't') { pos += 4; JsonVal v; v.type = JsonVal::J_BOOL; v.b_val = true; return v; }
        if (c == 'f') { pos += 5; JsonVal v; v.type = JsonVal::J_BOOL; v.b_val = false; return v; }
        if (c == 'n') { pos += 4; JsonVal v; v.type = JsonVal::J_NULL; return v; }
        // Number
        skip_ws();
        size_t start = pos;
        if (s[pos] == '-') ++pos;
        bool is_float = false;
        while (pos < s.size() && (std::isdigit((unsigned char)s[pos]) || s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E' || s[pos] == '+' || s[pos] == '-')) {
            if (s[pos] == '.' || s[pos] == 'e' || s[pos] == 'E') is_float = true;
            ++pos;
        }
        std::string num_s = s.substr(start, pos - start);
        JsonVal v;
        v.type = JsonVal::J_NUM;
        v.n_val = std::stod(num_s);
        v.i_val = is_float ? (i64)std::llround(v.n_val) : std::stoll(num_s);
        return v;
    }
};

// ============================================================================
// 2. Planar Triangulation & Static CSR Mesh
// ============================================================================

struct PlanarTri {
    int V = 0;
    std::vector<std::vector<int>> rot;

    bool verify_sphere() const {
        if (V < 4 || (int)rot.size() != V) return false;
        long long dart_cnt = 0;
        for (int u = 0; u < V; ++u) {
            if ((int)rot[u].size() < 3) return false;
            std::vector<int> s = rot[u];
            std::sort(s.begin(), s.end());
            for (size_t i = 0; i < s.size(); ++i) {
                if (s[i] < 0 || s[i] >= V || s[i] == u) return false;
                if (i > 0 && s[i] == s[i - 1]) return false;
            }
            dart_cnt += (long long)rot[u].size();
        }
        if (dart_cnt % 2 != 0) return false;
        long long E = dart_cnt / 2;
        auto succ = [&](int x, int y) -> int {
            const auto& rx = rot[x];
            for (size_t i = 0; i < rx.size(); ++i) {
                if (rx[i] == y) return rx[(i + 1) % rx.size()];
            }
            return -1;
        };
        long long F3 = 0;
        for (int u = 0; u < V; ++u) {
            for (int v : rot[u]) {
                int w = succ(u, v);
                if (w < 0 || succ(v, w) != u || succ(w, u) != v) return false;
                ++F3;
            }
        }
        long long F = F3 / 3;
        return (F3 % 3 == 0) && (3 * F == 2 * E) && ((long long)V - E + F == 2);
    }

    PlanarTri mirrored() const {
        PlanarTri M;
        M.V = V;
        M.rot.resize(V);
        for (int u = 0; u < V; ++u) {
            M.rot[u] = rot[u];
            std::reverse(M.rot[u].begin(), M.rot[u].end());
        }
        return M;
    }
};

struct CSRMesh {
    int V = 0;
    int D = 0;
    std::vector<int> offset;
    std::vector<int> deg;
    std::vector<u8> deg_code;
    std::vector<int> he_to;
    std::vector<int> he_twin_pos;

    void build(const PlanarTri& T) {
        V = T.V;
        offset.assign(V + 1, 0);
        deg.resize(V);
        deg_code.resize(V);
        for (int u = 0; u < V; ++u) {
            int du = (int)T.rot[u].size();
            deg[u] = du;
            deg_code[u] = deg_to_code(du);
            offset[u + 1] = offset[u] + du;
        }
        D = offset[V];
        he_to.resize(D);
        he_twin_pos.resize(D);
        for (int u = 0; u < V; ++u) {
            int base = offset[u];
            for (int i = 0; i < deg[u]; ++i) he_to[base + i] = T.rot[u][i];
        }
        for (int u = 0; u < V; ++u) {
            int base = offset[u];
            for (int i = 0; i < deg[u]; ++i) {
                int v = he_to[base + i];
                int bv = offset[v], dv = deg[v], pos = -1;
                for (int k = 0; k < dv; ++k) if (he_to[bv + k] == u) { pos = k; break; }
                assert(pos >= 0);
                he_twin_pos[base + i] = pos;
            }
        }
    }
};

static PlanarTri make_icosahedron() {
    PlanarTri T;
    T.V = 12;
    T.rot.resize(12);
    T.rot[0] = {1, 2, 3, 4, 5};
    T.rot[11] = {6, 10, 9, 8, 7};
    for (int k = 0; k < 5; ++k) {
        T.rot[1 + k] = {1 + ((k + 1) % 5), 0, 1 + ((k + 4) % 5), 6 + ((k + 4) % 5), 6 + k};
        T.rot[6 + k] = {1 + k, 6 + ((k + 4) % 5), 11, 6 + ((k + 1) % 5), 1 + ((k + 1) % 5)};
    }
    return T;
}

static void glue_icosa_cap_inplace(PlanarTri& T, int a, int b, int c) {
    PlanarTri m2 = make_icosahedron();
    int base = T.V;
    T.V += 9;
    T.rot.resize(T.V);
    int mp[12];
    mp[0] = a; mp[2] = b; mp[1] = c;
    for (int v = 3; v < 12; ++v) mp[v] = base + (v - 3);
    for (int v = 3; v < 12; ++v) {
        T.rot[mp[v]].clear();
        for (int x : m2.rot[v]) T.rot[mp[v]].push_back(mp[x]);
    }
    struct Triple { int src, u, xp, xn; };
    Triple triples[3] = {{0, a, 2, 1}, {2, b, 1, 0}, {1, c, 0, 2}};
    for (const auto& tr : triples) {
        auto& ru = T.rot[tr.u];
        int ib = -1;
        for (int i = 0; i < (int)ru.size(); ++i) if (ru[i] == mp[tr.xp]) { ib = i; break; }
        assert(ib >= 0 && ru[(ib + 1) % ru.size()] == mp[tr.xn]);
        const auto& rm = m2.rot[tr.src];
        int isrc = -1;
        for (int i = 0; i < (int)rm.size(); ++i) if (rm[i] == tr.xp) { isrc = i; break; }
        int t = (isrc + 1) % (int)rm.size();
        std::vector<int> mid;
        while (rm[t] != tr.xn) { mid.push_back(mp[rm[t]]); t = (t + 1) % (int)rm.size(); }
        ru.insert(ru.begin() + ib + 1, mid.begin(), mid.end());
    }
}

static bool flip_edge_inplace(PlanarTri& T, int u, int v, int max_deg_allowed = 1000000) {
    auto& ru = T.rot[u];
    auto& rv = T.rot[v];
    if ((int)ru.size() < 6 || (int)rv.size() < 6) return false;
    int iu = -1, iv = -1;
    for (int i = 0; i < (int)ru.size(); ++i) if (ru[i] == v) { iu = i; break; }
    if (iu < 0) return false;
    for (int i = 0; i < (int)rv.size(); ++i) if (rv[i] == u) { iv = i; break; }
    if (iv < 0) return false;
    int w = ru[(iu + 1) % ru.size()];
    int z = rv[(iv + 1) % rv.size()];
    if (w == z) return false;
    if ((int)T.rot[w].size() + 1 > max_deg_allowed || (int)T.rot[z].size() + 1 > max_deg_allowed) return false;
    for (int nb : T.rot[z]) if (nb == w) return false;

    ru.erase(ru.begin() + iu);
    for (int i = 0; i < (int)rv.size(); ++i) if (rv[i] == u) { rv.erase(rv.begin() + i); break; }
    auto& rw = T.rot[w];
    for (int i = 0; i < (int)rw.size(); ++i) if (rw[i] == u) { rw.insert(rw.begin() + i + 1, z); break; }
    auto& rz = T.rot[z];
    for (int i = 0; i < (int)rz.size(); ++i) if (rz[i] == v) { rz.insert(rz.begin() + i + 1, w); break; }
    return true;
}

static PlanarTri make_mixed_sphere() {
    PlanarTri T = make_icosahedron();
    glue_icosa_cap_inplace(T, 0, 1, 2);
    glue_icosa_cap_inplace(T, 0, 3, 4);
    glue_icosa_cap_inplace(T, 1, 5, 10);
    flip_edge_inplace(T, 0, 1);
    flip_edge_inplace(T, 0, 3);
    flip_edge_inplace(T, 1, 2);
    for (int k = 0; k < (int)T.rot[0].size(); ++k) {
        int b = T.rot[0][k], c = T.rot[0][(k + 1) % T.rot[0].size()];
        if ((int)T.rot[b].size() != 7 && (int)T.rot[c].size() != 7) {
            glue_icosa_cap_inplace(T, 0, b, c);
            break;
        }
    }
    return T;
}

static PlanarTri make_deg9_sphere() {
    PlanarTri T = make_mixed_sphere();
    for (int iter = 0; iter < 2; ++iter) {
        for (int k = 0; k < (int)T.rot[0].size(); ++k) {
            int b = T.rot[0][k], c = T.rot[0][(k + 1) % T.rot[0].size()];
            if ((int)T.rot[b].size() <= 8 && (int)T.rot[c].size() <= 8) {
                glue_icosa_cap_inplace(T, 0, b, c);
                break;
            }
        }
    }
    return T;
}

static bool batagelj_5split(PlanarTri& T, int v, int start_idx, int max_deg_cap) {
    int dv = (int)T.rot[v].size();
    if (dv < 6) return false;
    int i0 = start_idx % dv;
    int wa = T.rot[v][i0], w1 = T.rot[v][(i0 + 1) % dv], w2 = T.rot[v][(i0 + 2) % dv], wb = T.rot[v][(i0 + 3) % dv];
    if ((int)T.rot[wa].size() + 1 > max_deg_cap || (int)T.rot[wb].size() + 1 > max_deg_cap) return false;
    int v_new = T.V++;
    T.rot.push_back({v, wa, w1, w2, wb});
    std::vector<int> new_rv;
    new_rv.reserve(dv - 1);
    for (int k = 0; k < dv; ++k) {
        int cur = T.rot[v][(i0 + k) % dv];
        if (k == 0) { new_rv.push_back(cur); new_rv.push_back(v_new); }
        else if (k == 1 || k == 2) continue;
        else new_rv.push_back(cur);
    }
    T.rot[v].swap(new_rv);
    for (int& x : T.rot[w1]) if (x == v) { x = v_new; break; }
    for (int& x : T.rot[w2]) if (x == v) { x = v_new; break; }
    auto& rwa = T.rot[wa];
    for (int i = 0; i < (int)rwa.size(); ++i) if (rwa[i] == v) { rwa.insert(rwa.begin() + i, v_new); break; }
    auto& rwb = T.rot[wb];
    for (int i = 0; i < (int)rwb.size(); ++i) if (rwb[i] == v) { rwb.insert(rwb.begin() + i + 1, v_new); break; }
    return true;
}

static PlanarTri generate_triangulation(const std::string& family, int n_target, uint64_t seed) {
    std::mt19937_64 rng(seed);
    PlanarTri T = make_mixed_sphere();
    int max_deg_cap = 10, flip_rounds = 3;
    if (family == "Adv5_10") { max_deg_cap = 10; flip_rounds = 4; }
    else if (family == "Heavy78") {
        max_deg_cap = 8; flip_rounds = 4;
        T = make_icosahedron();
        glue_icosa_cap_inplace(T, 0, 1, 2);
    } else if (family == "GoldbergChiral") { max_deg_cap = 14; flip_rounds = 2; }
    else if (family == "ConcentratedHub") { max_deg_cap = 60; flip_rounds = 3; }

    std::vector<int> ge6;
    std::vector<int> pos_in_ge6(n_target + 64, -1);
    auto sync_v = [&](int u) {
        if (u >= (int)pos_in_ge6.size()) pos_in_ge6.resize(u + 64, -1);
        bool ok = (int)T.rot[u].size() >= 6;
        int p = pos_in_ge6[u];
        if (ok && p < 0) { pos_in_ge6[u] = (int)ge6.size(); ge6.push_back(u); }
        else if (!ok && p >= 0) {
            int last = ge6.back(); ge6[p] = last; pos_in_ge6[last] = p;
            ge6.pop_back(); pos_in_ge6[u] = -1;
        }
    };
    for (int u = 0; u < T.V; ++u) sync_v(u);

    while (T.V < n_target) {
        if (ge6.empty()) {
            int u = (int)(rng() % T.V);
            int k = (int)(rng() % T.rot[u].size());
            int b = T.rot[u][k], c = T.rot[u][(k + 1) % T.rot[u].size()];
            int oldV = T.V;
            glue_icosa_cap_inplace(T, u, b, c);
            sync_v(u); sync_v(b); sync_v(c);
            for (int x = oldV; x < T.V; ++x) sync_v(x);
            continue;
        }
        int idx = (int)(rng() % ge6.size());
        if (family == "ConcentratedHub" && (rng() % 3 != 0)) {
            idx = (int)(rng() % std::min<size_t>(ge6.size(), 16));
        }
        int v = ge6[idx], dv = (int)T.rot[v].size();
        int st = (family == "GoldbergChiral") ? 0 : (int)(rng() % dv);
        bool did = false;
        for (int att = 0; att < dv; ++att) {
            int s_try = (st + att) % dv;
            int wa = T.rot[v][s_try], wb = T.rot[v][(s_try + 3) % dv];
            if (batagelj_5split(T, v, s_try, max_deg_cap)) {
                sync_v(v); sync_v(wa); sync_v(wb); sync_v(T.V - 1);
                did = true;
                break;
            }
        }
        if (!did) {
            int u = ge6[(size_t)(rng() % ge6.size())];
            int nb = T.rot[u][(size_t)(rng() % T.rot[u].size())];
            if (flip_edge_inplace(T, u, nb, max_deg_cap)) {
                sync_v(u); sync_v(nb);
                for (int w : T.rot[u]) sync_v(w);
                for (int w : T.rot[nb]) sync_v(w);
            }
        }
    }

    long long total_flips = (long long)flip_rounds * T.V;
    for (long long f = 0; f < total_flips; ++f) {
        int u = (int)(rng() % T.V);
        if ((int)T.rot[u].size() < 6) continue;
        int k = (family == "GoldbergChiral") ? 0 : (int)(rng() % T.rot[u].size());
        int v = T.rot[u][k];
        if ((int)T.rot[v].size() < 6) continue;
        flip_edge_inplace(T, u, v, max_deg_cap);
    }
    return T;
}

// ============================================================================
// 3. Flat Rule Parser, Compiled Decision-DAG, and Compact L*M^k*R Schema Engine
// ============================================================================

enum SlotKind : u8 { SK_U_SPOKE = 0, SK_U_HAT = 1, SK_U_FAN = 2 };

struct SlotOp {
    u8 kind = 0, idx = 0, q = 0;
    bool operator==(const SlotOp& o) const { return kind == o.kind && idx == o.idx && q == o.q; }
    bool operator<(const SlotOp& o) const {
        if (kind != o.kind) return kind < o.kind;
        if (idx != o.idx) return idx < o.idx;
        return q < o.q;
    }
};

struct SubCond {
    int sp_lo, sp_hi, hat_lo, hat_hi;
    std::vector<std::pair<int, int>> fans;
};

struct RawRulePart {
    std::string tag;
    int n_u = 0, weight = 0;
    std::vector<SubCond> subs_u;
};

struct RuleSetFile {
    int scale_M = 60;
    std::vector<RawRulePart> parts;
};

static RuleSetFile load_flat_rules(const std::string& path) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open flat rules: " << path << "\n"; std::exit(2); }
    RuleSetFile rf;
    std::string tok;
    in >> tok >> rf.scale_M;
    assert(tok == "SCALE");
    int nparts = 0;
    in >> tok >> nparts;
    assert(tok == "PARTS");
    rf.parts.reserve(nparts);
    for (int p = 0; p < nparts; ++p) {
        RawRulePart rp;
        in >> rp.tag >> rp.n_u >> rp.weight;
        rp.subs_u.resize(rp.n_u);
        for (int j = 0; j < rp.n_u; ++j) {
            int nf = 0;
            in >> rp.subs_u[j].sp_lo >> rp.subs_u[j].sp_hi >> rp.subs_u[j].hat_lo >> rp.subs_u[j].hat_hi >> nf;
            rp.subs_u[j].fans.resize(nf);
            for (int q = 0; q < nf; ++q) in >> rp.subs_u[j].fans[q].first >> rp.subs_u[j].fans[q].second;
        }
        rf.parts.push_back(std::move(rp));
    }
    return rf;
}

inline u8 eval_slot_csr(const CSRMesh& M, int u, int du, int a_u, const SlotOp& op) {
    int d_uj = M.offset[u] + (a_u + op.idx) % du;
    if (op.kind == SK_U_SPOKE) return M.deg_code[M.he_to[d_uj]];
    int x = M.he_to[d_uj];
    int idx_u = M.he_twin_pos[d_uj];
    int dx = M.deg[x];
    if (op.kind == SK_U_HAT) return M.deg_code[M.he_to[M.offset[x] + (idx_u + 2) % dx]];
    return M.deg_code[M.he_to[M.offset[x] + (idx_u + 3 + op.q) % dx]];
}

struct LinearCompiledRule {
    int n_u = 0, weight = 0;
    std::vector<std::pair<SlotOp, u8>> conds;
};

struct DAGNode {
    SlotOp op;
    int child[6];
};

class FlatAndTrieDischarger {
public:
    int scale_M = 60;
    std::vector<LinearCompiledRule> linear_by_nu[9];
    std::vector<DAGNode> dag;
    std::vector<int> leaves;
    std::unordered_map<int, int> leaf_map;
    int root_for_nu[9] = {-1, -1, -1, -1, -1, -1, -1, -1, -1};

    int get_leaf_code(int w) {
        auto it = leaf_map.find(w);
        if (it != leaf_map.end()) return it->second;
        int idx = (int)leaves.size();
        leaves.push_back(w);
        return leaf_map[w] = -(idx + 1);
    }

    void compile(const RuleSetFile& rf) {
        scale_M = rf.scale_M;
        for (int d = 0; d <= 8; ++d) linear_by_nu[d].clear();
        dag.clear(); leaves.clear(); leaf_map.clear();

        for (const auto& rp : rf.parts) {
            LinearCompiledRule lr;
            lr.n_u = rp.n_u;
            lr.weight = rp.weight;
            // Put receiver spoke 2 first for realistic short-circuiting flat scan!
            lr.conds.push_back({{SK_U_SPOKE, 2, 0}, range_to_mask(rp.subs_u[2].sp_lo, rp.subs_u[2].sp_hi)});
            for (int j = 0; j < rp.n_u; ++j) {
                const auto& sc = rp.subs_u[j];
                if (j != 2) {
                    u8 sm = range_to_mask(sc.sp_lo, sc.sp_hi);
                    if (sm != FULL_MASK) lr.conds.push_back({{SK_U_SPOKE, (u8)j, 0}, sm});
                }
                if (!(sc.hat_lo == 5 && sc.hat_hi == 9)) {
                    lr.conds.push_back({{SK_U_HAT, (u8)j, 0}, range_to_mask(sc.hat_lo, sc.hat_hi)});
                }
                for (int q = 0; q < (int)sc.fans.size(); ++q) {
                    auto [flo, fhi] = sc.fans[q];
                    if (!(flo == 5 && fhi == 9)) {
                        lr.conds.push_back({{SK_U_FAN, (u8)j, (u8)q}, range_to_mask(flo, fhi)});
                    }
                }
            }
            linear_by_nu[rp.n_u].push_back(std::move(lr));
        }

        // Compile 6-way subset-determinized Decision-DAG for ceiling comparison
        struct DagKey {
            SlotOp op;
            std::array<int, 6> ch;
            bool operator==(const DagKey& o) const { return op == o.op && ch == o.ch; }
        };
        struct DagHash {
            size_t operator()(const DagKey& k) const {
                size_t h = ((size_t)k.op.kind << 16) ^ ((size_t)k.op.idx << 8) ^ k.op.q;
                for (int c : k.ch) h ^= std::hash<int>{}(c) + 0x9e3779b9 + (h << 6) + (h >> 2);
                return h;
            }
        };
        std::unordered_map<DagKey, int, DagHash> dtab;
        auto make_node = [&](SlotOp op, const std::array<int, 6>& ch) -> int {
            bool same = true;
            for (int c = 1; c < 6; ++c) if (ch[c] != ch[0]) { same = false; break; }
            if (same) return ch[0];
            DagKey key{op, ch};
            auto it = dtab.find(key);
            if (it != dtab.end()) return it->second;
            int id = (int)dag.size();
            DAGNode nd; nd.op = op;
            for (int c = 0; c < 6; ++c) nd.child[c] = ch[c];
            dag.push_back(nd);
            return dtab[key] = id;
        };

        const double deg_prior[6] = {0.0, 0.52, 0.25, 0.12, 0.06, 0.05};
        for (int nu = 5; nu <= 8; ++nu) {
            if (linear_by_nu[nu].empty()) { root_for_nu[nu] = get_leaf_code(0); continue; }
            std::array<int, 6> root_ch;
            root_ch[0] = get_leaf_code(0);
            for (int cv = 1; cv <= 5; ++cv) {
                std::vector<SlotOp> cat;
                std::function<int(SlotOp)> gid = [&](SlotOp op) -> int {
                    if (op.kind == SK_U_FAN && op.idx != 2) gid({SK_U_SPOKE, op.idx, 0});
                    for (size_t i = 0; i < cat.size(); ++i) if (cat[i] == op) return (int)i;
                    cat.push_back(op);
                    return (int)cat.size() - 1;
                };
                struct ResR {
                    int w;
                    std::vector<std::pair<int, u8>> conds;
                    bool operator==(const ResR& o) const { return w == o.w && conds == o.conds; }
                    bool operator<(const ResR& o) const { return conds != o.conds ? conds < o.conds : w < o.w; }
                };
                int base_w = 0;
                std::vector<ResR> init;
                for (const auto& rp : rf.parts) {
                    if (rp.n_u != nu) continue;
                    u8 sp2m = range_to_mask(rp.subs_u[2].sp_lo, rp.subs_u[2].sp_hi);
                    if (!((sp2m >> cv) & 1)) continue;
                    std::map<int, u8> smap;
                    bool imp = false;
                    auto addc = [&](SlotOp op, int lo, int hi, bool skip_full) {
                        if (imp || (skip_full && lo == 5 && hi == 9)) return;
                        if (op.kind == SK_U_SPOKE && op.idx == 2) return;
                        int sid = gid(op);
                        u8 m = range_to_mask(lo, hi);
                        auto it = smap.find(sid);
                        smap[sid] = (it == smap.end()) ? m : (u8)(it->second & m);
                        if (smap[sid] == 0) imp = true;
                    };
                    for (int j = 0; j < nu; ++j) {
                        const auto& sc = rp.subs_u[j];
                        addc({SK_U_SPOKE, (u8)j, 0}, sc.sp_lo, sc.sp_hi, true);
                        addc({SK_U_HAT, (u8)j, 0}, sc.hat_lo, sc.hat_hi, true);
                        for (int q = 0; q < (int)sc.fans.size(); ++q) {
                            addc({SK_U_FAN, (u8)j, (u8)q}, sc.fans[q].first, sc.fans[q].second, true);
                        }
                    }
                    if (imp) continue;
                    if (smap.empty()) base_w += rp.weight;
                    else {
                        ResR rr; rr.w = rp.weight;
                        for (auto& kv : smap) rr.conds.push_back(kv);
                        init.push_back(std::move(rr));
                    }
                }
                auto norm = [&](std::vector<ResR>& rl) {
                    std::sort(rl.begin(), rl.end());
                    std::vector<ResR> mg;
                    for (auto& r : rl) {
                        if (!mg.empty() && mg.back().conds == r.conds) mg.back().w += r.w;
                        else mg.push_back(std::move(r));
                    }
                    mg.erase(std::remove_if(mg.begin(), mg.end(), [](const ResR& r) { return r.w == 0; }), mg.end());
                    rl.swap(mg);
                };
                norm(init);
                int ns = (int)cat.size();
                std::vector<int> fixed_c(ns, -1);
                auto unlocked = [&](int sid) -> bool {
                    const SlotOp& op = cat[sid];
                    if (op.kind != SK_U_FAN) return true;
                    if (op.idx == 2) return (cv >= 2 && cv <= 4 && op.q < cv - 1);
                    for (int i = 0; i < ns; ++i) {
                        if (cat[i].kind == SK_U_SPOKE && cat[i].idx == op.idx) {
                            int fc = fixed_c[i];
                            return (fc >= 2 && fc <= 4 && op.q < fc - 1);
                        }
                    }
                    return false;
                };
                struct MKey {
                    int bw; u64 um; std::vector<ResR> rl;
                    bool operator==(const MKey& o) const { return bw == o.bw && um == o.um && rl == o.rl; }
                };
                struct MHash {
                    size_t operator()(const MKey& k) const {
                        size_t h = std::hash<int>{}(k.bw) ^ (std::hash<u64>{}(k.um) << 1);
                        for (const auto& r : k.rl) {
                            h ^= std::hash<int>{}(r.w) + 0x9e3779b9 + (h << 6) + (h >> 2);
                            for (auto [s, m] : r.conds) h ^= ((size_t)s << 8 | m) + 0x9e3779b9 + (h << 6) + (h >> 2);
                        }
                        return h;
                    }
                };
                std::unordered_map<MKey, int, MHash> memo;
                std::function<int(int, const std::vector<ResR>&)> build = [&](int bw, const std::vector<ResR>& rl) -> int {
                    if (rl.empty()) return get_leaf_code(bw);
                    u64 um = 0;
                    for (int s = 0; s < ns; ++s) if (fixed_c[s] < 0 && unlocked(s)) um |= (1ULL << s);
                    MKey mk{bw, um, rl};
                    auto mit = memo.find(mk);
                    if (mit != memo.end()) return mit->second;
                    std::vector<int> cc(ns, 0);
                    for (const auto& r : rl) for (auto [s, m] : r.conds) cc[s]++;
                    int best_s = -1; double best_sc = 1e18;
                    for (int s = 0; s < ns; ++s) {
                        if (cc[s] == 0 || !((um >> s) & 1ULL)) continue;
                        double er = 0.0;
                        for (int c = 1; c <= 5; ++c) {
                            int rc = 0;
                            for (const auto& r : rl) {
                                bool f = false; u8 ms = 0;
                                for (auto [rs, rm] : r.conds) if (rs == s) { f = true; ms = rm; break; }
                                if (!f || (((ms >> c) & 1) && r.conds.size() > 1)) rc++;
                            }
                            er += deg_prior[c] * rc;
                        }
                        double sc = er - 0.15 * cc[s] + (cat[s].kind == SK_U_SPOKE ? -0.02 : 0.0);
                        if (sc < best_sc) { best_sc = sc; best_s = s; }
                    }
                    assert(best_s >= 0);
                    std::array<int, 6> ch;
                    for (int c = 0; c < 6; ++c) {
                        int cbw = bw;
                        std::vector<ResR> crl;
                        for (const auto& r : rl) {
                            int p = -1;
                            for (int i = 0; i < (int)r.conds.size(); ++i) if (r.conds[i].first == best_s) { p = i; break; }
                            if (p < 0) crl.push_back(r);
                            else if ((r.conds[p].second >> c) & 1) {
                                if (r.conds.size() == 1) cbw += r.w;
                                else {
                                    ResR nr; nr.w = r.w;
                                    for (int i = 0; i < (int)r.conds.size(); ++i) if (i != p) nr.conds.push_back(r.conds[i]);
                                    crl.push_back(std::move(nr));
                                }
                            }
                        }
                        norm(crl);
                        fixed_c[best_s] = c;
                        ch[c] = build(cbw, crl);
                        fixed_c[best_s] = -1;
                    }
                    return memo[mk] = make_node(cat[best_s], ch);
                };
                root_ch[cv] = build(base_w, init);
            }
            root_for_nu[nu] = make_node({SK_U_SPOKE, 2, 0}, root_ch);
        }
    }

    void discharge_flat_csr(const CSRMesh& M, std::vector<i64>& charges, i64& out_ops) const {
        charges.resize(M.V);
        for (int u = 0; u < M.V; ++u) charges[u] = (i64)scale_M * (6 - M.deg[u]);
        i64 ops = 0;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            const auto& rules = linear_by_nu[du];
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int v = M.he_to[off_u + i];
                int a_u = (i + du - 2) % du;
                int flow = 0;
                for (const auto& r : rules) {
                    bool ok = true;
                    for (const auto& [op, mask] : r.conds) {
                        ++ops;
                        u8 c = eval_slot_csr(M, u, du, a_u, op);
                        if (!((mask >> c) & 1)) { ok = false; break; }
                    }
                    if (ok) flow += r.weight;
                }
                if (flow != 0) { charges[u] -= flow; charges[v] += flow; }
            }
        }
        out_ops = ops;
    }

    void discharge_trie_csr(const CSRMesh& M, std::vector<i64>& charges, i64& out_ops) const {
        charges.resize(M.V);
        for (int u = 0; u < M.V; ++u) charges[u] = (i64)scale_M * (6 - M.deg[u]);
        i64 ops = 0;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            int root = root_for_nu[du];
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int v = M.he_to[off_u + i];
                int a_u = (i + du - 2) % du;
                int node = root;
                while (node >= 0) {
                    const DAGNode& nd = dag[node];
                    u8 c = eval_slot_csr(M, u, du, a_u, nd.op);
                    node = nd.child[c];
                    ++ops;
                }
                int flow = leaves[-node - 1];
                if (flow != 0) { charges[u] -= flow; charges[v] += flow; }
            }
        }
        out_ops = ops;
    }
};

// ============================================================================
// 4. Compact L * M^k * R tau-Bimodule WFSA / Sparse Matrix-Product Evaluator
// ============================================================================

struct ElemBimodule {
    u8 sp_mask = FULL_MASK;
    u8 hat_mask = FULL_MASK;
    u8 nf = 0;
    u8 fan_mask[3] = {FULL_MASK, FULL_MASK, FULL_MASK};
};

struct RightCap {
    u8 hat2_mask = FULL_MASK;
    u8 nf2 = 0;
    u8 fan2_mask[3] = {FULL_MASK, FULL_MASK, FULL_MASK};
};

struct MTransition {
    u32 b_id;
    u32 dst;
    int mult;
};

struct RCapEntry {
    u32 r_id;
    int mult;
};

struct BimoduleSchema {
    std::string schema_id;
    int weight = 0;
    bool is_pair = false;
    u8 sp2_mask = 0;
    u32 hub_mask = 0; // bit h set if active for hub degree h in {5..8}
    int bond_states = 0;
    std::vector<std::pair<int, int>> l_vec;
    std::vector<std::vector<MTransition>> m_adj; // size bond_states
    std::vector<std::vector<RCapEntry>> r_adj;   // size bond_states
};

class BimoduleMPSEngine {
public:
    int scale_M = 60;
    int r_schema = 0;
    int r_flat_ref = 0;
    std::vector<ElemBimodule> bimodules;
    std::vector<RightCap> rcaps;
    std::vector<BimoduleSchema> schemas;
    // Dispatch index by (hub_deg h in 5..8, sp2_code in 0..5) -> list of schema indices
    std::vector<int> active_schemas[9][6];

    // Per-dart stamp memoization tables for shared elementary bimodule & rcap vocabulary!
    mutable std::vector<int> b_stamp_fwd[7];
    mutable std::vector<u8>  b_val_fwd[7];
    mutable std::vector<int> b_stamp_rev[7];
    mutable std::vector<u8>  b_val_rev[7];
    mutable std::vector<int> r_stamp_fwd;
    mutable std::vector<u8>  r_val_fwd;
    mutable std::vector<int> r_stamp_rev;
    mutable std::vector<u8>  r_val_rev;
    mutable int cur_dart_stamp = 1;

    mutable std::vector<int> state_touch_stamp;
    mutable std::vector<int> state_acc;
    mutable int cur_step_stamp = 1;

    int next_dart_stamp() const {
        if (++cur_dart_stamp > 1000000000) {
            for (int t = 0; t < 7; ++t) {
                std::fill(b_stamp_fwd[t].begin(), b_stamp_fwd[t].end(), 0);
                std::fill(b_stamp_rev[t].begin(), b_stamp_rev[t].end(), 0);
            }
            std::fill(r_stamp_fwd.begin(), r_stamp_fwd.end(), 0);
            std::fill(r_stamp_rev.begin(), r_stamp_rev.end(), 0);
            cur_dart_stamp = 1;
        }
        return cur_dart_stamp;
    }

    int next_step_stamp() const {
        if (++cur_step_stamp > 1000000000) {
            std::fill(state_touch_stamp.begin(), state_touch_stamp.end(), 0);
            cur_step_stamp = 1;
        }
        return cur_step_stamp;
    }

    void load_schema_json(const std::string& path) {
        std::ifstream in(path);
        if (!in) { std::cerr << "Failed to open schema JSON: " << path << "\n"; std::exit(2); }
        std::stringstream buf;
        buf << in.rdbuf();
        std::string content = buf.str();
        JsonParser jp(content);
        JsonVal doc = jp.parse_val();

        scale_M = (int)doc.at("scale").i_val;
        r_schema = (int)doc.at("R_schema").i_val;
        r_flat_ref = doc.has("R_flat") ? (int)doc.at("R_flat").i_val : 0;

        const auto& jb = doc.at("elementary_bimodules").arr;
        bimodules.assign(jb.size(), ElemBimodule{});
        for (const auto& item : jb) {
            int id = (int)item.at("id").i_val;
            ElemBimodule eb;
            eb.sp_mask = range_to_mask((int)item.at("sp").arr[0].i_val, (int)item.at("sp").arr[1].i_val);
            eb.hat_mask = range_to_mask((int)item.at("hat").arr[0].i_val, (int)item.at("hat").arr[1].i_val);
            const auto& f_arr = item.at("fans").arr;
            eb.nf = (u8)f_arr.size();
            for (int q = 0; q < (int)eb.nf; ++q) {
                eb.fan_mask[q] = range_to_mask((int)f_arr[q].arr[0].i_val, (int)f_arr[q].arr[1].i_val);
            }
            bimodules[id] = eb;
        }

        const auto& jr = doc.at("right_caps").arr;
        rcaps.assign(jr.size(), RightCap{});
        for (const auto& item : jr) {
            int id = (int)item.at("id").i_val;
            RightCap rc;
            rc.hat2_mask = range_to_mask((int)item.at("hat2").arr[0].i_val, (int)item.at("hat2").arr[1].i_val);
            const auto& f2 = item.at("fans2").arr;
            rc.nf2 = (u8)f2.size();
            for (int q = 0; q < (int)rc.nf2; ++q) {
                rc.fan2_mask[q] = range_to_mask((int)f2[q].arr[0].i_val, (int)f2[q].arr[1].i_val);
            }
            rcaps[id] = rc;
        }

        const auto& js = doc.at("schemas").arr;
        schemas.clear();
        schemas.reserve(js.size());
        int max_d = 1;
        for (int h = 0; h <= 8; ++h) for (int c = 0; c < 6; ++c) active_schemas[h][c].clear();

        for (const auto& item : js) {
            BimoduleSchema bs;
            bs.schema_id = item.at("schema_id").s_val;
            bs.weight = (int)item.at("weight").i_val;
            bs.is_pair = (item.at("tau_mode").s_val == "pair");
            bs.sp2_mask = range_to_mask(
                (int)item.at("receiver_sp2").arr[0].i_val,
                (int)item.at("receiver_sp2").arr[1].i_val
            );
            for (const auto& hd : item.at("active_hub_degs").arr) {
                bs.hub_mask |= (1u << (int)hd.i_val);
            }
            bs.bond_states = (int)item.at("bond_states").i_val;
            max_d = std::max(max_d, bs.bond_states);
            for (const auto& lv : item.at("L_vec").arr) {
                bs.l_vec.push_back({(int)lv.arr[0].i_val, (int)lv.arr[1].i_val});
            }
            bs.m_adj.resize(bs.bond_states);
            for (const auto& mt : item.at("M_transitions").arr) {
                int src = (int)mt.arr[0].i_val;
                u32 bid = (u32)mt.arr[1].i_val;
                u32 dst = (u32)mt.arr[2].i_val;
                int mult = (int)mt.arr[3].i_val;
                bs.m_adj[src].push_back({bid, dst, mult});
            }
            bs.r_adj.resize(bs.bond_states);
            for (const auto& rc : item.at("R_caps").arr) {
                int src = (int)rc.arr[0].i_val;
                u32 rid = (u32)rc.arr[1].i_val;
                int mult = (int)rc.arr[2].i_val;
                bs.r_adj[src].push_back({rid, mult});
            }
            int s_idx = (int)schemas.size();
            schemas.push_back(std::move(bs));
            for (int h = 5; h <= 8; ++h) {
                if ((schemas[s_idx].hub_mask >> h) & 1u) {
                    for (int cv = 1; cv <= 5; ++cv) {
                        if ((schemas[s_idx].sp2_mask >> cv) & 1u) {
                            active_schemas[h][cv].push_back(s_idx);
                        }
                    }
                }
            }
        }

        for (int t = 0; t < 7; ++t) {
            b_stamp_fwd[t].assign(bimodules.size(), 0);
            b_val_fwd[t].assign(bimodules.size(), 0);
            b_stamp_rev[t].assign(bimodules.size(), 0);
            b_val_rev[t].assign(bimodules.size(), 0);
        }
        r_stamp_fwd.assign(rcaps.size(), 0);
        r_val_fwd.assign(rcaps.size(), 0);
        r_stamp_rev.assign(rcaps.size(), 0);
        r_val_rev.assign(rcaps.size(), 0);
        state_touch_stamp.assign(max_d + 8, 0);
        state_acc.assign(max_d + 8, 0);
    }

    // Core sparse L * M^k * R evaluator given concrete local neighborhood cache for dart (u -> v)
    struct LocalWheelCache {
        int du = 0;
        u8 sp_c[8];
        mutable int8_t hat_c[8];      // -1 = uncomputed
        mutable int8_t fan_c[8][3];   // -1 = uncomputed
    };

    template <typename FetchHatFn, typename FetchFanFn>
    inline int eval_dart_mps_generic(
        const LocalWheelCache& W,
        FetchHatFn&& get_hat,
        FetchFanFn&& get_fan,
        i64& ops,
        bool bool_semiring_ablation = false
    ) const {
        int h = W.du;
        u8 cv = W.sp_c[2];
        ++ops; // hub + sp2 dispatch lookup
        const auto& s_list = active_schemas[h][cv];
        if (s_list.empty()) return 0;

        int dstmp = next_dart_stamp();
        int k = h - 1;

        auto check_bimod_fwd = [&](int t, u32 bid) -> bool {
            if (b_stamp_fwd[t][bid] == dstmp) {
                ++ops;
                return b_val_fwd[t][bid] != 0;
            }
            const ElemBimodule& eb = bimodules[bid];
            int j = (3 + t) % h;
            ++ops;
            bool ok = ((eb.sp_mask >> W.sp_c[j]) & 1u) != 0;
            if (ok && eb.hat_mask != FULL_MASK) {
                if (W.hat_c[j] < 0) W.hat_c[j] = (int8_t)get_hat(j);
                ++ops;
                ok = ((eb.hat_mask >> W.hat_c[j]) & 1u) != 0;
            }
            if (ok && eb.nf > 0) {
                for (int q = 0; q < (int)eb.nf; ++q) {
                    if (eb.fan_mask[q] != FULL_MASK) {
                        if (W.fan_c[j][q] < 0) W.fan_c[j][q] = (int8_t)get_fan(j, q);
                        ++ops;
                        if (!((eb.fan_mask[q] >> W.fan_c[j][q]) & 1u)) { ok = false; break; }
                    }
                }
            }
            b_stamp_fwd[t][bid] = dstmp;
            b_val_fwd[t][bid] = ok ? 1 : 0;
            return ok;
        };

        auto check_bimod_rev = [&](int t, u32 bid) -> bool {
            if (b_stamp_rev[t][bid] == dstmp) {
                ++ops;
                return b_val_rev[t][bid] != 0;
            }
            const ElemBimodule& eb = bimodules[bid];
            int j_sp = (1 - t + h) % h;
            int j_hat = (2 - t + h) % h;
            ++ops;
            bool ok = ((eb.sp_mask >> W.sp_c[j_sp]) & 1u) != 0;
            if (ok && eb.hat_mask != FULL_MASK) {
                if (W.hat_c[j_hat] < 0) W.hat_c[j_hat] = (int8_t)get_hat(j_hat);
                ++ops;
                ok = ((eb.hat_mask >> W.hat_c[j_hat]) & 1u) != 0;
            }
            if (ok && eb.nf > 0) {
                int nf = (int)eb.nf;
                for (int q = 0; q < nf; ++q) {
                    if (eb.fan_mask[q] != FULL_MASK) {
                        int rq = nf - 1 - q;
                        if (W.fan_c[j_sp][rq] < 0) W.fan_c[j_sp][rq] = (int8_t)get_fan(j_sp, rq);
                        ++ops;
                        if (!((eb.fan_mask[q] >> W.fan_c[j_sp][rq]) & 1u)) { ok = false; break; }
                    }
                }
            }
            b_stamp_rev[t][bid] = dstmp;
            b_val_rev[t][bid] = ok ? 1 : 0;
            return ok;
        };

        auto check_rcap_fwd = [&](u32 rid) -> bool {
            if (r_stamp_fwd[rid] == dstmp) {
                ++ops;
                return r_val_fwd[rid] != 0;
            }
            const RightCap& rc = rcaps[rid];
            bool ok = true;
            if (rc.hat2_mask != FULL_MASK) {
                if (W.hat_c[2] < 0) W.hat_c[2] = (int8_t)get_hat(2);
                ++ops;
                ok = ((rc.hat2_mask >> W.hat_c[2]) & 1u) != 0;
            }
            if (ok && rc.nf2 > 0) {
                for (int q = 0; q < (int)rc.nf2; ++q) {
                    if (rc.fan2_mask[q] != FULL_MASK) {
                        if (W.fan_c[2][q] < 0) W.fan_c[2][q] = (int8_t)get_fan(2, q);
                        ++ops;
                        if (!((rc.fan2_mask[q] >> W.fan_c[2][q]) & 1u)) { ok = false; break; }
                    }
                }
            }
            r_stamp_fwd[rid] = dstmp;
            r_val_fwd[rid] = ok ? 1 : 0;
            return ok;
        };

        auto check_rcap_rev = [&](u32 rid) -> bool {
            if (r_stamp_rev[rid] == dstmp) {
                ++ops;
                return r_val_rev[rid] != 0;
            }
            const RightCap& rc = rcaps[rid];
            bool ok = true;
            if (rc.hat2_mask != FULL_MASK) {
                if (W.hat_c[3] < 0) W.hat_c[3] = (int8_t)get_hat(3);
                ++ops;
                ok = ((rc.hat2_mask >> W.hat_c[3]) & 1u) != 0;
            }
            if (ok && rc.nf2 > 0) {
                int nf2 = (int)rc.nf2;
                for (int q = 0; q < nf2; ++q) {
                    if (rc.fan2_mask[q] != FULL_MASK) {
                        int rq = nf2 - 1 - q;
                        if (W.fan_c[2][rq] < 0) W.fan_c[2][rq] = (int8_t)get_fan(2, rq);
                        ++ops;
                        if (!((rc.fan2_mask[q] >> W.fan_c[2][rq]) & 1u)) { ok = false; break; }
                    }
                }
            }
            r_stamp_rev[rid] = dstmp;
            r_val_rev[rid] = ok ? 1 : 0;
            return ok;
        };

        int cur_st[256], cur_v[256];
        int nxt_st[256];

        auto contract_pass = [&](const BimoduleSchema& S, bool rev_dir) -> int {
            int n_act = 0;
            for (auto [st0, c0] : S.l_vec) {
                cur_st[n_act] = st0;
                cur_v[n_act] = bool_semiring_ablation ? 1 : c0;
                ++n_act;
            }
            for (int t = 0; t < k; ++t) {
                if (n_act == 0) return 0; // Sparse zero-vector early annihilation!
                int sstmp = next_step_stamp();
                int n_nxt = 0;
                for (int ai = 0; ai < n_act; ++ai) {
                    int u_src = cur_st[ai];
                    int u_val = cur_v[ai];
                    for (const auto& tr : S.m_adj[u_src]) {
                        bool match = rev_dir ? check_bimod_rev(t, tr.b_id) : check_bimod_fwd(t, tr.b_id);
                        if (match) {
                            ++ops; // sparse matrix-vector multiply-add step
                            int dst = (int)tr.dst;
                            int prod = bool_semiring_ablation ? 1 : (u_val * tr.mult);
                            if (state_touch_stamp[dst] != sstmp) {
                                state_touch_stamp[dst] = sstmp;
                                state_acc[dst] = prod;
                                nxt_st[n_nxt++] = dst;
                            } else {
                                if (bool_semiring_ablation) state_acc[dst] |= 1;
                                else state_acc[dst] += prod;
                            }
                        }
                    }
                }
                n_act = n_nxt;
                for (int ni = 0; ni < n_act; ++ni) {
                    cur_st[ni] = nxt_st[ni];
                    cur_v[ni] = state_acc[nxt_st[ni]];
                }
            }
            int mult_sum = 0;
            for (int ai = 0; ai < n_act; ++ai) {
                int u_src = cur_st[ai];
                int u_val = cur_v[ai];
                for (const auto& rc : S.r_adj[u_src]) {
                    bool match = rev_dir ? check_rcap_rev(rc.r_id) : check_rcap_fwd(rc.r_id);
                    if (match) {
                        ++ops;
                        if (bool_semiring_ablation) mult_sum |= 1;
                        else mult_sum += u_val * rc.mult;
                    }
                }
            }
            return mult_sum;
        };

        int total_flow = 0;
        for (int s_idx : s_list) {
            const BimoduleSchema& S = schemas[s_idx];
            int mf = contract_pass(S, false);
            int mr = S.is_pair ? contract_pass(S, true) : 0;
            int tot_m = bool_semiring_ablation ? ((mf | mr) ? 1 : 0) : (mf + mr);
            if (tot_m != 0) total_flow += S.weight * tot_m;
        }
        return total_flow;
    }

    void discharge_mps_csr(
        const CSRMesh& M,
        std::vector<i64>& charges,
        i64& out_ops,
        bool bool_semiring_ablation = false
    ) const {
        charges.resize(M.V);
        for (int u = 0; u < M.V; ++u) charges[u] = (i64)scale_M * (6 - M.deg[u]);
        i64 ops = 0;
        LocalWheelCache W;
        for (int u = 0; u < M.V; ++u) {
            int du = M.deg[u];
            if (du < 5 || du > 8) continue;
            W.du = du;
            int off_u = M.offset[u];
            for (int i = 0; i < du; ++i) {
                int v = M.he_to[off_u + i];
                int a_u = (i + du - 2) % du;
                for (int j = 0; j < du; ++j) {
                    W.sp_c[j] = M.deg_code[M.he_to[off_u + (a_u + j) % du]];
                    W.hat_c[j] = -1;
                    W.fan_c[j][0] = W.fan_c[j][1] = W.fan_c[j][2] = -1;
                }
                auto get_hat = [&](int j) -> u8 {
                    int d_uj = off_u + (a_u + j) % du;
                    int x = M.he_to[d_uj];
                    int idx_u = M.he_twin_pos[d_uj];
                    return M.deg_code[M.he_to[M.offset[x] + (idx_u + 2) % M.deg[x]]];
                };
                auto get_fan = [&](int j, int q) -> u8 {
                    int d_uj = off_u + (a_u + j) % du;
                    int x = M.he_to[d_uj];
                    int idx_u = M.he_twin_pos[d_uj];
                    return M.deg_code[M.he_to[M.offset[x] + (idx_u + 3 + q) % M.deg[x]]];
                };
                int flow = eval_dart_mps_generic(W, get_hat, get_fan, ops, bool_semiring_ablation);
                if (flow != 0) {
                    charges[u] -= flow;
                    charges[v] += flow;
                }
            }
        }
        out_ops = ops;
    }
};

// ============================================================================
// 5. Kempe Closure & Constructive Planar 4-Coloring Engine
// ============================================================================

struct RingKempeBasis {
    int r = 0;
    u32 FULL = 0;
    u64 n_classes = 0;
    int NCH = 0;
    u64 CNT[20][5][2];
    u64 RA[20][5][4][4];
    struct RT { u32 d; u8 ns; };
    RT RTAB[5][16][256];
    std::vector<std::pair<u32, u32>> reps;
    struct PSet { int t = 0; std::vector<u32> blk; };
    PSet MAXP[10];

    void init(int ring_r) {
        r = ring_r;
        FULL = (1u << r) - 1u;
        std::memset(CNT, 0, sizeof(CNT));
        std::memset(RA, 0, sizeof(RA));
        for (int u = 0; u <= 4; ++u) for (int z = 0; z < 2; ++z) CNT[r][u][z] = z ? 0 : 1;
        for (int i = r - 1; i >= 1; --i)
            for (int u = 1; u <= 4; ++u)
                for (int z = 0; z < 2; ++z) {
                    u64 s = 0;
                    if (!z) s += CNT[i + 1][u][1];
                    s += (u64)((u - 1) - (z ? 0 : 1)) * CNT[i + 1][u][0];
                    if (u < 4) s += CNT[i + 1][u + 1][0];
                    CNT[i][u][z] = s;
                }
        for (int i = 1; i < r; ++i)
            for (int u = 1; u <= 4; ++u)
                for (int l = 0; l < 4; ++l)
                    for (int c = 0; c < 4; ++c) {
                        u64 s = 0;
                        for (int cc = 0; cc < c; ++cc) {
                            if (cc == l || cc > u || cc > 3) continue;
                            s += CNT[i + 1][std::max(u, cc + 1)][cc == 0 ? 1 : 0];
                        }
                        RA[i][u][l][c] = s;
                    }
        n_classes = CNT[1][1][1];
        NCH = (r - 1 + 3) / 4;
        for (int ch = 0; ch < NCH; ++ch) {
            int lo = 1 + 4 * ch, len = std::min(4, r - lo);
            for (int st = 0; st < 16; ++st)
                for (int code = 0; code < 256; ++code) {
                    int used = st / 4 + 1, last = st % 4;
                    u64 rk = 0; bool okk = true;
                    for (int k = 0; k < len; ++k) {
                        int c = ((code >> k) & 1) | (((code >> (4 + k)) & 1) << 1);
                        if (c == last || c > used || c > 3) { okk = false; break; }
                        rk += RA[lo + k][used][last][c];
                        if (c == used) used++;
                        last = c;
                    }
                    RTAB[ch][st][code].d = okk ? (u32)rk : 0;
                    RTAB[ch][st][code].ns = okk ? (u8)((used - 1) * 4 + last) : 0;
                }
        }
        reps.resize(n_classes);
        std::function<void(int, int, int, u32, u32, u64)> gen =
            [&](int i, int used, int last, u32 q0, u32 q1, u64 rk) {
            if (i == r) { if (last != 0) reps[rk] = {q0, q1}; return; }
            for (int c = 0; c <= std::min(3, used); ++c) {
                if (c == last) continue;
                gen(i + 1, std::max(used, c + 1), c, q0 | ((c & 1) ? (1u << i) : 0u), q1 | ((c & 2) ? (1u << i) : 0u), rk + RA[i][used][last][c]);
            }
        };
        gen(1, 1, 0, 0, 0, 0);

        auto set_partitions = [](int t) {
            std::vector<std::vector<std::vector<int>>> out;
            std::vector<std::vector<int>> cur;
            std::function<void(int)> rec = [&](int e) {
                if (e == t) { out.push_back(cur); return; }
                for (size_t b = 0; b < cur.size(); ++b) { cur[b].push_back(e); rec(e + 1); cur[b].pop_back(); }
                cur.push_back({e}); rec(e + 1); cur.pop_back();
            };
            rec(0);
            return out;
        };
        auto crossing = [](const std::vector<std::vector<int>>& P) {
            for (size_t i = 0; i < P.size(); ++i)
                for (size_t j = i + 1; j < P.size(); ++j)
                    for (int a1 : P[i]) for (int a2 : P[i]) if (a1 < a2)
                        for (int b1 : P[j]) for (int b2 : P[j]) if (b1 < b2)
                            if ((a1 < b1 && b1 < a2 && a2 < b2) || (b1 < a1 && a1 < b2 && b2 < a2)) return true;
            return false;
        };
        for (int t = 1; t <= r / 2; ++t) {
            auto parts = set_partitions(t);
            PSet& ps = MAXP[t]; ps.t = t; ps.blk.clear();
            for (const auto& pi : parts) {
                if (crossing(pi)) continue;
                std::vector<std::vector<int>> ab;
                for (const auto& B : pi) { std::vector<int> b; for (int x : B) b.push_back(2 * x); ab.push_back(b); }
                std::vector<int> par(2 * t); std::iota(par.begin(), par.end(), 0);
                auto fnd = [&](int c) { while (par[c] != c) c = par[c]; return c; };
                for (const auto& B : ab) for (size_t i = 1; i < B.size(); ++i) par[fnd(B[i])] = fnd(B[0]);
                auto sep = [&](int x, int y) {
                    for (const auto& B : ab) {
                        bool ins = false, outs = false;
                        for (int b : B) { if (x < b && b < y) ins = true; if (b < x || b > y) outs = true; }
                        if (ins && outs) return true;
                    }
                    return false;
                };
                for (int i = 0; i < t; ++i)
                    for (int j = i + 1; j < t; ++j)
                        if (!sep(2 * i + 1, 2 * j + 1)) par[fnd(2 * j + 1)] = fnd(2 * i + 1);
                int r0 = fnd(0);
                std::map<int, u32> msk;
                for (int i = 0; i < 2 * t; ++i) { int rt = fnd(i); if (rt != r0) msk[rt] |= (1u << i); }
                for (auto& kv : msk) ps.blk.push_back(kv.second);
            }
        }
    }

    inline u64 canon_rank(u32 q0, u32 q1) const {
        u32 mk[4] = {~q0 & ~q1 & FULL, q0 & ~q1 & FULL, ~q0 & q1 & FULL, q0 & q1 & FULL};
        int f[4];
        for (int v = 0; v < 4; ++v) f[v] = mk[v] ? __builtin_ctz(mk[v]) : 64;
        u32 c0 = 0, c1 = 0;
        for (int v = 0; v < 4; ++v) {
            int L = (f[0] < f[v]) + (f[1] < f[v]) + (f[2] < f[v]) + (f[3] < f[v]);
            if (L & 1) c0 |= mk[v];
            if (L & 2) c1 |= mk[v];
        }
        u64 rk = 0; int st = 0;
        for (int ch = 0; ch < NCH; ++ch) {
            int lo = 1 + 4 * ch;
            int code = ((c0 >> lo) & 15) | (((c1 >> lo) & 15) << 4);
            const RT& e = RTAB[ch][st][code];
            rk += e.d; st = e.ns;
        }
        return rk;
    }

    inline u64 rank_colors(const int* cols, int* out_lab = nullptr) const {
        u32 q0 = 0, q1 = 0;
        for (int i = 0; i < r; ++i) {
            if (cols[i] & 1) q0 |= (1u << i);
            if (cols[i] & 2) q1 |= (1u << i);
        }
        if (out_lab) {
            u32 mk[4] = {~q0 & ~q1 & FULL, q0 & ~q1 & FULL, ~q0 & q1 & FULL, q0 & q1 & FULL};
            int f[4];
            for (int v = 0; v < 4; ++v) f[v] = mk[v] ? __builtin_ctz(mk[v]) : 64;
            for (int v = 0; v < 4; ++v) out_lab[v] = (f[0] < f[v]) + (f[1] < f[v]) + (f[2] < f[v]) + (f[3] < f[v]);
        }
        return canon_rank(q0, q1);
    }
};

struct ConfigDef {
    int id = 0;
    std::string name, kind;
    int ring = 0, m = 0;
    std::vector<int> deg;
    std::vector<std::vector<std::pair<u8, int>>> rot;
    std::vector<std::pair<int, int>> eqR, eqI;
    int ring_merges = 0;
    std::vector<int> order;
    std::vector<std::pair<int, int>> parent_info;
    std::vector<std::vector<int>> ring_adj, int_adj;
    std::vector<int> comp_lbl;
};

static std::vector<ConfigDef> load_compiled_pool(const std::string& path) {
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open compiled pool: " << path << "\n"; std::exit(2); }
    int n_cfgs = 0; in >> n_cfgs;
    std::vector<ConfigDef> pool(n_cfgs);
    for (int idx = 0; idx < n_cfgs; ++idx) {
        ConfigDef& c = pool[idx];
        int neqR = 0, neqI = 0;
        in >> c.id >> c.name >> c.kind >> c.ring >> c.m >> neqR >> neqI;
        c.eqR.resize(neqR); for (int i = 0; i < neqR; ++i) in >> c.eqR[i].first >> c.eqR[i].second;
        c.eqI.resize(neqI); for (int i = 0; i < neqI; ++i) in >> c.eqI[i].first >> c.eqI[i].second;
        c.deg.resize(c.m); for (int a = 0; a < c.m; ++a) in >> c.deg[a];
        c.rot.resize(c.m); c.ring_adj.assign(c.m, {}); c.int_adj.assign(c.m, {});
        for (int a = 0; a < c.m; ++a) {
            int g = 0; in >> g; c.rot[a].resize(g);
            for (int k = 0; k < g; ++k) {
                int kd, val; in >> kd >> val;
                c.rot[a][k] = {(u8)kd, val};
                if (kd == 0) c.int_adj[a].push_back(val);
                else c.ring_adj[a].push_back(val);
            }
        }
        c.order = {0}; c.parent_info = {{-1, -1}};
        std::vector<char> seen(c.m, 0); seen[0] = 1;
        for (size_t qi = 0; qi < c.order.size(); ++qi) {
            int u = c.order[qi];
            for (auto [kd, val] : c.rot[u]) {
                if (kd == 0 && !seen[val]) {
                    seen[val] = 1;
                    int pos_u = -1;
                    for (int p = 0; p < (int)c.rot[val].size(); ++p)
                        if (c.rot[val][p].first == 0 && c.rot[val][p].second == u) { pos_u = p; break; }
                    c.order.push_back(val);
                    c.parent_info.push_back({u, pos_u});
                }
            }
        }
        c.comp_lbl.resize(c.m + c.ring);
        std::iota(c.comp_lbl.begin(), c.comp_lbl.end(), 0);
        std::function<int(int)> fnd = [&](int x) { return c.comp_lbl[x] == x ? x : c.comp_lbl[x] = fnd(c.comp_lbl[x]); };
        for (auto [t, a] : c.eqR) c.comp_lbl[fnd(a)] = fnd(c.m + t);
        for (auto [a, b] : c.eqI) c.comp_lbl[fnd(a)] = fnd(b);
        for (int i = 0; i < c.m + c.ring; ++i) c.comp_lbl[i] = fnd(i);
        for (int s = 0; s < c.ring; ++s)
            for (int t = s + 1; t < c.ring; ++t)
                if (c.comp_lbl[c.m + s] == c.comp_lbl[c.m + t]) ++c.ring_merges;
    }
    return pool;
}

struct ConfigKempeTable {
    std::vector<u8> level, split;
    std::vector<int> int_order;
    std::vector<std::vector<int>> back_ring, back_int;
};

class KempeCache {
public:
    RingKempeBasis basis[19];
    bool basis_ready[19] = {false};
    std::unordered_map<int, ConfigKempeTable> tables;

    const RingKempeBasis& get_basis(int r) {
        if (!basis_ready[r]) { basis[r].init(r); basis_ready[r] = true; }
        return basis[r];
    }

    const ConfigKempeTable& get_table(const ConfigDef& cfg) {
        auto it = tables.find(cfg.id);
        if (it != tables.end()) return it->second;
        const RingKempeBasis& B = get_basis(cfg.ring);
        ConfigKempeTable T;
        u64 N = B.n_classes;
        T.level.assign(N, 255); T.split.assign(N, 0);

        std::vector<char> placed(cfg.m, 0);
        for (int step = 0; step < cfg.m; ++step) {
            int best_a = -1, best_sc = -1;
            for (int a = 0; a < cfg.m; ++a) {
                if (placed[a]) continue;
                int sc = (int)cfg.ring_adj[a].size() * 2;
                for (int nb : cfg.int_adj[a]) if (placed[nb]) sc += 3;
                if (sc > best_sc) { best_sc = sc; best_a = a; }
            }
            placed[best_a] = 1; T.int_order.push_back(best_a);
        }
        std::vector<int> pos_in_ord(cfg.m);
        for (int i = 0; i < cfg.m; ++i) pos_in_ord[T.int_order[i]] = i;
        T.back_ring.resize(cfg.m); T.back_int.resize(cfg.m);
        for (int i = 0; i < cfg.m; ++i) {
            int a = T.int_order[i];
            T.back_ring[i] = cfg.ring_adj[a];
            for (int nb : cfg.int_adj[a]) if (pos_in_ord[nb] < i) T.back_int[i].push_back(pos_in_ord[nb]);
        }

        int ic[32], rc[32];
        std::function<bool(int)> ext_rec = [&](int step) -> bool {
            if (step == cfg.m) return true;
            u8 used_m = 0;
            for (int t : T.back_ring[step]) used_m |= (u8)(1u << rc[t]);
            for (int pi : T.back_int[step]) used_m |= (u8)(1u << ic[pi]);
            u8 avail = (~used_m) & 15u;
            while (avail) {
                int c = __builtin_ctz(avail); avail &= (avail - 1); ic[step] = c;
                if (ext_rec(step + 1)) return true;
            }
            return false;
        };
        for (u64 idx = 0; idx < N; ++idx) {
            auto [q0, q1] = B.reps[idx];
            for (int v = 0; v < cfg.ring; ++v) rc[v] = ((q0 >> v) & 1) | (((q1 >> v) & 1) << 1);
            if (ext_rec(0)) T.level[idx] = 0;
        }

        int r = cfg.ring;
        std::vector<int> prog(3 * N, 0);
        const int DEAD = 1 << 30;
        for (int pass = 1; pass <= 250; ++pass) {
            std::vector<std::pair<u64, u8>> newly_good;
            for (u64 idx = 0; idx < N; ++idx) {
                if (T.level[idx] != 255) continue;
                auto [q0, q1] = B.reps[idx];
                for (int x = 1; x <= 3; ++x) {
                    size_t slot = 3 * idx + (x - 1);
                    if (prog[slot] == DEAD) continue;
                    u32 typ = 0;
                    for (int v = 0; v < r; ++v) {
                        int c = ((q0 >> v) & 1) | (((q1 >> v) & 1) << 1);
                        if (c == 0 || c == x) typ |= (1u << v);
                    }
                    if (typ == 0 || typ == B.FULL) { prog[slot] = DEAD; continue; }
                    u32 run_mask[20]; int n_runs = 0, s0 = 0;
                    for (int v = 0; v < r; ++v) {
                        int vp = (v + r - 1) % r;
                        if (((typ >> v) & 1) && !((typ >> vp) & 1)) { s0 = v; break; }
                    }
                    int cur_v = s0, visited = 0;
                    while (visited < r) {
                        int cur_t = (typ >> cur_v) & 1; u32 rm = 0;
                        while (visited < r && (((typ >> cur_v) & 1) == cur_t)) {
                            rm |= (1u << cur_v); cur_v = (cur_v + 1) % r; ++visited;
                        }
                        run_mask[n_runs++] = rm;
                    }
                    int t = n_runs / 2;
                    if (t == 0) { prog[slot] = DEAD; continue; }
                    const auto& ps = B.MAXP[t];
                    int n_parts = (int)ps.blk.size() / t, p_idx = prog[slot];
                    bool all_sat = true;
                    while (p_idx < n_parts) {
                        u32 vblk[10] = {0};
                        for (int b = 0; b < t; ++b) {
                            u32 rmask = ps.blk[p_idx * t + b];
                            while (rmask) { int ri = __builtin_ctz(rmask); rmask &= (rmask - 1); vblk[b] |= run_mask[ri]; }
                        }
                        bool sat = false;
                        for (int sm = 1; sm < (1 << t); ++sm) {
                            u32 flip_v = 0;
                            for (int b = 0; b < t; ++b) if ((sm >> b) & 1) flip_v |= vblk[b];
                            u64 rk2 = B.canon_rank(q0 ^ ((x & 1) ? flip_v : 0u), q1 ^ ((x & 2) ? flip_v : 0u));
                            if (T.level[rk2] < pass) { sat = true; break; }
                        }
                        if (sat) ++p_idx;
                        else { all_sat = false; break; }
                    }
                    prog[slot] = p_idx;
                    if (all_sat) { newly_good.push_back({idx, (u8)x}); break; }
                }
            }
            if (newly_good.empty()) break;
            for (auto [idx, sp] : newly_good) { T.level[idx] = (u8)pass; T.split[idx] = sp; }
        }
        return tables.emplace(cfg.id, std::move(T)).first->second;
    }

    bool color_interior(const ConfigDef& cfg, const ConfigKempeTable& T, const int* rc, int* out_ic) const {
        int ic_ord[32];
        std::function<bool(int)> rec = [&](int step) -> bool {
            if (step == cfg.m) return true;
            u8 used_m = 0;
            for (int t : T.back_ring[step]) used_m |= (u8)(1u << rc[t]);
            for (int pi : T.back_int[step]) used_m |= (u8)(1u << ic_ord[pi]);
            u8 avail = (~used_m) & 15u;
            while (avail) {
                int c = __builtin_ctz(avail); avail &= (avail - 1); ic_ord[step] = c;
                if (rec(step + 1)) return true;
            }
            return false;
        };
        if (!rec(0)) return false;
        for (int i = 0; i < cfg.m; ++i) out_ic[T.int_order[i]] = ic_ord[i];
        return true;
    }
};

struct RotOccTrie {
    struct Node {
        int child[9];
        std::vector<int> cand_indices;
        Node() { std::fill(std::begin(child), std::end(child), -1); }
    };
    std::vector<const ConfigDef*> active_cfgs;
    std::vector<Node> nodes;
    int root_by_deg[16];

    void build(std::vector<const ConfigDef*> cfgs) {
        std::sort(cfgs.begin(), cfgs.end(), [](const ConfigDef* a, const ConfigDef* b) {
            if (a->ring != b->ring) return a->ring < b->ring;
            if (a->m != b->m) return a->m < b->m;
            return a->id < b->id;
        });
        active_cfgs = std::move(cfgs);
        nodes.clear();
        std::fill(std::begin(root_by_deg), std::end(root_by_deg), -1);
        for (int ci = 0; ci < (int)active_cfgs.size(); ++ci) {
            const ConfigDef* c = active_cfgs[ci];
            int g0 = c->deg[0];
            if (g0 >= 16) continue;
            if (root_by_deg[g0] < 0) { root_by_deg[g0] = (int)nodes.size(); nodes.emplace_back(); }
            int cur = root_by_deg[g0];
            for (int k = 0; k < g0; ++k) {
                auto [kd, val] = c->rot[0][k];
                int sym = (kd == 0) ? ((c->deg[val] <= 12) ? (c->deg[val] - 4) : 8) : 0;
                if (nodes[cur].child[sym] < 0) {
                    int nid = (int)nodes.size(); nodes.emplace_back(); nodes[cur].child[sym] = nid;
                }
                cur = nodes[cur].child[sym];
            }
            nodes[cur].cand_indices.push_back(ci);
        }
    }
};

enum class ColorMode {
    TEXTBOOK_FLAT_LINEAR,
    TEXTBOOK_BIMODULE_MPS,
    TEXTBOOK_TRIE_DAG,
    INC_BIMODULE_MPS
};

struct ColorStats {
    i64 ops_a_discharge = 0;
    i64 ops_b_rotocc = 0;
    i64 ops_c_reduce = 0;
    i64 ops_d_kempe = 0;
    i64 reductions_D = 0;
    i64 reductions_C = 0;
    i64 deg34_steps = 0;
    i64 sep_tri_splits = 0;
    double color_wall_ms = 0.0;
    double kempe_precomp_ms = 0.0;
    bool valid_4coloring = false;
};

struct ReductionMatch {
    const ConfigDef* cfg = nullptr;
    int sg = 1;
    std::vector<int> phi, rho;
};

class BimoduleColorRunner {
public:
    const FlatAndTrieDischarger& flat_dis;
    const BimoduleMPSEngine& mps_dis;
    const RotOccTrie& ctrie;
    KempeCache& kcache;
    ColorMode mode;
    ColorStats st;

    BimoduleColorRunner(
        const FlatAndTrieDischarger& fd,
        const BimoduleMPSEngine& md,
        const RotOccTrie& ct,
        KempeCache& kc,
        ColorMode m
    ) : flat_dis(fd), mps_dis(md), ctrie(ct), kcache(kc), mode(m) {}

    struct SubGraph {
        int N_cap = 0, alive_cnt = 0;
        std::vector<char> alive;
        std::vector<std::vector<int>> rot;
        std::vector<i64> charge;
        std::vector<int> col;
        mutable std::vector<int> stamp_arr;
        mutable int cur_stamp = 1;
        int next_stamp() const {
            if (++cur_stamp > 1000000000) { std::fill(stamp_arr.begin(), stamp_arr.end(), 0); cur_stamp = 1; }
            return cur_stamp;
        }
    };

    int eval_dart_dyn(const SubGraph& G, int u, int i_in_u, i64& step_acc) const {
        const auto& ru = G.rot[u];
        int du = (int)ru.size();
        if (du < 5 || du > 8) return 0;
        int a_u = (i_in_u + du - 2) % du;

        if (mode == ColorMode::TEXTBOOK_BIMODULE_MPS || mode == ColorMode::INC_BIMODULE_MPS) {
            BimoduleMPSEngine::LocalWheelCache W;
            W.du = du;
            for (int j = 0; j < du; ++j) {
                W.sp_c[j] = deg_to_code((int)G.rot[ru[(a_u + j) % du]].size());
                W.hat_c[j] = -1;
                W.fan_c[j][0] = W.fan_c[j][1] = W.fan_c[j][2] = -1;
            }
            auto get_hat = [&](int j) -> u8 {
                int x = ru[(a_u + j) % du];
                const auto& rx = G.rot[x];
                int dx = (int)rx.size(), idx_u = 0;
                while (rx[idx_u] != u) ++idx_u;
                return deg_to_code((int)G.rot[rx[(idx_u + 2) % dx]].size());
            };
            auto get_fan = [&](int j, int q) -> u8 {
                int x = ru[(a_u + j) % du];
                const auto& rx = G.rot[x];
                int dx = (int)rx.size(), idx_u = 0;
                while (rx[idx_u] != u) ++idx_u;
                return deg_to_code((int)G.rot[rx[(idx_u + 3 + q) % dx]].size());
            };
            return mps_dis.eval_dart_mps_generic(W, get_hat, get_fan, step_acc, false);
        }

        auto eval_op = [&](const SlotOp& op) -> u8 {
            int x = ru[(a_u + op.idx) % du];
            if (op.kind == SK_U_SPOKE) return deg_to_code((int)G.rot[x].size());
            const auto& rx = G.rot[x];
            int dx = (int)rx.size(), idx_u = 0;
            while (rx[idx_u] != u) ++idx_u;
            if (op.kind == SK_U_HAT) return deg_to_code((int)G.rot[rx[(idx_u + 2) % dx]].size());
            return deg_to_code((int)G.rot[rx[(idx_u + 3 + op.q) % dx]].size());
        };

        if (mode == ColorMode::TEXTBOOK_FLAT_LINEAR) {
            int flow = 0;
            for (const auto& r : flat_dis.linear_by_nu[du]) {
                bool ok = true;
                for (const auto& [op, mask] : r.conds) {
                    ++step_acc;
                    if (!((mask >> eval_op(op)) & 1u)) { ok = false; break; }
                }
                if (ok) flow += r.weight;
            }
            return flow;
        } else {
            int node = flat_dis.root_for_nu[du];
            while (node >= 0) {
                const DAGNode& nd = flat_dis.dag[node];
                node = nd.child[eval_op(nd.op)];
                ++step_acc;
            }
            return flat_dis.leaves[-node - 1];
        }
    }

    void full_recompute_charges(SubGraph& G) {
        for (int u = 0; u < G.N_cap; ++u) {
            if (G.alive[u]) {
                G.charge[u] = (i64)mps_dis.scale_M * (6 - (int)G.rot[u].size());
                st.ops_a_discharge++;
            } else {
                G.charge[u] = 0;
            }
        }
        for (int u = 0; u < G.N_cap; ++u) {
            if (!G.alive[u]) continue;
            int du = (int)G.rot[u].size();
            if (du < 5 || du > 8) continue;
            for (int i = 0; i < du; ++i) {
                int flow = eval_dart_dyn(G, u, i, st.ops_a_discharge);
                if (flow != 0) {
                    G.charge[u] -= flow;
                    G.charge[G.rot[u][i]] += flow;
                }
            }
        }
    }

    std::vector<int> collect_ball_k(const SubGraph& G, const std::vector<int>& seeds, int max_k) {
        int stmp = G.next_stamp();
        std::vector<std::pair<int, int>> q;
        q.reserve(192);
        for (int s : seeds) {
            if (s >= 0 && s < G.N_cap && G.alive[s] && G.stamp_arr[s] != stmp) {
                G.stamp_arr[s] = stmp;
                q.push_back({s, 0});
            }
        }
        for (size_t qi = 0; qi < q.size(); ++qi) {
            auto [u, d] = q[qi];
            st.ops_a_discharge++;
            if (d >= max_k) continue;
            for (int nb : G.rot[u]) {
                if (G.alive[nb] && G.stamp_arr[nb] != stmp) {
                    G.stamp_arr[nb] = stmp;
                    q.push_back({nb, d + 1});
                }
            }
        }
        std::vector<int> out;
        out.reserve(q.size());
        for (auto [u, _] : q) out.push_back(u);
        return out;
    }

    void incremental_charge_apply(SubGraph& G, const std::vector<int>& ball_verts, int sign) {
        for (int u : ball_verts) {
            if (!G.alive[u]) continue;
            G.charge[u] += sign * (i64)mps_dis.scale_M * (6 - (int)G.rot[u].size());
            int du = (int)G.rot[u].size();
            if (du >= 5 && du <= 8) {
                for (int i = 0; i < du; ++i) {
                    int flow = eval_dart_dyn(G, u, i, st.ops_a_discharge);
                    if (flow != 0) {
                        G.charge[u] -= sign * flow;
                        G.charge[G.rot[u][i]] += sign * flow;
                    }
                }
            }
        }
    }

    bool find_sep_tri_on_vertex(const SubGraph& G, int a, int& out_b, int& out_c) {
        if (!G.alive[a]) return false;
        const auto& ra = G.rot[a];
        int da = (int)ra.size();
        int stmp = G.next_stamp();
        for (int x : ra) G.stamp_arr[x] = stmp;
        st.ops_c_reduce += da;
        for (int i = 0; i < da; ++i) {
            int b = ra[i], f1 = ra[(i + 1) % da], f2 = ra[(i + da - 1) % da];
            for (int c : G.rot[b]) {
                st.ops_c_reduce++;
                if (G.stamp_arr[c] == stmp && c != f1 && c != f2) { out_b = b; out_c = c; return true; }
            }
        }
        return false;
    }

    bool find_any_sep_tri_global(const SubGraph& G, int& out_a, int& out_b, int& out_c) {
        for (int a = 0; a < G.N_cap; ++a) {
            if (!G.alive[a]) continue;
            int b, c;
            if (find_sep_tri_on_vertex(G, a, b, c)) { out_a = a; out_b = b; out_c = c; return true; }
        }
        return false;
    }

    bool try_match_at_vertex(const SubGraph& G, const RotOccTrie& trie, int v0, ReductionMatch& out) {
        if (!G.alive[v0]) return false;
        const auto& rv0 = G.rot[v0];
        int g0 = (int)rv0.size();
        if (g0 >= 16 || trie.root_by_deg[g0] < 0) return false;
        int root = trie.root_by_deg[g0];

        auto verify_cand = [&](const ConfigDef* cfg, int sg, int sh0) -> bool {
            int m = cfg->m, r = cfg->ring;
            std::vector<int> phi(m, -1), rho(r, -1);
            phi[0] = v0;
            std::function<bool(int)> dfs = [&](int step) -> bool {
                if (step == m) return true;
                int a = cfg->order[step], g = cfg->deg[a], v = phi[a];
                const auto& rfa = G.rot[v];
                if ((int)rfa.size() != g) return false;
                int sh = sh0;
                if (step > 0) {
                    auto [pa, pos_pa] = cfg->parent_info[step];
                    int v_pa = phi[pa], idx_pa = -1;
                    for (int i = 0; i < g; ++i) { st.ops_b_rotocc++; if (rfa[i] == v_pa) { idx_pa = i; break; } }
                    if (idx_pa < 0) return false;
                    sh = (idx_pa - sg * pos_pa % g + g) % g;
                }
                std::vector<int> added_phi, added_rho;
                bool ok = true;
                for (int k = 0; k < g; ++k) {
                    st.ops_b_rotocc++;
                    int fv = rfa[(sh + sg * k % g + g) % g];
                    auto [kd, val] = cfg->rot[a][k];
                    if (kd == 0) {
                        if (phi[val] == -1) {
                            if ((int)G.rot[fv].size() != cfg->deg[val]) { ok = false; break; }
                            for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                            if (!ok) break;
                            for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                            if (!ok) break;
                            phi[val] = fv; added_phi.push_back(val);
                        } else if (phi[val] != fv) { ok = false; break; }
                    } else {
                        for (int p = 0; p < m; ++p) if (phi[p] == fv) { ok = false; break; }
                        if (!ok) break;
                        if (rho[val] == -1) {
                            for (int t = 0; t < r; ++t) if (rho[t] == fv) { ok = false; break; }
                            if (!ok) break;
                            rho[val] = fv; added_rho.push_back(val);
                        } else if (rho[val] != fv) { ok = false; break; }
                    }
                }
                if (ok && dfs(step + 1)) return true;
                for (int val : added_phi) phi[val] = -1;
                for (int val : added_rho) rho[val] = -1;
                return false;
            };
            if (!dfs(0)) return false;
            if (cfg->ring_merges > 0) {
                for (int s = 0; s < r; ++s)
                    for (int t = s + 1; t < r; ++t)
                        if (cfg->comp_lbl[m + s] == cfg->comp_lbl[m + t]) {
                            int us = rho[s], ut = rho[t];
                            for (int nb : G.rot[us]) { st.ops_b_rotocc++; if (nb == ut) return false; }
                        }
            }
            out.cfg = cfg; out.sg = sg; out.phi = std::move(phi); out.rho = std::move(rho);
            return true;
        };

        for (int sg : {1, -1}) {
            for (int sh = 0; sh < g0; ++sh) {
                std::vector<int> cur_nodes = {root}, nxt_nodes;
                for (int k = 0; k < g0 && !cur_nodes.empty(); ++k) {
                    int fv = rv0[(sh + sg * k % g0 + g0) % g0];
                    int dn = (int)G.rot[fv].size();
                    int sym = (dn >= 5) ? ((dn <= 12) ? (dn - 4) : 8) : -1;
                    nxt_nodes.clear();
                    for (int nd : cur_nodes) {
                        st.ops_b_rotocc++;
                        int c_ring = trie.nodes[nd].child[0];
                        if (c_ring >= 0) nxt_nodes.push_back(c_ring);
                        if (sym >= 1) {
                            int c_int = trie.nodes[nd].child[sym];
                            if (c_int >= 0) nxt_nodes.push_back(c_int);
                        }
                    }
                    cur_nodes.swap(nxt_nodes);
                }
                std::vector<int> cands;
                for (int nd : cur_nodes) for (int ci : trie.nodes[nd].cand_indices) cands.push_back(ci);
                if (cands.size() > 1) std::sort(cands.begin(), cands.end());
                for (int ci : cands) if (verify_cand(trie.active_cfgs[ci], sg, sh)) return true;
            }
        }
        return false;
    }

    void contract_simple_edge_no_sep(SubGraph& G, int x, int y) {
        auto& rx = G.rot[x];
        auto& ry = G.rot[y];
        int dx = (int)rx.size(), dy = (int)ry.size();
        int ix = -1, if2_y = -1, if1_y = -1;
        for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
        assert(ix >= 0);
        int f1 = rx[(ix + 1) % dx], f2 = rx[(ix + dx - 1) % dx];
        for (int i = 0; i < dy; ++i) { if (ry[i] == f2) if2_y = i; if (ry[i] == f1) if1_y = i; }
        assert(if2_y >= 0 && if1_y >= 0);
        std::vector<int> mid;
        for (int i = (if2_y + 1) % dy; i != if1_y; i = (i + 1) % dy) if (ry[i] != x) mid.push_back(ry[i]);
        rx.erase(rx.begin() + ix);
        rx.insert(rx.begin() + ix, mid.begin(), mid.end());
        st.ops_c_reduce += dx + dy;
        auto& rf1 = G.rot[f1]; rf1.erase(std::find(rf1.begin(), rf1.end(), y));
        auto& rf2 = G.rot[f2]; rf2.erase(std::find(rf2.begin(), rf2.end(), y));
        for (int w : mid) {
            for (int& nb : G.rot[w]) { st.ops_c_reduce++; if (nb == y) { nb = x; break; } }
        }
        G.alive[y] = 0; G.charge[y] = 0; G.alive_cnt--;
    }

    void split_and_color_sep_tri(SubGraph& G, int a, int b, int c, std::queue<int>& low_q, std::queue<int>& pos_q) {
        st.sep_tri_splits++;
        const auto& ra = G.rot[a];
        int da = (int)ra.size(), ib = -1, ic = -1;
        for (int i = 0; i < da; ++i) { if (ra[i] == b) ib = i; if (ra[i] == c) ic = i; }
        std::vector<int> seeds1, seeds2;
        for (int i = (ib + 1) % da; i != ic; i = (i + 1) % da) seeds1.push_back(ra[i]);
        for (int i = (ic + 1) % da; i != ib; i = (i + 1) % da) seeds2.push_back(ra[i]);

        int st1 = G.next_stamp(), st2 = G.next_stamp(), s_bar = G.next_stamp();
        G.stamp_arr[a] = G.stamp_arr[b] = G.stamp_arr[c] = s_bar;
        std::vector<int> q1, q2;
        for (int x : seeds1) if (G.stamp_arr[x] != st1 && G.stamp_arr[x] != s_bar) { G.stamp_arr[x] = st1; q1.push_back(x); }
        for (int x : seeds2) if (G.stamp_arr[x] != st2 && G.stamp_arr[x] != s_bar) { G.stamp_arr[x] = st2; q2.push_back(x); }
        size_t h1 = 0, h2 = 0; int winner = 0;
        while (true) {
            if (h1 >= q1.size()) { winner = 1; break; }
            int u1 = q1[h1++]; st.ops_c_reduce++;
            for (int nb : G.rot[u1]) if (G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != st1) { G.stamp_arr[nb] = st1; q1.push_back(nb); }
            if (h2 >= q2.size()) { winner = 2; break; }
            int u2 = q2[h2++]; st.ops_c_reduce++;
            for (int nb : G.rot[u2]) if (G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != st2) { G.stamp_arr[nb] = st2; q2.push_back(nb); }
        }
        const std::vector<int>& V_small = (winner == 1) ? q1 : q2;
        int st_small = G.next_stamp();
        for (int v : V_small) G.stamp_arr[v] = st_small;

        int ns = 3 + (int)V_small.size();
        SubGraph Gs;
        Gs.N_cap = ns; Gs.alive_cnt = ns; Gs.alive.assign(ns, 1); Gs.rot.resize(ns);
        Gs.charge.assign(ns, 0); Gs.col.assign(ns, -1); Gs.stamp_arr.assign(ns + 8, 0);
        std::unordered_map<int, int> to_s;
        to_s[a] = 0; to_s[b] = 1; to_s[c] = 2;
        for (size_t i = 0; i < V_small.size(); ++i) to_s[V_small[i]] = 3 + (int)i;
        int tri[3] = {a, b, c};
        for (int ti = 0; ti < 3; ++ti) {
            for (int nb : G.rot[tri[ti]]) if (nb == a || nb == b || nb == c || G.stamp_arr[nb] == st_small) Gs.rot[ti].push_back(to_s[nb]);
            st.ops_c_reduce += (i64)G.rot[tri[ti]].size();
        }
        for (size_t i = 0; i < V_small.size(); ++i) {
            for (int nb : G.rot[V_small[i]]) { Gs.rot[3 + i].push_back(to_s[nb]); st.ops_c_reduce++; }
        }

        std::vector<int> saved_ra = G.rot[a], saved_rb = G.rot[b], saved_rc = G.rot[c];
        bool is_inc = (mode == ColorMode::INC_BIMODULE_MPS);
        std::vector<int> b3_pre;
        if (is_inc) {
            std::vector<int> seeds_abc = {a, b, c};
            for (int v : V_small) seeds_abc.push_back(v);
            b3_pre = collect_ball_k(G, seeds_abc, 3);
            incremental_charge_apply(G, b3_pre, -1);
        }
        for (int v : V_small) { G.alive[v] = 0; G.charge[v] = 0; }
        G.alive_cnt -= (int)V_small.size();
        auto filter_out_small = [&](int u) {
            int sm = G.next_stamp();
            for (int v : V_small) G.stamp_arr[v] = sm;
            std::vector<int> nr;
            for (int nb : G.rot[u]) if (G.stamp_arr[nb] != sm) nr.push_back(nb);
            G.rot[u].swap(nr);
        };
        filter_out_small(a); filter_out_small(b); filter_out_small(c);
        if (is_inc) {
            std::vector<int> b3_post;
            for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
            incremental_charge_apply(G, b3_post, +1);
            for (int u : b3_post) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }
        color_recursive(G, low_q, pos_q);
        full_recompute_charges(Gs);
        std::queue<int> lq_s, pq_s;
        for (int u = 0; u < Gs.N_cap; ++u) {
            if ((int)Gs.rot[u].size() <= 4) lq_s.push(u);
            else if (Gs.charge[u] > 0) pq_s.push(u);
        }
        color_recursive(Gs, lq_s, pq_s);

        int perm[4] = {-1, -1, -1, -1}; bool used_t[4] = {false, false, false, false};
        int src3[3] = {Gs.col[0], Gs.col[1], Gs.col[2]}, dst3[3] = {G.col[a], G.col[b], G.col[c]};
        for (int k = 0; k < 3; ++k) { perm[src3[k]] = dst3[k]; used_t[dst3[k]] = true; }
        for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
        for (size_t i = 0; i < V_small.size(); ++i) { G.col[V_small[i]] = perm[Gs.col[3 + i]]; st.ops_d_kempe++; }
        for (int v : V_small) G.alive[v] = 1;
        G.alive_cnt += (int)V_small.size();
        G.rot[a] = std::move(saved_ra); G.rot[b] = std::move(saved_rb); G.rot[c] = std::move(saved_rc);
    }

    void uncontract_and_kempe_color(SubGraph& G, const ReductionMatch& M) {
        const ConfigDef& cfg = *M.cfg;
        auto t_pre = std::chrono::steady_clock::now();
        const ConfigKempeTable& KT = kcache.get_table(cfg);
        st.kempe_precomp_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t_pre).count();
        const RingKempeBasis& B = kcache.get_basis(cfg.ring);
        int r = cfg.ring, m = cfg.m;
        int rc[32], lab[4], inv_lab[4];
        for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];
        u64 rk = B.rank_colors(rc, lab);
        st.ops_d_kempe += r;
        assert(KT.level[rk] != 255);

        while (KT.level[rk] > 0) {
            int cur_lv = KT.level[rk], th = KT.split[rk];
            for (int c = 0; c < 4; ++c) inv_lab[lab[c]] = c;
            int swap_col[4];
            for (int c = 0; c < 4; ++c) swap_col[c] = inv_lab[lab[c] ^ th];
            std::vector<std::vector<int>> comp_verts;
            std::vector<u32> comp_ring_mask;
            std::vector<int> ring_comp_id(r, -1);
            for (int t = 0; t < r; ++t) {
                if (ring_comp_id[t] >= 0) continue;
                int cid = (int)comp_verts.size(), start_v = M.rho[t];
                int cA = G.col[start_v], cB = swap_col[cA];
                int bfs_st = G.next_stamp();
                for (int iv : M.phi) G.stamp_arr[iv] = bfs_st;
                G.stamp_arr[start_v] = bfs_st;
                std::vector<int> cq = {start_v};
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi]; st.ops_d_kempe++;
                    for (int nb : G.rot[u]) {
                        st.ops_d_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bfs_st && (G.col[nb] == cA || G.col[nb] == cB)) {
                            G.stamp_arr[nb] = bfs_st; cq.push_back(nb);
                        }
                    }
                }
                u32 rmask = 0;
                for (int t2 = t; t2 < r; ++t2) if (G.stamp_arr[M.rho[t2]] == bfs_st) { ring_comp_id[t2] = cid; rmask |= (1u << t2); }
                comp_verts.push_back(std::move(cq)); comp_ring_mask.push_back(rmask);
            }
            int nc = (int)comp_verts.size(), best_sm = -1, best_lv = cur_lv, cand_rc[32];
            for (int sm = 1; sm < (1 << (nc - 1)); ++sm) {
                u32 flip_r = 0;
                for (int b = 1; b < nc; ++b) if ((sm >> (b - 1)) & 1) flip_r |= comp_ring_mask[b];
                for (int t = 0; t < r; ++t) cand_rc[t] = ((flip_r >> t) & 1) ? swap_col[rc[t]] : rc[t];
                u64 rk2 = B.rank_colors(cand_rc, nullptr);
                st.ops_d_kempe += r;
                if (KT.level[rk2] < best_lv) { best_lv = KT.level[rk2]; best_sm = sm; if (best_lv == 0) break; }
            }
            assert(best_sm > 0 && best_lv < cur_lv);
            for (int b = 1; b < nc; ++b) {
                if ((best_sm >> (b - 1)) & 1) {
                    for (int w : comp_verts[b]) { G.col[w] = swap_col[G.col[w]]; st.ops_d_kempe++; }
                }
            }
            for (int t = 0; t < r; ++t) rc[t] = G.col[M.rho[t]];
            rk = B.rank_colors(rc, lab);
        }
        int ic[32];
        bool ok = kcache.color_interior(cfg, KT, rc, ic);
        assert(ok);
        for (int a = 0; a < m; ++a) { G.col[M.phi[a]] = ic[a]; st.ops_d_kempe++; }
    }

    void color_recursive(SubGraph& G, std::queue<int>& low_q, std::queue<int>& pos_q) {
        if (G.alive_cnt <= 4) {
            int c = 0;
            for (int u = 0; u < G.N_cap; ++u) if (G.alive[u]) G.col[u] = c++;
            return;
        }
        bool is_inc = (mode == ColorMode::INC_BIMODULE_MPS);
        int low_v = -1;
        if (is_inc) {
            while (!low_q.empty()) {
                int u = low_q.front(); low_q.pop();
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        } else {
            for (int u = 0; u < G.N_cap; ++u) {
                st.ops_c_reduce++;
                if (G.alive[u] && (int)G.rot[u].size() <= 4) { low_v = u; break; }
            }
        }

        if (low_v >= 0) {
            st.deg34_steps++;
            int d = (int)G.rot[low_v].size();
            std::vector<int> nbrs = G.rot[low_v];
            std::vector<std::pair<int, std::vector<int>>> saved = {{low_v, G.rot[low_v]}};
            for (int w : nbrs) saved.push_back({w, G.rot[w]});
            std::vector<int> b3_pre;
            if (is_inc) {
                std::vector<int> seeds = nbrs; seeds.push_back(low_v);
                b3_pre = collect_ball_k(G, seeds, 3);
                incremental_charge_apply(G, b3_pre, -1);
            }
            G.alive[low_v] = 0; G.charge[low_v] = 0; G.alive_cnt--;
            if (d == 3) {
                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    rw.erase(std::find(rw.begin(), rw.end(), low_v));
                    st.ops_c_reduce += (i64)rw.size() + 1;
                }
            } else {
                bool adj02 = false;
                for (int nb : G.rot[nbrs[0]]) { st.ops_c_reduce++; if (nb == nbrs[2]) { adj02 = true; break; } }
                int da = adj02 ? nbrs[1] : nbrs[0], db = adj02 ? nbrs[3] : nbrs[2];
                for (int w : nbrs) {
                    auto& rw = G.rot[w];
                    auto it = std::find(rw.begin(), rw.end(), low_v);
                    if (w == da) *it = db;
                    else if (w == db) *it = da;
                    else rw.erase(it);
                    st.ops_c_reduce += (i64)rw.size() + 1;
                }
            }
            if (is_inc) {
                std::vector<int> b3_post;
                for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                incremental_charge_apply(G, b3_post, +1);
                for (int u : b3_post) {
                    if ((int)G.rot[u].size() <= 4) low_q.push(u);
                    else if (G.charge[u] > 0) pos_q.push(u);
                }
                for (int w : nbrs) {
                    int sb, sc;
                    if (G.alive[w] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, w, sb, sc)) {
                        split_and_color_sep_tri(G, w, sb, sc, low_q, pos_q);
                        goto restore_deg34;
                    }
                }
            }
            color_recursive(G, low_q, pos_q);
        restore_deg34:
            G.alive[low_v] = 1; G.alive_cnt++;
            for (size_t si = saved.size(); si-- > 0;) G.rot[saved[si].first] = std::move(saved[si].second);
            u8 used_m = 0;
            for (int w : nbrs) used_m |= (u8)(1u << G.col[w]);
            if (used_m != 15u) {
                G.col[low_v] = __builtin_ctz((~used_m) & 15u);
                st.ops_d_kempe++;
            } else {
                int w0 = nbrs[0], w1 = nbrs[1], w2 = nbrs[2];
                int c0 = G.col[w0], c1 = G.col[w1], c2 = G.col[w2], c3 = G.col[nbrs[3]];
                int bfs_st = G.next_stamp();
                G.stamp_arr[low_v] = G.stamp_arr[w0] = bfs_st;
                std::vector<int> cq = {w0}; bool hit_w2 = false;
                for (size_t qi = 0; qi < cq.size(); ++qi) {
                    int u = cq[qi]; st.ops_d_kempe++;
                    if (u == w2) { hit_w2 = true; break; }
                    for (int nb : G.rot[u]) {
                        st.ops_d_kempe++;
                        if (G.alive[nb] && G.stamp_arr[nb] != bfs_st && (G.col[nb] == c0 || G.col[nb] == c2)) {
                            G.stamp_arr[nb] = bfs_st; cq.push_back(nb);
                        }
                    }
                }
                if (!hit_w2) {
                    for (int u : cq) { G.col[u] = (G.col[u] == c0) ? c2 : c0; st.ops_d_kempe++; }
                    G.col[low_v] = c0;
                } else {
                    int bfs_st2 = G.next_stamp();
                    G.stamp_arr[low_v] = G.stamp_arr[w1] = bfs_st2;
                    std::vector<int> cq2 = {w1};
                    for (size_t qi = 0; qi < cq2.size(); ++qi) {
                        int u = cq2[qi]; st.ops_d_kempe++;
                        for (int nb : G.rot[u]) {
                            st.ops_d_kempe++;
                            if (G.alive[nb] && G.stamp_arr[nb] != bfs_st2 && (G.col[nb] == c1 || G.col[nb] == c3)) {
                                G.stamp_arr[nb] = bfs_st2; cq2.push_back(nb);
                            }
                        }
                    }
                    for (int u : cq2) { G.col[u] = (G.col[u] == c1) ? c3 : c1; st.ops_d_kempe++; }
                    G.col[low_v] = c1;
                }
            }
            return;
        }

        if (!is_inc) {
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            full_recompute_charges(G);
        }

        ReductionMatch M;
        auto search_around_pos = [&](int u) -> bool {
            if (try_match_at_vertex(G, ctrie, u, M)) return true;
            for (int nb : G.rot[u]) if (try_match_at_vertex(G, ctrie, nb, M)) return true;
            for (int nb : G.rot[u]) for (int nb2 : G.rot[nb]) if (try_match_at_vertex(G, ctrie, nb2, M)) return true;
            return false;
        };

        bool found = false;
        if (is_inc) {
            std::vector<int> still_pos;
            while (!pos_q.empty() && !found) {
                int u = pos_q.front(); pos_q.pop();
                if (!G.alive[u] || G.charge[u] <= 0) continue;
                int sb, sc;
                if (find_sep_tri_on_vertex(G, u, sb, sc)) {
                    pos_q.push(u);
                    for (int x : still_pos) pos_q.push(x);
                    split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                    return;
                }
                if (search_around_pos(u)) {
                    found = true;
                    if (G.charge[u] > 0) still_pos.push_back(u);
                    break;
                }
                still_pos.push_back(u);
            }
            for (int x : still_pos) pos_q.push(x);
        }

        if (!found) {
            for (int u = 0; u < G.N_cap; ++u) {
                if (G.alive[u] && (int)G.rot[u].size() <= 4) {
                    low_q.push(u); color_recursive(G, low_q, pos_q); return;
                }
            }
            int sa, sb, sc;
            if (find_any_sep_tri_global(G, sa, sb, sc)) {
                split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                return;
            }
            for (int u = 0; u < G.N_cap && !found; ++u) {
                if (G.alive[u] && G.charge[u] > 0 && search_around_pos(u)) found = true;
            }
        }
        assert(found && M.cfg != nullptr);

        const ConfigDef& cfg = *M.cfg;
        if (cfg.eqR.empty() && cfg.eqI.empty()) {
            st.reductions_D++;
            std::vector<int> seeds = M.phi;
            seeds.insert(seeds.end(), M.rho.begin(), M.rho.end());
            std::vector<int> b3_pre;
            if (is_inc) {
                b3_pre = collect_ball_k(G, seeds, 3);
                incremental_charge_apply(G, b3_pre, -1);
            }
            std::vector<std::pair<int, std::vector<int>>> saved;
            for (int v : M.phi) saved.push_back({v, G.rot[v]});
            for (int v : M.rho) saved.push_back({v, G.rot[v]});
            int phi_st = G.next_stamp();
            for (int v : M.phi) { G.stamp_arr[v] = phi_st; G.alive[v] = 0; G.charge[v] = 0; }
            G.alive_cnt -= cfg.m;

            for (int u : M.rho) {
                const auto& old_r = G.rot[u];
                std::vector<int> nr;
                bool prev_in = (G.stamp_arr[old_r.back()] == phi_st);
                for (int nb : old_r) {
                    bool in_p = (G.stamp_arr[nb] == phi_st);
                    if (!in_p) nr.push_back(nb);
                    else if (!prev_in) nr.push_back(-1);
                    prev_in = in_p; st.ops_c_reduce++;
                }
                G.rot[u].swap(nr);
            }
            std::vector<int> H = M.rho;
            {
                const auto& r0 = G.rot[H[0]];
                int pm1 = (int)(std::find(r0.begin(), r0.end(), -1) - r0.begin());
                if (r0[(pm1 + (int)r0.size() - 1) % r0.size()] != H[1]) std::reverse(H.begin() + 1, H.end());
            }
            while (H.size() > 3) {
                int kh = (int)H.size(), pick = -1;
                for (int idx = 0; idx < kh; ++idx) {
                    int hp = H[(idx + kh - 1) % kh], hn = H[(idx + 1) % kh];
                    bool adj = false;
                    for (int nb : G.rot[hp]) { st.ops_c_reduce++; if (nb == hn) { adj = true; break; } }
                    if (!adj) { pick = idx; break; }
                }
                assert(pick >= 0);
                int hp = H[(pick + kh - 1) % kh], hi = H[pick], hn = H[(pick + 1) % kh];
                auto& r_hi = G.rot[hi]; r_hi.erase(std::find(r_hi.begin(), r_hi.end(), -1));
                auto& r_hp = G.rot[hp]; r_hp.insert(std::find(r_hp.begin(), r_hp.end(), -1), hn);
                auto& r_hn = G.rot[hn]; r_hn.insert(std::find(r_hn.begin(), r_hn.end(), -1) + 1, hp);
                st.ops_c_reduce += 6;
                H.erase(H.begin() + pick);
            }
            for (int u : H) { auto& ru = G.rot[u]; ru.erase(std::find(ru.begin(), ru.end(), -1)); st.ops_c_reduce += 2; }

            if (is_inc) {
                std::vector<int> b3_post;
                for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                incremental_charge_apply(G, b3_post, +1);
                for (int u : b3_post) {
                    if ((int)G.rot[u].size() <= 4) low_q.push(u);
                    else if (G.charge[u] > 0) pos_q.push(u);
                }
                for (int u : M.rho) {
                    int sb, sc;
                    if (G.alive[u] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, u, sb, sc)) {
                        split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                        goto restore_pured;
                    }
                }
            }
            color_recursive(G, low_q, pos_q);
        restore_pured:
            for (int v : M.phi) G.alive[v] = 1;
            G.alive_cnt += cfg.m;
            for (size_t si = saved.size(); si-- > 0;) G.rot[saved[si].first] = std::move(saved[si].second);
            uncontract_and_kempe_color(G, M);
        } else {
            st.reductions_C++;
            std::vector<std::pair<int, int>> x_edges;
            for (auto [t, a] : cfg.eqR) x_edges.push_back({M.rho[t], M.phi[a]});
            for (auto [a, b] : cfg.eqI) x_edges.push_back({M.phi[a], M.phi[b]});

            int save_st = G.next_stamp();
            std::vector<std::pair<int, std::vector<int>>> saved;
            auto mark_save = [&](int u) {
                if (G.stamp_arr[u] != save_st) { G.stamp_arr[u] = save_st; saved.push_back({u, G.rot[u]}); }
            };
            for (int v : M.phi) { mark_save(v); for (int nb : G.rot[v]) mark_save(nb); }
            for (int v : M.rho) { mark_save(v); for (int nb : G.rot[v]) mark_save(nb); }

            std::vector<int> b3_pre;
            if (is_inc) {
                std::vector<int> seeds;
                for (auto& kv : saved) seeds.push_back(kv.first);
                b3_pre = collect_ball_k(G, seeds, 4);
                incremental_charge_apply(G, b3_pre, -1);
            }

            std::unordered_map<int, int> rep;
            auto get_rep = [&](int v) { while (rep.count(v)) v = rep[v]; return v; };
            std::vector<std::pair<int, int>> contracted_pairs;
            bool split_handled = false;

            for (size_t ei = 0; ei < x_edges.size(); ++ei) {
                int x = get_rep(x_edges[ei].first), y = get_rep(x_edges[ei].second);
                const auto& rx = G.rot[x];
                int dx = (int)rx.size(), ix = -1;
                for (int i = 0; i < dx; ++i) if (rx[i] == y) { ix = i; break; }
                assert(ix >= 0);
                int f1 = rx[(ix + 1) % dx], f2 = rx[(ix + dx - 1) % dx], sep_z = -1;
                int stx = G.next_stamp();
                for (int nb : rx) G.stamp_arr[nb] = stx;
                for (int nb : G.rot[y]) {
                    st.ops_c_reduce++;
                    if (G.stamp_arr[nb] == stx && nb != f1 && nb != f2) { sep_z = nb; break; }
                }
                if (sep_z >= 0) {
                    int iz = -1;
                    for (int i = 0; i < dx; ++i) if (rx[i] == sep_z) { iz = i; break; }
                    std::vector<int> seeds_in;
                    for (int i = (ix + 1) % dx; i != iz; i = (i + 1) % dx) seeds_in.push_back(rx[i]);
                    int s_bar = G.next_stamp();
                    G.stamp_arr[x] = G.stamp_arr[y] = G.stamp_arr[sep_z] = s_bar;
                    int s_in = G.next_stamp();
                    std::vector<int> vin;
                    for (int u0 : seeds_in) if (G.stamp_arr[u0] != s_bar && G.stamp_arr[u0] != s_in) {
                        G.stamp_arr[u0] = s_in; vin.push_back(u0);
                    }
                    for (size_t qi = 0; qi < vin.size(); ++qi) {
                        for (int nb : G.rot[vin[qi]]) if (G.alive[nb] && G.stamp_arr[nb] != s_bar && G.stamp_arr[nb] != s_in) {
                            G.stamp_arr[nb] = s_in; vin.push_back(nb);
                        }
                    }
                    std::vector<int> vout;
                    for (int u = 0; u < G.N_cap; ++u) if (G.alive[u] && u != x && u != y && u != sep_z && G.stamp_arr[u] != s_in) vout.push_back(u);

                    auto solve_side = [&](const std::vector<int>& vside, std::unordered_map<int, int>& mout) {
                        int n_sub = 3 + (int)vside.size();
                        SubGraph H;
                        H.N_cap = n_sub; H.alive_cnt = n_sub; H.alive.assign(n_sub, 1); H.rot.resize(n_sub);
                        H.charge.assign(n_sub, 0); H.col.assign(n_sub, -1); H.stamp_arr.assign(n_sub + 8, 0);
                        mout[x] = 0; mout[y] = 1; mout[sep_z] = 2;
                        int sm_s = G.next_stamp();
                        for (size_t i = 0; i < vside.size(); ++i) { mout[vside[i]] = 3 + (int)i; G.stamp_arr[vside[i]] = sm_s; }
                        int b3[3] = {x, y, sep_z};
                        for (int bi = 0; bi < 3; ++bi) for (int nb : G.rot[b3[bi]])
                            if (nb == x || nb == y || nb == sep_z || G.stamp_arr[nb] == sm_s) H.rot[bi].push_back(mout[nb]);
                        for (size_t i = 0; i < vside.size(); ++i) for (int nb : G.rot[vside[i]]) H.rot[3 + i].push_back(mout[nb]);
                        std::unordered_map<int, int> h_rep;
                        auto get_hr = [&](int v) { while (h_rep.count(v)) v = h_rep[v]; return v; };
                        std::vector<std::pair<int, int>> h_pairs;
                        for (size_t ej = ei; ej < x_edges.size(); ++ej) {
                            int ux = get_rep(x_edges[ej].first), uy = get_rep(x_edges[ej].second);
                            if (!mout.count(ux) || !mout.count(uy)) continue;
                            int hx = get_hr(mout[ux]), hy = get_hr(mout[uy]);
                            if (hx == hy) continue;
                            contract_simple_edge_no_sep(H, hx, hy);
                            h_rep[hy] = hx; h_pairs.push_back({hx, hy});
                        }
                        full_recompute_charges(H);
                        std::queue<int> lq_h, pq_h;
                        for (int u = 0; u < H.N_cap; ++u) if (H.alive[u]) {
                            if ((int)H.rot[u].size() <= 4) lq_h.push(u);
                            else if (H.charge[u] > 0) pq_h.push(u);
                        }
                        color_recursive(H, lq_h, pq_h);
                        for (int pi = (int)h_pairs.size() - 1; pi >= 0; --pi) H.col[h_pairs[pi].second] = H.col[h_pairs[pi].first];
                        return H;
                    };
                    std::unordered_map<int, int> m_in, m_out;
                    SubGraph H_in = solve_side(vin, m_in), H_out = solve_side(vout, m_out);
                    int perm[4] = {-1, -1, -1, -1}; bool used_t[4] = {false, false, false, false};
                    perm[H_in.col[0]] = H_out.col[0]; used_t[H_out.col[0]] = true;
                    perm[H_in.col[2]] = H_out.col[2]; used_t[H_out.col[2]] = true;
                    for (int ci = 0; ci < 4; ++ci) if (perm[ci] < 0) for (int co = 0; co < 4; ++co) if (!used_t[co]) { perm[ci] = co; used_t[co] = true; break; }
                    G.col[x] = G.col[y] = H_out.col[0]; G.col[sep_z] = H_out.col[2];
                    for (int u : vin) G.col[u] = perm[H_in.col[m_in[u]]];
                    for (int u : vout) G.col[u] = H_out.col[m_out[u]];
                    split_handled = true;
                    break;
                }
                mark_save(x); mark_save(y); mark_save(f1); mark_save(f2);
                for (int nb : G.rot[y]) mark_save(nb);
                contract_simple_edge_no_sep(G, x, y);
                rep[y] = x; contracted_pairs.push_back({x, y});
            }

            if (!split_handled) {
                if (cfg.ring_merges > 0) {
                    int sa, sb, sc;
                    if (find_any_sep_tri_global(G, sa, sb, sc)) {
                        if (is_inc) {
                            std::vector<int> b3_post;
                            for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                            incremental_charge_apply(G, b3_post, +1);
                        }
                        split_and_color_sep_tri(G, sa, sb, sc, low_q, pos_q);
                        goto restore_c;
                    }
                }
                if (is_inc) {
                    std::vector<int> b3_post;
                    for (int u : b3_pre) if (G.alive[u]) b3_post.push_back(u);
                    incremental_charge_apply(G, b3_post, +1);
                    for (int u : b3_post) {
                        if ((int)G.rot[u].size() <= 4) low_q.push(u);
                        else if (G.charge[u] > 0) pos_q.push(u);
                    }
                    for (auto& [u, _] : saved) {
                        int sb, sc;
                        if (G.alive[u] && G.alive_cnt > 4 && find_sep_tri_on_vertex(G, u, sb, sc)) {
                            split_and_color_sep_tri(G, u, sb, sc, low_q, pos_q);
                            goto restore_c;
                        }
                    }
                }
                color_recursive(G, low_q, pos_q);
            }
        restore_c:
            for (int pi = (int)contracted_pairs.size() - 1; pi >= 0; --pi) {
                auto [kx, dy] = contracted_pairs[pi];
                G.col[dy] = G.col[kx]; G.alive[dy] = 1; G.alive_cnt++; st.ops_d_kempe++;
            }
            for (size_t si = saved.size(); si-- > 0;) G.rot[saved[si].first] = std::move(saved[si].second);
            uncontract_and_kempe_color(G, M);
        }
    }

    ColorStats solve(const PlanarTri& T0) {
        auto t0 = std::chrono::steady_clock::now();
        st = ColorStats{};
        SubGraph G;
        G.N_cap = T0.V; G.alive_cnt = T0.V; G.alive.assign(T0.V, 1);
        G.rot = T0.rot; G.charge.assign(T0.V, 0); G.col.assign(T0.V, -1); G.stamp_arr.assign(T0.V + 16, 0);

        std::queue<int> low_q, pos_q;
        if (mode == ColorMode::INC_BIMODULE_MPS) {
            full_recompute_charges(G);
            for (int u = 0; u < G.N_cap; ++u) {
                if ((int)G.rot[u].size() <= 4) low_q.push(u);
                else if (G.charge[u] > 0) pos_q.push(u);
            }
        }
        color_recursive(G, low_q, pos_q);
        double tot_ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        st.color_wall_ms = std::max(0.0, tot_ms - st.kempe_precomp_ms);

        bool ok = true;
        for (int u = 0; u < T0.V; ++u) {
            if (G.col[u] < 0 || G.col[u] > 3) { ok = false; break; }
            for (int v : T0.rot[u]) if (G.col[u] == G.col[v]) { ok = false; break; }
        }
        st.valid_4coloring = ok;
        assert(ok);
        return st;
    }
};

// ============================================================================
// 6. CLI Entrypoints (`discharge-bench` & `color-bench`)
// ============================================================================

static std::vector<int> load_active_ids(const std::string& path, const std::vector<ConfigDef>& pool) {
    std::unordered_map<std::string, int> name_to_id;
    for (const auto& c : pool) name_to_id[c.name] = c.id;
    std::ifstream in(path);
    if (!in) { std::cerr << "Failed to open active file: " << path << "\n"; std::exit(2); }
    std::vector<int> ids;
    std::string tok;
    while (in >> tok) {
        if (tok[0] == '#') { std::string rest; std::getline(in, rest); continue; }
        if (name_to_id.count(tok)) ids.push_back(name_to_id[tok]);
        else ids.push_back(std::stoi(tok));
    }
    return ids;
}

#include <pthread.h>

static int real_main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage:\n"
                  << "  " << argv[0] << " discharge-bench <flat.txt> <schema.json>\n"
                  << "  " << argv[0] << " color-bench <flat.txt> <schema.json> <compiled_pool.txt> <active.txt>\n";
        return 2;
    }
    std::string cmd = argv[1];

    if (cmd == "discharge-bench") {
        assert(argc >= 4);
        RuleSetFile rf = load_flat_rules(argv[2]);
        FlatAndTrieDischarger flat_dis;
        flat_dis.compile(rf);
        BimoduleMPSEngine mps_dis;
        mps_dis.load_schema_json(argv[3]);

        struct SphereSpec { std::string name; PlanarTri T; };
        std::vector<SphereSpec> spheres;
        spheres.push_back({"Icosa12", make_icosahedron()});
        spheres.push_back({"Mixed48", make_mixed_sphere()});
        spheres.push_back({"Deg9Sphere66", make_deg9_sphere()});
        spheres.push_back({"Heavy78_500", generate_triangulation("Heavy78", 500, 101)});
        spheres.push_back({"Heavy78_5k", generate_triangulation("Heavy78", 5000, 102)});
        spheres.push_back({"Heavy78_50k", generate_triangulation("Heavy78", 50000, 103)});
        spheres.push_back({"Heavy78_100k", generate_triangulation("Heavy78", 100000, 104)});
        spheres.push_back({"Adv5_10_500", generate_triangulation("Adv5_10", 500, 201)});
        spheres.push_back({"Adv5_10_5k", generate_triangulation("Adv5_10", 5000, 202)});
        spheres.push_back({"Adv5_10_50k", generate_triangulation("Adv5_10", 50000, 203)});
        spheres.push_back({"Adv5_10_100k", generate_triangulation("Adv5_10", 100000, 204)});
        PlanarTri gc2k = generate_triangulation("GoldbergChiral", 2000, 301);
        spheres.push_back({"GoldbergChiral_2k", gc2k});
        spheres.push_back({"GoldbergChiral_2k_Mirrored", gc2k.mirrored()});
        PlanarTri gc20k = generate_triangulation("GoldbergChiral", 20000, 302);
        spheres.push_back({"GoldbergChiral_20k", gc20k});
        spheres.push_back({"GoldbergChiral_20k_Mirrored", gc20k.mirrored()});
        spheres.push_back({"ConcentratedHub_50k", generate_triangulation("ConcentratedHub", 50000, 401)});

        i64 total_verts = 0, total_darts = 0;
        i64 sum_ops_flat = 0, sum_ops_mps = 0, sum_ops_trie = 0;
        double sum_ns_flat = 0.0, sum_ns_mps = 0.0, sum_ns_trie = 0.0;
        i64 nc3_bool_mismatch_spheres = 0, nc3_bool_mismatch_verts = 0;

        std::cout << "{\n  \"r_flat\": " << rf.parts.size()
                  << ",\n  \"r_schema\": " << mps_dis.r_schema
                  << ",\n  \"dag_nodes\": " << flat_dis.dag.size()
                  << ",\n  \"spheres\": [\n";

        for (size_t si = 0; si < spheres.size(); ++si) {
            const auto& sp = spheres[si];
            assert(sp.T.verify_sphere());
            CSRMesh M;
            M.build(sp.T);
            int reps = (M.V <= 5000) ? 15 : 3;

            std::vector<i64> ch_flat, ch_mps, ch_trie, ch_bool;
            i64 ops_flat = 0, ops_mps = 0, ops_trie = 0, ops_bool = 0;

            auto t0 = std::chrono::steady_clock::now();
            for (int r = 0; r < reps; ++r) flat_dis.discharge_flat_csr(M, ch_flat, ops_flat);
            double ns_flat = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count() / reps;

            auto t1 = std::chrono::steady_clock::now();
            for (int r = 0; r < reps; ++r) mps_dis.discharge_mps_csr(M, ch_mps, ops_mps, false);
            double ns_mps = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t1).count() / reps;

            auto t2 = std::chrono::steady_clock::now();
            for (int r = 0; r < reps; ++r) flat_dis.discharge_trie_csr(M, ch_trie, ops_trie);
            double ns_trie = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t2).count() / reps;

            mps_dis.discharge_mps_csr(M, ch_bool, ops_bool, true);

            i64 euler_sum = 0;
            i64 mps_mismatch = 0, trie_mismatch = 0, bool_mismatch = 0;
            for (int u = 0; u < M.V; ++u) {
                euler_sum += ch_mps[u];
                if (ch_mps[u] != ch_flat[u]) ++mps_mismatch;
                if (ch_trie[u] != ch_flat[u]) ++trie_mismatch;
                if (ch_bool[u] != ch_flat[u]) ++bool_mismatch;
            }
            assert(euler_sum == 12LL * mps_dis.scale_M);
            assert(mps_mismatch == 0);
            assert(trie_mismatch == 0);

            if (bool_mismatch > 0) {
                nc3_bool_mismatch_spheres++;
                nc3_bool_mismatch_verts += bool_mismatch;
            }

            total_verts += M.V;
            total_darts += M.D;
            sum_ops_flat += ops_flat;
            sum_ops_mps += ops_mps;
            sum_ops_trie += ops_trie;
            sum_ns_flat += ns_flat;
            sum_ns_mps += ns_mps;
            sum_ns_trie += ns_trie;

            std::cout << "    {\"name\": \"" << sp.name << "\", \"V\": " << M.V << ", \"darts\": " << M.D
                      << ", \"ops_flat\": " << ops_flat << ", \"ops_mps\": " << ops_mps << ", \"ops_trie\": " << ops_trie
                      << ", \"ns_flat\": " << std::fixed << std::setprecision(1) << ns_flat
                      << ", \"ns_mps\": " << ns_mps << ", \"ns_trie\": " << ns_trie
                      << ", \"mps_mismatch\": " << mps_mismatch
                      << ", \"nc3_bool_mismatch_verts\": " << bool_mismatch << "}"
                      << (si + 1 < spheres.size() ? "," : "") << "\n";
        }

        std::cout << "  ],\n"
                  << "  \"aggregate\": {\n"
                  << "    \"total_verts\": " << total_verts << ",\n"
                  << "    \"total_darts\": " << total_darts << ",\n"
                  << "    \"ops_per_dart_flat\": " << std::setprecision(4) << (double)sum_ops_flat / total_darts << ",\n"
                  << "    \"ops_per_dart_mps\": " << (double)sum_ops_mps / total_darts << ",\n"
                  << "    \"ops_per_dart_trie\": " << (double)sum_ops_trie / total_darts << ",\n"
                  << "    \"mps_speedup_ops_vs_flat\": " << (double)sum_ops_flat / std::max<i64>(1, sum_ops_mps) << ",\n"
                  << "    \"mps_speedup_wall_vs_flat\": " << sum_ns_flat / std::max(1.0, sum_ns_mps) << ",\n"
                  << "    \"ns_per_vert_flat\": " << sum_ns_flat / total_verts << ",\n"
                  << "    \"ns_per_vert_mps\": " << sum_ns_mps / total_verts << ",\n"
                  << "    \"ns_per_vert_trie\": " << sum_ns_trie / total_verts << ",\n"
                  << "    \"nc3_bool_mismatch_spheres\": " << nc3_bool_mismatch_spheres << ",\n"
                  << "    \"nc3_bool_mismatch_verts\": " << nc3_bool_mismatch_verts << "\n"
                  << "  }\n}\n";
        return 0;
    }

    if (cmd == "color-bench") {
        assert(argc >= 6);
        RuleSetFile rf = load_flat_rules(argv[2]);
        FlatAndTrieDischarger flat_dis;
        flat_dis.compile(rf);
        BimoduleMPSEngine mps_dis;
        mps_dis.load_schema_json(argv[3]);
        std::vector<ConfigDef> pool = load_compiled_pool(argv[4]);
        std::vector<int> act_ids = load_active_ids(argv[5], pool);

        std::unordered_map<int, const ConfigDef*> id_map;
        for (const auto& c : pool) id_map[c.id] = &c;
        std::vector<const ConfigDef*> act_cfgs;
        for (int id : act_ids) {
            assert(id_map.count(id));
            act_cfgs.push_back(id_map[id]);
        }
        RotOccTrie ctrie;
        ctrie.build(act_cfgs);
        KempeCache kcache;

        std::vector<int> ns = {500, 1000, 1500, 2500, 5000, 10000};
        std::vector<std::pair<std::string, ColorMode>> modes = {
            {"TEXTBOOK_FLAT_LINEAR", ColorMode::TEXTBOOK_FLAT_LINEAR},
            {"TEXTBOOK_BIMODULE_MPS", ColorMode::TEXTBOOK_BIMODULE_MPS},
            {"TEXTBOOK_TRIE_DAG", ColorMode::TEXTBOOK_TRIE_DAG},
            {"INC_BIMODULE_MPS", ColorMode::INC_BIMODULE_MPS},
        };

        std::cout << "{\n  \"active_cfgs\": " << act_cfgs.size()
                  << ",\n  \"r_flat\": " << rf.parts.size()
                  << ",\n  \"r_schema\": " << mps_dis.r_schema
                  << ",\n  \"runs\": [\n" << std::flush;
        bool first = true;
        for (int n : ns) {
            std::vector<std::pair<std::string, PlanarTri>> batch = {
                {"Heavy78_s1", generate_triangulation("Heavy78", n, 5000 + n)},
                {"Adv5_10_s1", generate_triangulation("Adv5_10", n, 7000 + n)},
                {"GoldbergChiral_s1", generate_triangulation("GoldbergChiral", n, 9000 + n)},
            };
            for (const auto& [fam, T] : batch) {
                for (const auto& [mname, mcode] : modes) {
                    if (n > 2500 && mcode != ColorMode::INC_BIMODULE_MPS) continue;
                    BimoduleColorRunner runner(flat_dis, mps_dis, ctrie, kcache, mcode);
                    ColorStats st = runner.solve(T);
                    i64 ops_tot = st.ops_a_discharge + st.ops_b_rotocc + st.ops_c_reduce + st.ops_d_kempe;
                    if (!first) std::cout << ",\n";
                    first = false;
                    std::cout << "    {\"n\": " << n << ", \"family\": \"" << fam << "\", \"mode\": \"" << mname << "\""
                              << ", \"ops_total\": " << ops_tot
                              << ", \"ops_a_discharge\": " << st.ops_a_discharge
                              << ", \"ops_b_rotocc\": " << st.ops_b_rotocc
                              << ", \"ops_c_reduce\": " << st.ops_c_reduce
                              << ", \"ops_d_kempe\": " << st.ops_d_kempe
                              << ", \"reductions_D\": " << st.reductions_D
                              << ", \"reductions_C\": " << st.reductions_C
                              << ", \"wall_ms\": " << std::fixed << std::setprecision(3) << st.color_wall_ms
                              << ", \"valid\": " << (st.valid_4coloring ? "true" : "false") << "}" << std::flush;
                }
            }
        }
        std::cout << "\n  ]\n}\n";
        return 0;
    }

    if (cmd == "color-bench-batch") {
        // Usage: color-bench-batch <compiled_pool.txt> <manifest.txt> <out.json>
        // Each manifest line: <key> <flat.txt> <schema.json> <active.txt>
        assert(argc >= 5);
        std::vector<ConfigDef> pool = load_compiled_pool(argv[2]);
        std::unordered_map<int, const ConfigDef*> id_map;
        for (const auto& c : pool) id_map[c.id] = &c;
        KempeCache kcache;

        std::vector<int> ns = {500, 1000, 1500, 2500, 5000, 10000};
        struct SphereBatchItem { int n; std::string fam; PlanarTri T; };
        std::vector<SphereBatchItem> all_spheres;
        for (int n : ns) {
            all_spheres.push_back({n, "Heavy78_s1", generate_triangulation("Heavy78", n, 5000 + n)});
            all_spheres.push_back({n, "Adv5_10_s1", generate_triangulation("Adv5_10", n, 7000 + n)});
            all_spheres.push_back({n, "GoldbergChiral_s1", generate_triangulation("GoldbergChiral", n, 9000 + n)});
        }
        std::vector<std::pair<std::string, ColorMode>> modes = {
            {"TEXTBOOK_FLAT_LINEAR", ColorMode::TEXTBOOK_FLAT_LINEAR},
            {"TEXTBOOK_BIMODULE_MPS", ColorMode::TEXTBOOK_BIMODULE_MPS},
            {"TEXTBOOK_TRIE_DAG", ColorMode::TEXTBOOK_TRIE_DAG},
            {"INC_BIMODULE_MPS", ColorMode::INC_BIMODULE_MPS},
        };

        std::ifstream mf(argv[3]);
        assert(mf.good());
        std::ofstream out(argv[4]);
        out << "{\n  \"jobs\": {\n";
        std::string line;
        bool first_job = true;
        while (std::getline(mf, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::istringstream iss(line);
            std::string key, flat_p, schema_p, active_p;
            iss >> key >> flat_p >> schema_p >> active_p;
            if (key.empty()) continue;

            RuleSetFile rf = load_flat_rules(flat_p);
            FlatAndTrieDischarger flat_dis;
            flat_dis.compile(rf);
            BimoduleMPSEngine mps_dis;
            mps_dis.load_schema_json(schema_p);
            std::vector<int> act_ids = load_active_ids(active_p, pool);
            std::vector<const ConfigDef*> act_cfgs;
            for (int id : act_ids) { assert(id_map.count(id)); act_cfgs.push_back(id_map[id]); }
            RotOccTrie ctrie;
            ctrie.build(act_cfgs);

            if (!first_job) out << ",\n";
            first_job = false;
            out << "    \"" << key << "\": {\n"
                << "      \"active_cfgs\": " << act_cfgs.size() << ",\n"
                << "      \"r_flat\": " << rf.parts.size() << ",\n"
                << "      \"r_schema\": " << mps_dis.r_schema << ",\n"
                << "      \"runs\": [\n";
            bool first_run = true;
            for (const auto& sb : all_spheres) {
                for (const auto& [mname, mcode] : modes) {
                    if (sb.n > 2500 && mcode != ColorMode::INC_BIMODULE_MPS) continue;
                    BimoduleColorRunner runner(flat_dis, mps_dis, ctrie, kcache, mcode);
                    ColorStats st = runner.solve(sb.T);
                    i64 ops_tot = st.ops_a_discharge + st.ops_b_rotocc + st.ops_c_reduce + st.ops_d_kempe;
                    if (!first_run) out << ",\n";
                    first_run = false;
                    out << "        {\"n\": " << sb.n << ", \"family\": \"" << sb.fam << "\", \"mode\": \"" << mname << "\""
                        << ", \"ops_total\": " << ops_tot
                        << ", \"ops_a_discharge\": " << st.ops_a_discharge
                        << ", \"ops_b_rotocc\": " << st.ops_b_rotocc
                        << ", \"ops_c_reduce\": " << st.ops_c_reduce
                        << ", \"ops_d_kempe\": " << st.ops_d_kempe
                        << ", \"reductions_D\": " << st.reductions_D
                        << ", \"reductions_C\": " << st.reductions_C
                        << ", \"wall_ms\": " << std::fixed << std::setprecision(3) << st.color_wall_ms
                        << ", \"valid\": " << (st.valid_4coloring ? "true" : "false") << "}";
                }
            }
            out << "\n      ]\n    }";
            out.flush();
            std::cerr << "[color-bench-batch] Completed " << key << " (C=" << act_cfgs.size()
                      << ", R_schema=" << mps_dis.r_schema << ", R_flat=" << rf.parts.size()
                      << ", cached_kempe_tables=" << kcache.tables.size() << ")\n";
        }
        out << "\n  }\n}\n";
        return 0;
    }

    std::cerr << "Unknown command: " << cmd << "\n";
    return 2;
}

struct MainArgs { int argc; char** argv; int rc; };
static void* main_thread_fn(void* p) {
    MainArgs* a = (MainArgs*)p;
    a->rc = real_main(a->argc, a->argv);
    return nullptr;
}
int main(int argc, char** argv) {
    MainArgs a{argc, argv, 0};
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, (size_t)512 << 20);
    pthread_t th;
    if (pthread_create(&th, &attr, main_thread_fn, &a) != 0) {
        return real_main(argc, argv);
    }
    pthread_join(th, nullptr);
    return a.rc;
}
