// stream_c_obs.cpp
// Fast exact streaming analyzer for fast_compress --mode profile JSONL files.
// Extracts:
//   1. Exact leaf counts across Strata I (r<=13 D), II (r=14 D), III (r in {15,16} D), IV (no D<=16)
//   2. Exact breakdown by degree d and {5,6,7}-only vs {5,6,7,8}-only vs deg>=9 link
//   3. Exact deduplicated hitting-set hypergraph (unique sorted kU sets + exact multiplicity + witness leaf)
//   4. Concrete witness leaves for Stratum III (r_min^D in {15,16}) and Stratum IV (r_min^D = inf)

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

struct CfgMeta {
    int id = 0;
    std::string kind; // "D", "C", "C_merge"
    int ring = 0;
    std::string name;
};

struct VecHash {
    size_t operator()(const std::vector<int>& v) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (int x : v) {
            h ^= static_cast<uint64_t>(x) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct SigEntry {
    uint64_t count = 0;
    uint64_t count_567 = 0;
    uint64_t count_5678 = 0;
    int min_d = 99;
    std::string sample_line;
    std::string sample_567_line;
};

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " <pool_meta.tsv> <leaves.jsonl> <out_summary.json>\n";
        return 1;
    }
    std::vector<CfgMeta> meta;
    {
        std::ifstream fm(argv[1]);
        if (!fm) {
            std::cerr << "Cannot open " << argv[1] << "\n";
            return 1;
        }
        int id, ring;
        std::string kind, name;
        while (fm >> id >> kind >> ring >> name) {
            if (id >= (int)meta.size()) meta.resize(id + 1);
            meta[id] = {id, kind, ring, name};
        }
    }

    FILE* fp = std::fopen(argv[2], "rb");
    if (!fp) {
        std::cerr << "Cannot open " << argv[2] << "\n";
        return 1;
    }

    std::unordered_map<std::vector<int>, SigEntry, VecHash> sigs;
    sigs.reserve(65536);

    uint64_t total_leaves = 0;
    uint64_t stratum_counts[5] = {0, 0, 0, 0, 0}; // 1: <=13, 2: ==14, 3: 15, 4: 16, 0: inf
    uint64_t stratum_567[5] = {0, 0, 0, 0, 0};
    uint64_t stratum_5678[5] = {0, 0, 0, 0, 0};
    std::map<int, uint64_t> deg_counts;
    std::map<std::string, uint64_t> link_stratum3_counts;
    std::map<std::string, uint64_t> link_stratum4_counts;
    std::vector<std::string> witness_r15_567, witness_r15_other;
    std::vector<std::string> witness_r16_567, witness_r16_other;
    std::vector<std::string> witness_inf_567, witness_inf_other;

    // Per RSST C-config (id < 633, kind != D): worst stratum when it's in kU
    std::vector<int> rsst_sole_worst_r(633, 0);
    std::vector<uint64_t> rsst_sole_leaves(633, 0);
    std::vector<uint64_t> rsst_any_leaves(633, 0);

    static char buf[1 << 20];
    std::vector<int> kU;
    kU.reserve(256);

    while (std::fgets(buf, sizeof(buf), fp)) {
        size_t len = std::strlen(buf);
        while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
        if (len == 0) continue;
        total_leaves++;

        // Parse "d":<int>
        int d = 0;
        const char* pd = std::strstr(buf, "\"d\":");
        if (pd) d = std::atoi(pd + 4);
        deg_counts[d]++;

        // Parse "link":"..."
        std::string link;
        const char* pl = std::strstr(buf, "\"link\":\"");
        if (pl) {
            pl += 8;
            const char* ple = std::strchr(pl, '"');
            if (ple) link.assign(pl, ple - pl);
        }
        bool is_567 = (d <= 7);
        bool is_5678 = (d <= 8);
        for (char ch : link) {
            if (ch != '5' && ch != '6' && ch != '7') is_567 = false;
            if (ch != '5' && ch != '6' && ch != '7' && ch != '8') is_5678 = false;
        }
        // Also check vars if singletons force >=8 for 567? Link + center degree <=7 is link-level {5,6,7}.

        // Parse "kU":[...]
        kU.clear();
        const char* pk = std::strstr(buf, "\"kU\":[");
        if (pk) {
            pk += 6;
            while (*pk && *pk != ']') {
                while (*pk == ',' || *pk == ' ') pk++;
                if (*pk == ']' || !*pk) break;
                char* endp = nullptr;
                long v = std::strtol(pk, &endp, 10);
                if (endp == pk) break;
                kU.push_back((int)v);
                pk = endp;
            }
        }
        std::sort(kU.begin(), kU.end());
        kU.erase(std::unique(kU.begin(), kU.end()), kU.end());

        int min_d_ring = 999;
        std::vector<int> rsst_c_in_leaf;
        for (int cid : kU) {
            if (cid >= 0 && cid < (int)meta.size()) {
                if (meta[cid].kind == "D") {
                    if (meta[cid].ring < min_d_ring) min_d_ring = meta[cid].ring;
                } else if (cid < 633) {
                    rsst_c_in_leaf.push_back(cid);
                    rsst_any_leaves[cid]++;
                }
            }
        }

        int s_bucket = 0; // 0 = inf, 1 = <=13, 2 = 14, 3 = 15, 4 = 16
        if (min_d_ring <= 13) s_bucket = 1;
        else if (min_d_ring == 14) s_bucket = 2;
        else if (min_d_ring == 15) s_bucket = 3;
        else if (min_d_ring == 16) s_bucket = 4;
        else s_bucket = 0;

        stratum_counts[s_bucket]++;
        if (is_567) stratum_567[s_bucket]++;
        if (is_5678) stratum_5678[s_bucket]++;

        if (rsst_c_in_leaf.size() == 1) {
            int only_c = rsst_c_in_leaf[0];
            rsst_sole_leaves[only_c]++;
            if (min_d_ring > rsst_sole_worst_r[only_c]) {
                rsst_sole_worst_r[only_c] = min_d_ring;
            }
        }

        if (s_bucket == 3 || s_bucket == 4) {
            link_stratum3_counts[link]++;
            if (s_bucket == 3) {
                if (is_567 && witness_r15_567.size() < 40) witness_r15_567.emplace_back(buf);
                else if (!is_567 && witness_r15_other.size() < 40) witness_r15_other.emplace_back(buf);
            } else {
                if (is_567 && witness_r16_567.size() < 40) witness_r16_567.emplace_back(buf);
                else if (!is_567 && witness_r16_other.size() < 40) witness_r16_other.emplace_back(buf);
            }
        } else if (s_bucket == 0) {
            link_stratum4_counts[link]++;
            if (is_567 && witness_inf_567.size() < 40) witness_inf_567.emplace_back(buf);
            else if (!is_567 && witness_inf_other.size() < 40) witness_inf_other.emplace_back(buf);
        }

        auto& se = sigs[kU];
        if (se.count == 0) {
            se.sample_line.assign(buf);
            se.min_d = d;
        } else if (d < se.min_d) {
            se.min_d = d;
            se.sample_line.assign(buf);
        }
        se.count++;
        if (is_567) {
            se.count_567++;
            if (se.sample_567_line.empty()) se.sample_567_line.assign(buf);
        }
        if (is_5678) se.count_5678++;
    }
    std::fclose(fp);

    std::ofstream out(argv[3]);
    out << "{\n";
    out << "  \"total_leaves\": " << total_leaves << ",\n";
    out << "  \"unique_kU_signatures\": " << sigs.size() << ",\n";
    out << "  \"strata_all\": {\n";
    out << "    \"r_le_13\": " << stratum_counts[1] << ",\n";
    out << "    \"r_eq_14\": " << stratum_counts[2] << ",\n";
    out << "    \"r_eq_15\": " << stratum_counts[3] << ",\n";
    out << "    \"r_eq_16\": " << stratum_counts[4] << ",\n";
    out << "    \"no_D_le_16\": " << stratum_counts[0] << "\n";
    out << "  },\n";
    out << "  \"strata_link_567\": {\n";
    out << "    \"r_le_13\": " << stratum_567[1] << ",\n";
    out << "    \"r_eq_14\": " << stratum_567[2] << ",\n";
    out << "    \"r_eq_15\": " << stratum_567[3] << ",\n";
    out << "    \"r_eq_16\": " << stratum_567[4] << ",\n";
    out << "    \"no_D_le_16\": " << stratum_567[0] << "\n";
    out << "  },\n";
    out << "  \"strata_link_5678\": {\n";
    out << "    \"r_le_13\": " << stratum_5678[1] << ",\n";
    out << "    \"r_eq_14\": " << stratum_5678[2] << ",\n";
    out << "    \"r_eq_15\": " << stratum_5678[3] << ",\n";
    out << "    \"r_eq_16\": " << stratum_5678[4] << ",\n";
    out << "    \"no_D_le_16\": " << stratum_5678[0] << "\n";
    out << "  },\n";

    out << "  \"deg_counts\": {";
    bool first = true;
    for (auto& kv : deg_counts) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << kv.first << "\": " << kv.second;
    }
    out << "},\n";

    out << "  \"stratum3_links\": {";
    first = true;
    for (auto& kv : link_stratum3_counts) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << kv.first << "\": " << kv.second;
    }
    out << "},\n";

    out << "  \"stratum4_links\": {";
    first = true;
    for (auto& kv : link_stratum4_counts) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << kv.first << "\": " << kv.second;
    }
    out << "},\n";

    auto dump_vec = [&](const char* key, const std::vector<std::string>& v) {
        out << "  \"" << key << "\": [\n";
        for (size_t i = 0; i < v.size(); ++i) {
            out << "    " << v[i] << (i + 1 < v.size() ? "," : "") << "\n";
        }
        out << "  ],\n";
    };
    dump_vec("witness_r15_567", witness_r15_567);
    dump_vec("witness_r15_other", witness_r15_other);
    dump_vec("witness_r16_567", witness_r16_567);
    dump_vec("witness_r16_other", witness_r16_other);
    dump_vec("witness_inf_567", witness_inf_567);
    dump_vec("witness_inf_other", witness_inf_other);

    out << "  \"rsst_c_sole_stats\": [\n";
    first = true;
    for (int cid = 0; cid < 633; ++cid) {
        if (cid < (int)meta.size() && meta[cid].kind != "D") {
            if (!first) out << ",\n";
            first = false;
            out << "    {\"id\": " << cid << ", \"name\": \"" << meta[cid].name
                << "\", \"kind\": \"" << meta[cid].kind << "\", \"ring\": " << meta[cid].ring
                << ", \"any_leaves\": " << rsst_any_leaves[cid]
                << ", \"sole_leaves\": " << rsst_sole_leaves[cid]
                << ", \"sole_worst_d_ring\": " << rsst_sole_worst_r[cid] << "}";
        }
    }
    out << "\n  ],\n";

    // Compute exact lossless antichain of kU hyperedges (if A subset B over full pool, AcapX subset BcapX for ALL X!)
    struct Item {
        std::vector<int> kU;
        SigEntry se;
    };
    std::vector<Item> all_items;
    all_items.reserve(sigs.size());
    std::vector<uint64_t> elem_freq(meta.size() + 1, 0);
    for (auto& kv : sigs) {
        for (int x : kv.first) if (x >= 0 && x < (int)elem_freq.size()) elem_freq[x]++;
        all_items.push_back({kv.first, std::move(kv.second)});
    }
    sigs.clear();
    std::sort(all_items.begin(), all_items.end(), [](const Item& a, const Item& b) {
        if (a.kU.size() != b.kU.size()) return a.kU.size() < b.kU.size();
        return a.kU < b.kU;
    });

    std::vector<int> kept_indices;
    std::vector<std::vector<int>> inv_by_rarest(meta.size() + 1);
    auto is_subset = [](const std::vector<int>& A, const std::vector<int>& B) -> bool {
        if (A.size() > B.size()) return false;
        size_t i = 0, j = 0;
        while (i < A.size() && j < B.size()) {
            if (A[i] == B[j]) { ++i; ++j; }
            else if (A[i] > B[j]) { ++j; }
            else return false;
        }
        return i == A.size();
    };

    for (size_t idx = 0; idx < all_items.size(); ++idx) {
        const auto& B = all_items[idx].kU;
        bool dominated = false;
        if (!B.empty()) {
            for (int x : B) {
                if (x < 0 || x >= (int)inv_by_rarest.size()) continue;
                for (int ki : inv_by_rarest[x]) {
                    if (is_subset(all_items[ki].kU, B)) {
                        dominated = true;
                        break;
                    }
                }
                if (dominated) break;
            }
        }
        if (!dominated) {
            kept_indices.push_back((int)idx);
            if (!B.empty()) {
                int rarest = B[0];
                for (int x : B) {
                    if (elem_freq[x] < elem_freq[rarest]) rarest = x;
                }
                inv_by_rarest[rarest].push_back((int)idx);
            }
        }
    }

    out << "  \"antichain_hyperedges\": " << kept_indices.size() << ",\n";
    out << "  \"signatures\": [\n";
    first = true;
    for (int ki : kept_indices) {
        const auto& it = all_items[ki];
        if (!first) out << ",\n";
        first = false;
        out << "    {\"count\": " << it.se.count
            << ", \"count_567\": " << it.se.count_567
            << ", \"count_5678\": " << it.se.count_5678
            << ", \"kU\": [";
        for (size_t i = 0; i < it.kU.size(); ++i) {
            if (i) out << ",";
            out << it.kU[i];
        }
        out << "], \"sample\": " << it.se.sample_line << "}";
    }
    out << "\n  ]\n}\n";
    out.close();
    std::cout << "[DONE] Streamed " << total_leaves << " leaves -> " << all_items.size()
              << " unique kU -> " << kept_indices.size() << " minimal antichain hyperedges.\n";
    return 0;
}
