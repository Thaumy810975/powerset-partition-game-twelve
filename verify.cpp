#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
constexpr int n = 12;
constexpr int subset_count = 1 << n;
constexpr int ground = subset_count - 1;
constexpr int first_m = 25;
constexpr int last_m = 125;
constexpr int max_label = 64;
constexpr int max_cap = (last_m - 1) / 2 - 4;
using Counts = std::array<int, max_label>;
using Types = std::array<int, n>;
using Caps = std::array<int, 6>;
using Gains = std::array<std::array<int, max_cap + 1>, max_label>;
using Cumulative = std::array<std::array<int, n + 1>, n + 1>;

int size(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int index_of_point(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }
int failure_score(int m) { return (m - 1) / 2; }
int useful_prefix(int m) { return m >= 62 ? 7 : (m >= 30 ? 8 : 9); }

void require(bool condition, std::string_view message) {
    if (!condition) throw std::runtime_error(std::string(message));
}

Cumulative cumulative_binomial() {
    Cumulative choose{}, cumulative{};
    for (int x = 0; x <= n; ++x) {
        choose[x][0] = 1;
        for (int y = 1; y <= x; ++y) choose[x][y] = choose[x - 1][y - 1] + choose[x - 1][y];
        std::partial_sum(choose[x].begin(), choose[x].end(), cumulative[x].begin());
    }
    return cumulative;
}

struct Profile {
    const Types& types;
    int q;
    int label_mask;
    int base_score;
    Counts terminal_union{}, universe{}, count{}, baseline{};
    std::array<Counts, n + 1> distance_counts{};
    std::array<int, subset_count> signature{};
    int total_baseline = 0;
    int largest_terminal = 0;

    Profile(const Types& point_types, int q_) : types(point_types), q(q_),
        label_mask((1 << q) - 1), base_score(1 << (q - 1)) {
        Counts universe_size{};
        for (int label = 1; label <= label_mask; ++label) {
            for (int x = 0; x < n; ++x) {
                if ((types[x] & label) == types[x]) universe[label] |= 1 << x;
                if ((types[x] & label) != 0) terminal_union[label] |= 1 << x;
            }
            universe_size[label] = size(universe[label]);
        }
        for (int i = 0; i < q; ++i) largest_terminal = std::max(largest_terminal, size(terminal_union[1 << i]));
        for (int set = 1; set < subset_count; ++set) {
            int label = signature[set] = signature[set & (set - 1)] | types[index_of_point(set)];
            int distance = universe_size[label] - size(set);
            ++count[label];
            ++distance_counts[distance][label];
            baseline[label] += distance;
            total_baseline += distance;
        }
    }

    int slack(int m) const {
        return q * failure_score(m) - m - (q - 2) * base_score - 1;
    }

    bool possible_block_counts(int m) const {
        if (m < label_mask || slack(m) < 0 || largest_terminal >= useful_prefix(m)) return false;
        int cap = failure_score(m) - base_score;
        if (cap < 0) return false;
        int extra = m - label_mask;
        int available = 0;
        Caps outside{};
        for (int label = 1; label <= label_mask; ++label) {
            int slots = std::min(count[label] - 1, cap);
            available += slots;
            for (int i = 0; i < q; ++i) if ((label & (1 << i)) == 0) outside[i] += slots;
        }
        return available >= extra && std::all_of(outside.begin(), outside.begin() + q,
            [&](int slots) { return slots + cap >= extra; });
    }

    // Bounds on the number of pairs (x, T) for |T| at most 3, 4, 5, and 6.
    std::array<int, 4> small_traces(const Cumulative& binomial) const {
        std::array<int, 4> bounds{};
        for (int x = 0; x < n; ++x) {
            for (int labels = types[x];; labels = (labels - 1) & types[x]) {
                int forced = size(terminal_union[labels] & ~(1 << x));
                int sign = size(labels) % 2 == 0 ? 1 : -1;
                for (int d = std::max(3, forced); d <= 6; ++d) {
                    bounds[d - 3] += sign * binomial[n - 1 - forced][d - forced];
                }
                if (labels == 0) break;
            }
        }
        return bounds;
    }

    bool terminal_trace_allowed(int x, int trace) const {
        for (int labels = types[x]; labels != 0; labels &= labels - 1) {
            int forbidden = terminal_union[labels & -labels] ^ (1 << x);
            if ((trace & forbidden) == forbidden) return false;
        }
        return true;
    }

    std::array<int, 4> direct_small_traces() const {
        std::array<int, 7> exact{};
        for (int trace = 0; trace < subset_count; ++trace) {
            int d = size(trace);
            if (d > 6) continue;
            for (int points = ground ^ trace; points != 0; points &= points - 1) {
                exact[d] += terminal_trace_allowed(index_of_point(points), trace);
            }
        }
        return {exact[0] + exact[1] + exact[2] + exact[3],
                exact[0] + exact[1] + exact[2] + exact[3] + exact[4],
                exact[0] + exact[1] + exact[2] + exact[3] + exact[4] + exact[5],
                std::accumulate(exact.begin(), exact.end(), 0)};
    }

    Counts single_block_saving(bool direct) const {
        Counts max_saving{};
        for (int set = 1; set < subset_count; ++set) {
            int label = signature[set];
            int distance = size(universe[label] ^ set);
            if (distance == 0) continue;
            int supported = 0;
            if (direct) {
                for (int sub = set; sub != 0; sub = (sub - 1) & set) supported += signature[sub] == label;
            } else {
                for (int sub = label;; sub = (sub - 1) & label) {
                    int term = 1 << size(set & universe[sub]);
                    supported += size(label ^ sub) % 2 == 0 ? term : -term;
                    if (sub == 0) break;
                }
            }
            max_saving[label] = std::max(max_saving[label], distance * supported);
        }
        return max_saving;
    }

    Gains gains(int cap, const Counts* single) const {
        Gains result{};
        for (int label = 1; label <= label_mask; ++label) {
            for (int e = 1; e <= std::min(count[label] - 1, cap); ++e) {
                int remaining_cost = 0;
                int close = 0;
                for (int distance = 0; distance < n; ++distance) {
                    close += distance_counts[distance][label];
                    remaining_cost += std::max(0, count[label] - (e + 1) * close);
                }
                int savings = baseline[label] - remaining_cost;
                result[label][e] = single == nullptr ? savings : std::min(savings, e * (*single)[label]);
            }
        }
        return result;
    }

    // Necessary conditions on the inactive blocks after a prefix.
    bool viable_residual(int residual, int m) const {
        int cap = failure_score(m) - base_score;
        int extra = m - label_mask;
        Counts members{}, available{};
        for (int S = residual; S != 0; S = (S - 1) & residual) ++members[signature[S]];
        int required = m - failure_score(m);
        for (int label = 1; label <= label_mask; ++label) {
            int inactive_baseline = (universe[label] & residual) == universe[label];
            required -= inactive_baseline;
            available[label] = std::min(cap, members[label] - inactive_baseline);
        }
        if (required <= 0) return true;
        if (required > extra) return false;
        for (int labels = 0; labels <= label_mask; ++labels) {
            std::array<int, 7> costs{};
            for (int label = 1; label <= label_mask; ++label) costs[size(labels & label)] += available[label];
            int left = required;
            int budget = size(labels) * cap;
            for (int price = 0; price <= q && left > 0; ++price) {
                int take = std::min(left, costs[price]);
                left -= take;
                budget -= take * price;
            }
            if (left != 0 || budget < 0) return false;
        }
        return true;
    }

    // Returns -1 when the complement of a covering terminal is already impossible.
    int largest_traces(int m) const {
        int r = n - useful_prefix(m) + 1;
        std::array<bool, subset_count> viable{};
        for (int R = 1; R < subset_count; ++R) if (size(R) == r) viable[R] = viable_residual(R, m);
        for (int i = 0; i < q; ++i) {
            int R = ground ^ terminal_union[1 << i];
            if (size(R) == r && !viable[R]) return -1;
        }
        int allowed = 0;
        for (int Q = 1; Q < subset_count; ++Q) {
            if (size(Q) != r + 1) continue;
            int possible_move_labels = 0;
            for (int points = Q; points != 0; points &= points - 1) {
                int y = points & -points;
                if (viable[Q ^ y]) possible_move_labels |= types[index_of_point(y)];
            }
            int chosen = ground ^ Q;
            for (int points = chosen; points != 0; points &= points - 1) {
                int x = index_of_point(points);
                if ((types[x] & possible_move_labels) == types[x]) {
                    allowed += terminal_trace_allowed(x, chosen ^ (1 << x));
                }
            }
        }
        return allowed;
    }
};

struct Marginal {
    int label;
    int value;
};

std::vector<Marginal> marginal_savings(const Profile& profile, const Gains& gains, int cap) {
    std::vector<Marginal> values;
    for (int label = 1; label <= profile.label_mask; ++label) {
        for (int e = 1; e <= std::min(profile.count[label] - 1, cap); ++e) {
            values.push_back({label, gains[label][e] - gains[label][e - 1]});
        }
    }
    return values;
}

void screen(const Profile& profile, const Gains& gains, const std::array<int, 4>& traces,
            std::vector<int>& pending) {
    int cap = failure_score(pending.back()) - profile.base_score;
    auto marginals = marginal_savings(profile, gains, cap);
    std::vector<int> values(marginals.size());
    for (int price : {0, 160, 320, 80, 480, 40, 20, 120, 200, 280, 360, 640, 800, 1050}) {
        if (pending.empty()) break;
        for (std::size_t j = 0; j < values.size(); ++j) {
            values[j] = marginals[j].value - price * (size(marginals[j].label) - 1);
        }
        int limit = pending.back() - profile.label_mask;
        require(limit <= static_cast<int>(values.size()), "insufficient marginal slots");
        std::partial_sort(values.begin(), values.begin() + limit, values.end(), std::greater<int>());
        std::array<int, last_m + 1> prefix{};
        std::partial_sum(values.begin(), values.begin() + limit, prefix.begin() + 1);
        std::erase_if(pending, [&](int m) {
            int upper = prefix[m - profile.label_mask] + price * profile.slack(m);
            return profile.total_baseline - upper > traces[useful_prefix(m) - 6];
        });
    }
}

int price_bound(const std::vector<Marginal>& marginals, const Caps& prices,
                int q, int cap, int extra) {
    Counts charge{};
    for (int label = 1; label < (1 << q); ++label) {
        charge[label] = charge[label & (label - 1)] + prices[index_of_point(label)];
    }
    std::vector<int> values;
    values.reserve(marginals.size());
    for (auto entry : marginals) values.push_back(entry.value - charge[entry.label]);
    require(extra <= static_cast<int>(values.size()), "insufficient slots for label prices");
    if (extra < static_cast<int>(values.size())) {
        std::nth_element(values.begin(), values.begin() + extra, values.end(), std::greater<int>());
    }
    int budget = cap * std::accumulate(prices.begin(), prices.begin() + q, 0);
    return std::accumulate(values.begin(), values.begin() + extra, budget);
}

int adjusted_savings(const Profile& profile, const Gains& gains, int m, int target) {
    int cap = failure_score(m) - profile.base_score;
    int extra = m - profile.label_mask;
    auto marginals = marginal_savings(profile, gains, cap);
    Caps prices{};
    int best = price_bound(marginals, prices, profile.q, cap, extra);
    // Any nonnegative vector gives a valid upper bound at each evaluation.
    for (int step : {128, 64, 32, 16, 8, 4, 2, 1}) {
        for (int sweep = 0; sweep < 4 && best >= target; ++sweep) {
            bool improved = false;
            for (int label = 0; label < profile.q; ++label) {
                auto trial = prices;
                trial[label] += step;
                int upper = price_bound(marginals, trial, profile.q, cap, extra);
                if (upper >= best && prices[label] >= step) {
                    trial[label] = prices[label] - step;
                    upper = price_bound(marginals, trial, profile.q, cap, extra);
                }
                if (upper < best) {
                    prices = trial;
                    best = upper;
                    improved = true;
                }
            }
            if (!improved) break;
        }
    }
    return best;
}

struct Totals {
    std::uint64_t profiles = 0;
    std::uint64_t admissible = 0;
    std::uint64_t residual_tests = 0;
    std::uint64_t individual_prices = 0;
};

void check_profile(const Types& types, int q, const Cumulative& binomial, bool direct,
                   Totals& totals) {
    ++totals.profiles;
    Profile profile(types, q);
    auto traces = profile.small_traces(binomial);
    std::vector<int> pending;
    for (int m = first_m; m <= last_m; ++m) {
        if (profile.possible_block_counts(m)) pending.push_back(m);
    }
    totals.admissible += pending.size();
    if (pending.empty()) return;
    int cap = failure_score(pending.back()) - profile.base_score;
    auto gains = profile.gains(cap, nullptr);
    screen(profile, gains, traces, pending);
    if (pending.empty()) return;
    if (direct) {
        traces = profile.direct_small_traces();
        require(traces == profile.small_traces(binomial), "trace counts disagree");
    }
    auto single = profile.single_block_saving(direct);
    gains = profile.gains(cap, &single);
    screen(profile, gains, traces, pending);
    for (int m : pending) {
        ++totals.residual_tests;
        int largest = profile.largest_traces(m);
        if (largest < 0) continue;
        ++totals.individual_prices;
        int target = profile.total_baseline - traces[useful_prefix(m) - 7] - largest;
        int upper = adjusted_savings(profile, gains, m, target);
        if (upper >= target) {
            throw std::runtime_error("uncertified q=" + std::to_string(q) + ", m=" + std::to_string(m));
        }
    }
}

std::vector<Counts> label_actions(int q) {
    Caps order{};
    std::iota(order.begin(), order.begin() + q, 0);
    std::vector<Counts> actions;
    do {
        Counts action{};
        for (int label = 1; label < (1 << q); ++label) {
            action[label] = action[label & (label - 1)] | (1 << order[index_of_point(label)]);
        }
        actions.push_back(action);
    } while (std::next_permutation(order.begin(), order.begin() + q));
    return actions;
}

std::uint64_t burnside(int q, int free, const std::vector<Counts>& actions) {
    std::uint64_t fixed_sum = 0;
    for (const auto& action : actions) {
        Counts visited{};
        std::array<std::uint64_t, n + 1> ways{};
        ways[0] = 1;
        for (int label = 1; label < (1 << q); ++label) {
            if (visited[label]) continue;
            int point = label;
            int length = 0;
            do {
                visited[point] = 1;
                ++length;
                point = action[point];
            } while (point != label);
            for (int degree = length; degree <= free; ++degree) ways[degree] += ways[degree - length];
        }
        fixed_sum += ways[free];
    }
    require(fixed_sum % actions.size() == 0, "nonintegral orbit count");
    return fixed_sum / actions.size();
}

bool canonical_prefix(const Types& types, int fixed, int end, const std::vector<Counts>& actions) {
    for (const auto& action : actions) {
        Types moved{};
        for (int i = fixed; i < end; ++i) moved[i] = action[types[i]];
        std::sort(moved.begin() + fixed, moved.begin() + end);
        if (std::lexicographical_compare(moved.begin() + fixed, moved.begin() + end,
                                         types.begin() + fixed, types.begin() + end)) return false;
    }
    return true;
}

void visit(int q, int fixed, int at, int least, Types& types, const std::vector<Counts>& actions,
           const Cumulative& binomial, bool direct, Totals& totals) {
    if (at == n) {
        check_profile(types, q, binomial, direct, totals);
        return;
    }
    for (int label = least; label < (1 << q); ++label) {
        types[at] = label;
        if (canonical_prefix(types, fixed, at + 1, actions)) {
            visit(q, fixed, at + 1, label, types, actions, binomial, direct, totals);
        }
    }
}
} // namespace

int main(int argc, char** argv) {
    try {
        bool direct = argc == 2 && std::string_view(argv[1]) == "--direct";
        require(argc == 1 || direct, "usage: ./verify [--direct]");
        auto binomial = cumulative_binomial();
        for (int q = 3; q <= 6; ++q) {
            Types types{};
            int fixed = 0;
            for (int i = 0; i < q; ++i) {
                types[fixed++] = 1 << i;
                if (q == 3) types[fixed++] = 1 << i;
            }
            auto actions = label_actions(q);
            Totals totals;
            visit(q, fixed, fixed, 1, types, actions, binomial, direct, totals);
            require(totals.profiles == burnside(q, n - fixed, actions), "incomplete profiles");
            std::cout << "q=" << q << ": " << totals.profiles << " profiles, "
                      << totals.admissible << " admissible pairs, " << totals.residual_tests
                      << " residual tests, " << totals.individual_prices << " individual price bounds\n";
        }
        std::cout << "PASS: all twelve-point cases with 25 through 125 blocks\n";
    } catch (const std::exception& error) {
        std::cerr << "FAIL: " << error.what() << '\n';
        return 1;
    }
}
