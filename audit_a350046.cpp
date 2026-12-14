// Independent audit of the two finite parts of the A350046 argument.
// Build with: c++ -std=c++17 -O2 audit_a350046.cpp -o audit
// Run with:   ./audit
// No imported prime list, interval skipping, floating point or assertions.

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using std::vector;

// Trial division using all preceding primes up to the square root.
bool is_prime(int n, const vector<int>& primes) {
    if (n < 2) return false;
    for (int p : primes) {
        if (int64_t(p) * p > n) break;
        if (n % p == 0) return false;
    }
    return true;
}

// If s is the base-p digit sum of m, then v_p(m!) = (m - s)/(p - 1).
// Each digit a_j contributes a_j * (1 + p + ... + p^(j-1)) to v_p(m!).
int exponent(int m, int p) {
    int s = 0;
    for (int k = m; k > 0; k /= p) s += k % p;
    return (m - s) / (p - 1);
}

int main() {
    vector<int> primes;
    for (int n = 2; n <= 4001000; ++n)
        if (is_prime(n, primes)) primes.push_back(n);
    if (primes.back() < 4000000)
        throw std::runtime_error("Insufficient prime range");

    // This checks every possible largest prime a <= x for 3000 <= x < 4e6.
    int count = 0, at = 0, fourth = 0;
    int64_t min_slack = 4000001;
    auto start = std::upper_bound(primes.begin(), primes.end(), 3000) - 1;
    if (*start != 2999) throw std::runtime_error("Wrong lower endpoint");
    for (auto it = start; *it < 4000000; ++it) {
        int a = *it, b = primes.at((it - primes.begin()) + 4);
        int64_t slack = a - int64_t(b - a) * (b - a);
        if (slack <= 0) throw std::runtime_error("Failed four-prime inequality");
        if (slack < min_slack) {
            min_slack = slack;
            at = a;
            fourth = b;
        }
        ++count;
    }
    std::cout << "Prime blocks: " << count << ". Minimum a - (b-a)^2: "
              << min_slack << " at a=" << at << ", b=" << fourth << ".\n";

    vector<int> terms;
    int last = 0, max_q = 0, first_at = 0;
    for (int m = 2; m < 18000000; ++m) {
        bool multiple = false, composite = false;
        int prev = exponent(m, 2);
        for (std::size_t i = 1; primes.at(i) <= m; ++i) {
            int q = primes[i], cur = exponent(m, q);
            int d = prev - cur;
            if (d < 0) throw std::runtime_error("Negative gap");
            if (d > 0 && d % 4 == 0) {
                multiple = composite = true;
                if (m >= 1799 && q > max_q) { max_q = q; first_at = m; }
                break; // One witness certifies both properties.
            }
            if (m <= 1798 && d >= 2 && !is_prime(d, primes))
                composite = true;
            prev = cur;
        }
        if (m >= 1799 && !multiple)
            throw std::runtime_error("Missing multiple-of-four witness");
        if (!multiple) last = m;
        if (!composite) terms.push_back(m);
    }
    std::cout << "Checked every m from 2 through 17999999. Terms:";
    for (int m : terms) std::cout << ' ' << m;
    std::cout << "\nLast m without a positive gap divisible by four: " << last
              << "\nLargest right prime of the first witness for m >= 1799: "
              << max_q << " (first at " << first_at << ").\n";
    if (count != 282717 || last != 1798 ||
        terms != vector<int>{2,3,4,5,6,7,8,9,12,13,15,32,35,162,163})
        throw std::runtime_error("Result differs from the proposed theorem");
}
