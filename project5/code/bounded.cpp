// A second, bounded check. Re-evaluate raj, inv and maj for each candidate.
// No contraction, tail counting, or fitted recurrence is used here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

constexpr int bound = 3;
constexpr int length_limit = 16;
using Word = std::array<int, length_limit>;
std::uint64_t hist[length_limit+1][bound+1][bound+1] = {};

void visit(const Word& w, int n) {
    int raj = 0, inv = 0, maj = 0;
    Word lis{};
    for (int s=n-1; s>=0; --s) {
        lis[s] = 1;
        for (int t=s+1; t<n; ++t) {
            if (w[s] < w[t])
                lis[s] = std::max(lis[s], 1+lis[t]);
            else
                ++inv;
        }
        raj += n-s-lis[s];
        if (s>0 && w[s-1]>w[s]) maj += s;
    }
    int i = raj-inv, j = raj-maj;
    assert(i>=0 && j>=0);
    // The only pruning rule is monotonicity under appending (Lemma 2.2).
    if (i>bound || j>bound) return;
    ++hist[n][i][j];
    if (n == length_limit) return;
    for (int b=1; b<=n+1; ++b) {
        Word u{};
        for (int t=0; t<n; ++t) u[t] = w[t]+(w[t]>=b);
        u[n] = b;
        visit(u, n+1);
    }
}

int main() {
    static_assert(length_limit<=20, "20! fits in uint64_t");
    visit(Word{1}, 1);
    std::cout << "n,i,j,count\n";
    for (int n=1; n<=length_limit; ++n)
        for (int i=0; i<=bound; ++i)
            for (int j=0; j<=bound; ++j)
                std::cout << n << ',' << i << ',' << j << ',' << hist[n][i][j] << '\n';
}
