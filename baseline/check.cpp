// Independent sym-v1 implementation. 64 assignments per lane block.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using Word = std::uint64_t;

static void need(bool ok, const char* why) {
    if (!ok) throw why;
}

struct Node { Word a, b; };

int main(int argc, char** argv) try {
    if (argc != 3) return 2;
    std::ifstream file(argv[2], std::ios::binary);
    if (!file) return 2;
    std::string bytes(16385, '\0');
    file.read(bytes.data(), bytes.size());
    if (file.bad()) return 2;
    bytes.resize(file.gcount());
    need(bytes.size() <= 16384, "format");
    std::istringstream in(bytes);
    std::ostringstream normal;
    std::string tag;
    Word n, cost, claimed;
    need(bool(in >> tag >> n >> cost >> claimed) && tag == "sym-v1", "format");
    need(n > 0 && n <= 16 && std::to_string(n) == argv[1], "target");
    need(cost <= 62 - n, "size");
    normal << tag << ' ' << n << ' ' << cost << ' ' << claimed << '\n';
    std::vector<Node> nodes(cost);
    std::vector<Word> outs(n);
    for (auto& [a,b] : nodes) {
        need(bool(in >> tag >> a >> b) && tag == "&", "size");
        normal << "& " << a << ' ' << b << '\n';
    }
    for (Word& out : outs) {
        need(bool(in >> tag >> out) && tag == "=", "size");
        normal << "= " << out << '\n';
    }
    need(normal.str() == bytes, "format");

    const Word first = n + 1;
    std::array<unsigned, 64> level{};
    Word used = 0;
    auto dep = [&](Word mask, Word bound) {
        need((mask >> bound) == 0, "ref");
        unsigned h = 0;
        for (Word i = 0; i < bound; ++i)
            if ((mask >> i) & 1) h = std::max(h, level[i]);
        used |= mask;
        return h;
    };
    for (Word i = 0; i < cost; ++i) {
        Word here = first + i;
        auto dl = dep(nodes[i].a, here);
        auto dr = dep(nodes[i].b, here);
        level[here] = 1 + std::max(dl, dr);
    }
    unsigned longest = 0;
    for (Word m : outs) longest = std::max(longest, dep(m, first + cost));
    // With backward references only, every used gate must lead to an output
    // if and only if no gate is unreferenced.
    need((used >> first) == (Word(1) << cost) - 1, "dead");
    need(longest == claimed, "depth");

    const unsigned rows = 1u << n;
    for (unsigned base = 0; base < rows; base += 64) {
        std::array<Word, 64> signals{};
        std::vector<Word> wanted(n);
        for (unsigned i = 0; i < 64 && base+i < rows; ++i) {
            Word flag = Word(1) << i;
            signals[n] |= flag;
            unsigned ones = 0;
            for (Word j = 0; j < n; ++j)
                if (((base+i) >> j) & 1) {
                    signals[j] |= flag;
                    wanted[ones++] |= flag;
                }
        }
        auto eval = [&](Word mask) {
            Word r = 0;
            for (unsigned i = 0; mask; mask >>= 1, ++i)
                if (mask & 1) r ^= signals[i];
            return r;
        };
        for (Word i = 0; i < cost; ++i)
            signals[first+i] = eval(nodes[i].a) & eval(nodes[i].b);
        for (Word k = 0; k < n; ++k)
            need(eval(outs[k]) == wanted[k], "truth");
    }
    std::cout << "OK " << n << ' ' << cost << ' ' << longest << ' ' << rows << '\n';
    return 0;
} catch (const char* why) {
    std::cerr << "REJECT " << why << '\n';
    return 1;
}
