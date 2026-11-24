// The C++ binding against the library, on the shared vectors (tests/make_vectors.py): every answer and every word the reference's.
// Usage: test VECTORS
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#include "fahrdraw.hpp"

static std::vector<std::vector<uint64_t>> fields(const std::string &line) {
    std::vector<std::vector<uint64_t>> out;
    std::stringstream ss(line);
    std::string f;
    while (std::getline(ss, f, '|')) {
        std::stringstream fs(f);
        std::vector<uint64_t> xs;
        uint64_t x;
        while (fs >> x) xs.push_back(x);
        out.push_back(xs);
    }
    return out;
}

static std::vector<uint32_t> counted(const std::vector<uint64_t> &f) { return std::vector<uint32_t>(f.begin() + 1, f.begin() + 1 + f[0]); }

template <class F> static int answer(F f) {
    try { f(); return 0; } catch (const fahrdraw::error &e) { return e.code(); }
}

int main(int argc, char **argv) {
    if (argc != 2) { std::cerr << "usage: test VECTORS\n"; return 2; }
    fahrdraw::init();
    std::ifstream in(argv[1]);
    std::string line;
    int tests = 0, bad = 0;
    while (std::getline(in, line)) {
        auto f = fields(line);
        char kind = line[0];
        bool good = true;
        if (kind == 'K') {
            good = fahrdraw::kernel() == counted(f[1]);
        } else if (kind == 'T') {
            good = fahrdraw::kernel_tiled() == counted(f[1]);
        } else if (kind == 'B') {
            uint64_t m = f[1][3];
            fahrdraw::buffer b{uint32_t(f[1][0]), uint32_t(f[1][1]), uint32_t(f[1][2])};
            for (uint64_t c = 0; c < m; c++) {
                const auto &a = f[2 + c];
                auto u = [&](int k) { return uint32_t(a[k]); };
                switch (a[0]) {
                case 1: b.clear(u(1)); break;
                case 2: b.rect(u(1), u(2), u(3), u(4), u(5)); break;
                case 3: b.tri(u(1), u(2), u(3), u(4), u(5), u(6), u(7)); break;
                case 5: b.image(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14)); break;
                default: b.blend(u(1)); break;
                }
            }
            fahrdraw::bins_t got{};
            int r = answer([&] { got = b.bins(uint32_t(f[2 + m][0])); });
            std::vector<uint32_t> want = counted(f[4 + m]);
            good = uint64_t(r) == f[3 + m][0] && got.words == want && (r != 0 || got.longest == want[3]);
        } else if (kind == 'C') {
            std::vector<uint32_t> w = counted(f[2]);
            fahrdraw::info i{};
            int r = answer([&] { i = fahrdraw::check(w, size_t(f[1][0])); });
            std::vector<uint64_t> have{uint64_t(r)};
            if (r == 0) have.insert(have.end(), {i.width, i.height, i.commands});
            good = have == f[3];
        } else {
            uint64_t W = f[1][0], H = f[1][1], cap = f[1][2], m = f[1][3];
            std::vector<uint64_t> have;
            std::vector<uint32_t> words;
            fahrdraw::buffer *b = nullptr;
            int r = answer([&] { b = new fahrdraw::buffer(uint32_t(W), uint32_t(H), uint32_t(cap)); });
            have.push_back(uint64_t(r));
            if (b) {
                for (uint64_t c = 0; c < m; c++) {
                    const auto &a = f[2 + c];
                    auto u = [&](int k) { return uint32_t(a[k]); };
                    have.push_back(uint64_t(answer([&] {
                        switch (a[0]) {
                        case 1: b->clear(u(1)); break;
                        case 2: b->rect(u(1), u(2), u(3), u(4), u(5)); break;
                        case 3: b->tri(u(1), u(2), u(3), u(4), u(5), u(6), u(7)); break;
                        case 5: b->image(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14)); break;
                        default: b->blend(u(1)); break;
                        }
                    })));
                }
                words = b->words();
                delete b;
            }
            good = have == f[2 + m] && words == counted(f[3 + m]);
        }
        tests++;
        if (!good && ++bad <= 5) std::cerr << "WRONG: " << line.substr(0, 160) << "\n";
    }
    std::cout << tests << " vectors through the C++ binding, " << bad << " wrong\n";
    return bad ? 1 : 0;
}
