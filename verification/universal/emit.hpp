// Binary evidence, sent on stdout only in a STREAM build. check.cpp is the
// reader. No floating point data or computed bounds cross this boundary.
#ifdef STREAM
namespace evidence {
    void byte(int k) {
        assert(0 <= k && k <= 255);
        if (std::putchar(k) == EOF) std::abort();
    }
    void word(long long k) {
        assert(0 <= k && k < (1LL << 31));
        for (int j = 0; j < 4; ++j) byte((k >> (8*j)) & 255);
    }
    void leaf(const exact::Hint *h, int n) {
        assert(n >= 1 && n <= 12);
        byte(7+n);
        for (int z = 0; z < n; ++z, ++h) {
            byte(h->mode);
            byte(h->i);
            word(h->weight);
            if (h->mode == 2) continue;
            for (int j : {h->k,h->l,h->r,h->u,h->v,h->a,h->b}) byte(j);
            word(h->t);
            for (auto k : h->fractions) word(k+4*exact::G);
        }
    }
}
#else
namespace evidence {
    void byte(int) {}
    void leaf(const exact::Hint *, int) {}
}
#endif
