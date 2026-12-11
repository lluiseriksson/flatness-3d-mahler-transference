#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// ============================================================================
// 100% ZERO-FLOAT EXACT-INTEGER (__int128) CERTIFIER FOR ALL 11 CLASSES OF beta_3
// Proves: beta_3 <= P_B / Q_B = 173 / 100 (and Flt(3) <= 1 + 2/sqrt(3) + 173/100 < 389/100)
// ZERO float / double types in the entire certification kernel (clipping,
// framing, symmetry cuts, volume/hollowness/3-facet corner certification).
// ============================================================================

using i128 = __int128_t;

inline i128 iabs128(i128 x) { return x < 0 ? -x : x; }
inline int64_t gcd64(int64_t a, int64_t b) {
    a = a < 0 ? -a : a;
    b = b < 0 ? -b : b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a == 0 ? 1 : a;
}
inline i128 gcd128(i128 a, i128 b) {
    a = iabs128(a); b = iabs128(b);
    while (b) { i128 t = a % b; a = b; b = t; }
    return a == 0 ? 1 : a;
}

struct Rat {
    int64_t n, d; // d > 0, gcd(|n|, d) == 1
    Rat(int64_t nn = 0, int64_t dd = 1) {
        if (dd < 0) { nn = -nn; dd = -dd; }
        int64_t g = gcd64(nn, dd);
        n = nn / g; d = dd / g;
    }
};

inline Rat make_rat128(i128 nn, i128 dd) {
    if (dd < 0) { nn = -nn; dd = -dd; }
    i128 g = gcd128(nn, dd);
    nn /= g; dd /= g;
    if (iabs128(nn) > (i128(1) << 52) || dd > (i128(1) << 50)) {
        fprintf(stderr, "FATAL: Rat overflow!\n");
        abort();
    }
    return Rat((int64_t)nn, (int64_t)dd);
}

inline Rat operator+(Rat a, Rat b) { return make_rat128((i128)a.n * b.d + (i128)b.n * a.d, (i128)a.d * b.d); }
inline Rat operator-(Rat a, Rat b) { return make_rat128((i128)a.n * b.d - (i128)b.n * a.d, (i128)a.d * b.d); }
inline Rat operator*(Rat a, Rat b) { return make_rat128((i128)a.n * b.n, (i128)a.d * b.d); }
inline Rat operator/(Rat a, Rat b) { return make_rat128((i128)a.n * b.d, (i128)a.d * b.n); }
inline bool operator<(Rat a, Rat b) { return (i128)a.n * b.d < (i128)b.n * a.d; }
inline bool operator<=(Rat a, Rat b) { return (i128)a.n * b.d <= (i128)b.n * a.d; }
inline bool operator>(Rat a, Rat b) { return (i128)a.n * b.d > (i128)b.n * a.d; }
inline bool operator>=(Rat a, Rat b) { return (i128)a.n * b.d >= (i128)b.n * a.d; }
inline bool operator==(Rat a, Rat b) { return a.n == b.n && a.d == b.d; }
inline Rat rabs(Rat a) { return Rat(a.n < 0 ? -a.n : a.n, a.d); }

// Exact 3D rational vector stored with a single positive common denominator D:
// represents (x/D, y/D, z/D). All entries guaranteed <= 2^26 in magnitude.
struct Vec3Q {
    i128 x, y, z, D;
};
struct IVec3 {
    int64_t x, y, z;
};

inline i128 dot_int(const Vec3Q& a, const IVec3& z) {
    return a.x * z.x + a.y * z.y + a.z * z.z;
}
inline void cross_num(const Vec3Q& a, const Vec3Q& b, i128& cx, i128& cy, i128& cz) {
    cx = a.y * b.z - a.z * b.y;
    cy = a.z * b.x - a.x * b.z;
    cz = a.x * b.y - a.y * b.x;
}
inline i128 det_num(const Vec3Q& a, const Vec3Q& b, const Vec3Q& c) {
    i128 cx, cy, cz;
    cross_num(a, b, cx, cy, cz);
    return cx * c.x + cy * c.y + cz * c.z;
}

struct Poly2Q {
    int n = 0;
    Rat u[12], v[12];
};

// Exact Sutherland-Hodgman clip against halfplane a*u + b*v <= c (exact Rat!)
Poly2Q clip_poly_q(const Poly2Q& P, Rat a, Rat b, Rat c) {
    Poly2Q out;
    if (P.n == 0) return out;
    auto eval = [&](int i) -> Rat { return a * P.u[i] + b * P.v[i] - c; };
    Rat zero(0, 1);
    for (int i = 0; i < P.n; ++i) {
        int j = (i + 1) % P.n;
        Rat di = eval(i), dj = eval(j);
        if (di <= zero) {
            if (out.n >= 12) { fprintf(stderr, "FATAL: poly > 12 verts!\n"); abort(); }
            out.u[out.n] = P.u[i]; out.v[out.n] = P.v[i]; out.n++;
        }
        if ((di < zero && dj > zero) || (di > zero && dj < zero)) {
            Rat t = di / (di - dj);
            if (out.n >= 12) { fprintf(stderr, "FATAL: poly > 12 verts!\n"); abort(); }
            out.u[out.n] = P.u[i] + t * (P.u[j] - P.u[i]);
            out.v[out.n] = P.v[i] + t * (P.v[j] - P.v[i]);
            out.n++;
        }
    }
    Poly2Q clean;
    for (int i = 0; i < out.n; ++i) {
        int j = (i + out.n - 1) % out.n;
        if (!(out.u[i] == out.u[j] && out.v[i] == out.v[j])) {
            clean.u[clean.n] = out.u[i]; clean.v[clean.n] = out.v[i]; clean.n++;
        }
    }
    if (clean.n < 3) clean.n = 0;
    return clean;
}

// Compute cleanest dyadic split strictly inside (lo, hi) near midpoint!
// Guarantees exact cover: every x in [lo, hi] satisfies x <= mid OR x >= mid,
// AND keeps denominators tiny powers of 2!
Rat clean_dyadic_mid(Rat lo, Rat hi) {
    Rat span = hi - lo;
    // Target interval [lo + span/4, hi - span/4]
    Rat q1 = lo + span * Rat(1, 4);
    Rat q3 = hi - span * Rat(1, 4);
    // Find smallest p >= 0 such that there is an integer k with q1 <= k/2^p <= q3
    for (int p = 0; p <= 35; ++p) {
        i128 pow2 = i128(1) << p;
        // ceil(q1 * pow2):
        i128 num1 = (i128)q1.n * pow2;
        i128 k_lo = (num1 >= 0) ? ((num1 + q1.d - 1) / q1.d) : (num1 / q1.d);
        // floor(q3 * pow2):
        i128 num3 = (i128)q3.n * pow2;
        i128 k_hi = (num3 >= 0) ? (num3 / q3.d) : ((num3 - q3.d + 1) / q3.d);
        if (k_lo <= k_hi) {
            i128 k = (k_lo + k_hi) / 2;
            Rat cand = make_rat128(k, pow2);
            if (cand > lo && cand < hi) return cand;
        }
    }
    // Fallback: exact midpoint
    return (lo + hi) * Rat(1, 2);
}

struct FacetFrameQ {
    Rat a0[3], e1[3], e2[3];
    Poly2Q Q;
    Vec3Q to3d(Rat u, Rat v) const {
        Rat c[3];
        for (int r = 0; r < 3; ++r) c[r] = a0[r] + u * e1[r] + v * e2[r];
        i128 g01 = gcd128(c[0].d, c[1].d);
        i128 l01 = (i128)c[0].d / g01 * c[1].d;
        i128 g = gcd128(l01, c[2].d);
        i128 D = l01 / g * c[2].d;
        Vec3Q out;
        out.x = (i128)c[0].n * (D / c[0].d);
        out.y = (i128)c[1].n * (D / c[1].d);
        out.z = (i128)c[2].n * (D / c[2].d);
        out.D = D;
        // Safety bound: |x|, |y|, |z|, D <= 2^28 => 3x3 det <= 6*2^84, * 173^3 <= 2^110 << 2^127!
        const i128 LIM = i128(1) << 28;
        if (D <= 0 || D > LIM || iabs128(out.x) > LIM || iabs128(out.y) > LIM || iabs128(out.z) > LIM) {
            fprintf(stderr, "FATAL: Vec3Q bit-width limit exceeded (D=%lld)!\n", (long long)D);
            abort();
        }
        return out;
    }
};

struct ClassDefQ {
    int id;
    string name;
    vector<array<int,3>> P;
    vector<FacetFrameQ> frames;
};

FacetFrameQ build_frame_q(const vector<array<int,3>>& P, int idx) {
    FacetFrameQ F;
    int c0 = -1;
    for (int c = 0; c < 3; ++c) if (abs(P[idx][c]) == 1) { c0 = c; break; }
    int c1 = (c0 + 1) % 3, c2 = (c0 + 2) % 3;
    int s0 = P[idx][c0], p1 = P[idx][c1], p2 = P[idx][c2];
    for (int r = 0; r < 3; ++r) { F.a0[r] = Rat(0); F.e1[r] = Rat(0); F.e2[r] = Rat(0); }
    F.a0[c0] = Rat(1, s0);
    F.e1[c1] = Rat(1); F.e1[c0] = Rat(-p1, s0);
    F.e2[c2] = Rat(1); F.e2[c0] = Rat(-p2, s0);
    F.Q.n = 4;
    F.Q.u[0] = Rat(-4); F.Q.v[0] = Rat(-4);
    F.Q.u[1] = Rat( 4); F.Q.v[1] = Rat(-4);
    F.Q.u[2] = Rat( 4); F.Q.v[2] = Rat( 4);
    F.Q.u[3] = Rat(-4); F.Q.v[3] = Rat( 4);
    for (int j = 0; j < (int)P.size(); ++j) {
        if (j == idx) continue;
        Rat k0(0), k1(0), k2(0);
        for (int r = 0; r < 3; ++r) {
            Rat pr(P[j][r]);
            k0 = k0 + F.a0[r] * pr;
            k1 = k1 + F.e1[r] * pr;
            k2 = k2 + F.e2[r] * pr;
        }
        F.Q = clip_poly_q(F.Q, k1, k2, Rat(1) - k0);
        F.Q = clip_poly_q(F.Q, Rat(0) - k1, Rat(0) - k2, Rat(1) + k0);
    }
    return F;
}

// Build special frame for Class #15 (Coplanar m=3: p0=(1,0,0), p1=(0,1,0), p2=(1,-1,0), z_i in [-2, 2])
ClassDefQ build_class15() {
    ClassDefQ C;
    C.id = 15; C.name = "COPL_3";
    C.P = {{1,0,0}, {0,1,0}, {1,-1,0}};
    C.frames.resize(3);
    // Facet 0: a0 = (1, u, v), u in [0, 1], v in [0, 2] (WLOG v >= 0 by z -> -z symmetry!)
    {
        FacetFrameQ& F = C.frames[0];
        F.a0[0]=Rat(1); F.a0[1]=Rat(0); F.a0[2]=Rat(0);
        F.e1[0]=Rat(0); F.e1[1]=Rat(1); F.e1[2]=Rat(0);
        F.e2[0]=Rat(0); F.e2[1]=Rat(0); F.e2[2]=Rat(1);
        F.Q.n = 4;
        F.Q.u[0]=Rat(0); F.Q.v[0]=Rat(0);
        F.Q.u[1]=Rat(1); F.Q.v[1]=Rat(0);
        F.Q.u[2]=Rat(1); F.Q.v[2]=Rat(2);
        F.Q.u[3]=Rat(0); F.Q.v[3]=Rat(2);
    }
    // Facet 1: a1 = (u, 1, v), u in [0, 1], v in [-2, 2]
    {
        FacetFrameQ& F = C.frames[1];
        F.a0[0]=Rat(0); F.a0[1]=Rat(1); F.a0[2]=Rat(0);
        F.e1[0]=Rat(1); F.e1[1]=Rat(0); F.e1[2]=Rat(0);
        F.e2[0]=Rat(0); F.e2[1]=Rat(0); F.e2[2]=Rat(1);
        F.Q.n = 4;
        F.Q.u[0]=Rat(0); F.Q.v[0]=Rat(-2);
        F.Q.u[1]=Rat(1); F.Q.v[1]=Rat(-2);
        F.Q.u[2]=Rat(1); F.Q.v[2]=Rat(2);
        F.Q.u[3]=Rat(0); F.Q.v[3]=Rat(2);
    }
    // Facet 2: a2 = (u, u-1, v) = (0,-1,0) + u*(1,1,0) + v*(0,0,1), u in [0, 1], v in [-2, 2]
    {
        FacetFrameQ& F = C.frames[2];
        F.a0[0]=Rat(0); F.a0[1]=Rat(-1); F.a0[2]=Rat(0);
        F.e1[0]=Rat(1); F.e1[1]=Rat(1);  F.e1[2]=Rat(0);
        F.e2[0]=Rat(0); F.e2[1]=Rat(0);  F.e2[2]=Rat(1);
        F.Q.n = 4;
        F.Q.u[0]=Rat(0); F.Q.v[0]=Rat(-2);
        F.Q.u[1]=Rat(1); F.Q.v[1]=Rat(-2);
        F.Q.u[2]=Rat(1); F.Q.v[2]=Rat(2);
        F.Q.u[3]=Rat(0); F.Q.v[3]=Rat(2);
    }
    return C;
}

vector<IVec3> U_LIST, Z_LIST;
void init_lattices() {
    for (int a = -3; a <= 3; ++a)
        for (int b = -3; b <= 3; ++b)
            for (int c = -3; c <= 3; ++c) {
                if (a==0 && b==0 && c==0) continue;
                if (!((a>0) || (a==0 && b>0) || (a==0 && b==0 && c>0))) continue;
                if (std::gcd(std::gcd(abs(a), abs(b)), abs(c)) == 1) {
                    if (abs(a)<=2 && abs(b)<=2 && abs(c)<=2) U_LIST.push_back({a, b, c});
                    Z_LIST.push_back({a, b, c});
                }
            }
    auto l1 = [](IVec3 a, IVec3 b){ return llabs(a.x)+llabs(a.y)+llabs(a.z) < llabs(b.x)+llabs(b.y)+llabs(b.z); };
    sort(U_LIST.begin(), U_LIST.end(), l1);
    sort(Z_LIST.begin(), Z_LIST.end(), l1);
}

struct NodeQ {
    Poly2Q B[7];
    int depth;
};

struct NodeEvalQ {
    int m;
    Vec3Q V[7][12];
    int nv[7];
    Vec3Q mid[7]; // exact midpoint (average of bounding box of B_i, strictly inside B_i? No, vertex centroid is strictly inside convex B_i!)
};

inline void poly_span_q(const Poly2Q& P, Rat& umin, Rat& umax, Rat& vmin, Rat& vmax) {
    umin = umax = P.u[0];
    vmin = vmax = P.v[0];
    for (int i = 1; i < P.n; ++i) {
        if (P.u[i] < umin) umin = P.u[i];
        if (P.u[i] > umax) umax = P.u[i];
        if (P.v[i] < vmin) vmin = P.v[i];
        if (P.v[i] > vmax) vmax = P.v[i];
    }
}

inline void build_eval_q(const ClassDefQ& C, const NodeQ& nd, NodeEvalQ& ev) {
    ev.m = (int)C.P.size();
    for (int i = 0; i < ev.m; ++i) {
        ev.nv[i] = nd.B[i].n;
        Rat su(0), sv(0);
        for (int k = 0; k < ev.nv[i]; ++k) {
            ev.V[i][k] = C.frames[i].to3d(nd.B[i].u[k], nd.B[i].v[k]);
            su = su + nd.B[i].u[k];
            sv = sv + nd.B[i].v[k];
        }
        // Heuristic midpoint: simple rational approximation of centroid (only used for branching guidance!)
        ev.mid[i] = C.frames[i].to3d(su * Rat(1, ev.nv[i]), sv * Rat(1, ev.nv[i]));
    }
}

// ============================================================================
// 100% EXACT INTEGER VERIFICATION KERNEL (ZERO FLOATS!)
// ============================================================================

// Exact m=3 volume check:
//   - returns +1 if vol(C) > 8 everywhere (|det(v0,v1,v2)| < 1 at ALL corners -> non-hollow!)
//   - returns +2 if vol(C*) > 8 / (PB/QB)^3 everywhere (constant strict sign AND |det| > 6*QB^3/PB^3 -> certified!)
//   - returns  0 otherwise
inline int exact_check_m3_vol(const NodeEvalQ& ev, i128 PB, i128 QB) {
    if (ev.m != 3) return 0;
    bool all_lt1 = true;
    bool pos = false, neg = false;
    bool all_gt_pvol = true;
    i128 PB3 = PB * PB * PB;
    i128 sixQB3 = i128(6) * QB * QB * QB;
    for (int a = 0; a < ev.nv[0]; ++a) {
        const Vec3Q& v0 = ev.V[0][a];
        for (int b = 0; b < ev.nv[1]; ++b) {
            const Vec3Q& v1 = ev.V[1][b];
            i128 cx, cy, cz;
            cross_num(v0, v1, cx, cy, cz);
            i128 D01 = v0.D * v1.D;
            for (int c = 0; c < ev.nv[2]; ++c) {
                const Vec3Q& v2 = ev.V[2][c];
                i128 det = cx * v2.x + cy * v2.y + cz * v2.z;
                i128 D012 = D01 * v2.D;
                i128 adet = iabs128(det);
                if (adet >= D012) all_lt1 = false;
                if (det > 0) pos = true;
                else if (det < 0) neg = true;
                else all_gt_pvol = false;
                if (pos && neg) all_gt_pvol = false;
                if (all_gt_pvol && adet * PB3 <= sixQB3 * D012) all_gt_pvol = false;
                if (!all_lt1 && !all_gt_pvol) return 0;
            }
        }
    }
    if (all_lt1) return 1;
    if (all_gt_pvol) return 2;
    return 0;
}

// Exact hollowness refutation: returns witness z in hit_z when refuted!
inline bool exact_refute_hollow(const NodeEvalQ& ev, IVec3& best_z, i128& bz_num, i128& bz_den, IVec3* hit_z = nullptr) {
    bz_num = 1000; bz_den = 1;
    best_z = {0, 0, 0};
    for (const IVec3& z : Z_LIST) {
        bool refuted = true;
        for (int i = 0; i < ev.m; ++i) {
            for (int k = 0; k < ev.nv[i]; ++k) {
                if (iabs128(dot_int(ev.V[i][k], z)) >= ev.V[i][k].D) {
                    refuted = false;
                    break;
                }
            }
            if (!refuted) break;
        }
        if (refuted) { if (hit_z) *hit_z = z; return true; } // 100% EXACT NON-HOLLOW PROOF!
        // Track most violated z at midpoint (exact cross-multiplied comparison!)
        i128 mn = 0, md = 1;
        for (int i = 0; i < ev.m; ++i) {
            i128 n = iabs128(dot_int(ev.mid[i], z));
            i128 d = ev.mid[i].D;
            if (n * md > mn * d) { mn = n; md = d; }
        }
        if (mn * bz_den < bz_num * md) {
            bz_num = mn; bz_den = md; best_z = z;
        }
    }
    return false;
}

// Exact 3-facet corner certificate:
// Returns TRUE iff det(v_i, v_j, v_k) has constant strict sign across ALL corner triples
// AND Q_B * (D_i |det(u,v_j,v_k)| + D_j |det(v_i,u,v_k)| + D_k |det(v_i,v_j,u)|) <= P_B * |det(v_i,v_j,v_k)|
// at ALL corner triples! (100% EXACT BY MULTILINEAR VERTEX-ATTAINMENT THEOREM!)
inline bool exact_triple_certifies_u(const Vec3Q* Vi, int ni,
                                     const Vec3Q* Vj, int nj,
                                     const Vec3Q* Vk, int nk,
                                     const IVec3& u, i128 PB, i128 QB) {
    bool pos = false, neg = false;
    for (int a = 0; a < ni; ++a) {
        const Vec3Q& ai = Vi[a];
        for (int b = 0; b < nj; ++b) {
            const Vec3Q& aj = Vj[b];
            i128 ij_x, ij_y, ij_z;
            cross_num(ai, aj, ij_x, ij_y, ij_z);
            i128 c3_base = iabs128(ij_x * u.x + ij_y * u.y + ij_z * u.z);
            for (int c = 0; c < nk; ++c) {
                const Vec3Q& ak = Vk[c];
                i128 det = ij_x * ak.x + ij_y * ak.y + ij_z * ak.z;
                if (det > 0) pos = true;
                else if (det < 0) neg = true;
                else return false;
                if (pos && neg) return false;
                i128 jk_x, jk_y, jk_z, ki_x, ki_y, ki_z;
                cross_num(aj, ak, jk_x, jk_y, jk_z);
                cross_num(ak, ai, ki_x, ki_y, ki_z);
                i128 c1 = ai.D * iabs128(jk_x * u.x + jk_y * u.y + jk_z * u.z);
                i128 c2 = aj.D * iabs128(ki_x * u.x + ki_y * u.y + ki_z * u.z);
                i128 c3 = ak.D * c3_base;
                if (QB * (c1 + c2 + c3) > PB * iabs128(det)) return false;
            }
        }
    }
    return true;
}

inline bool exact_triple_nonsingular(const Vec3Q* Vi, int ni, const Vec3Q* Vj, int nj, const Vec3Q* Vk, int nk) {
    bool pos = false, neg = false;
    for (int a = 0; a < ni; ++a)
        for (int b = 0; b < nj; ++b) {
            i128 cx, cy, cz;
            cross_num(Vi[a], Vj[b], cx, cy, cz);
            for (int c = 0; c < nk; ++c) {
                i128 det = cx * Vk[c].x + cy * Vk[c].y + cz * Vk[c].z;
                if (det > 0) pos = true;
                else if (det < 0) neg = true;
                else return false;
                if (pos && neg) return false;
            }
        }
    return true;
}

// Pure integer Rule 1 certification + midpoint triple selection (ZERO FLOATS!)
inline bool exact_certify_rule1(const NodeEvalQ& ev, i128 PB, i128 QB,
                                int& mid_bi, int& mid_bj, int& mid_bk,
                                i128& best_mid_num, i128& best_mid_den,
                                int* wit_ijk = nullptr, IVec3* wit_u = nullptr) {
    best_mid_num = 1000; best_mid_den = 1;
    mid_bi = 0; mid_bj = 1; mid_bk = 2;
    // Heuristic score scaled by 10000: sc = 10000*mid_h - 1500*min(|det|, 3/2)
    i128 best_sc = i128(1) << 60;

    struct Cand { i128 sc; int i, j, k, uidx; };
    Cand cands[64];
    int nc = 0;

    for (int i = 0; i < ev.m; ++i)
        for (int j = i+1; j < ev.m; ++j) {
            i128 ij_x, ij_y, ij_z;
            cross_num(ev.mid[i], ev.mid[j], ij_x, ij_y, ij_z);
            for (int k = j+1; k < ev.m; ++k) {
                i128 det = ij_x * ev.mid[k].x + ij_y * ev.mid[k].y + ij_z * ev.mid[k].z;
                i128 adet = iabs128(det);
                if (adet == 0) continue;
                i128 jk_x, jk_y, jk_z, ki_x, ki_y, ki_z;
                cross_num(ev.mid[j], ev.mid[k], jk_x, jk_y, jk_z);
                cross_num(ev.mid[k], ev.mid[i], ki_x, ki_y, ki_z);

                i128 best_num = i128(1) << 120;
                int best_u = -1;
                for (int ui = 0; ui < (int)U_LIST.size(); ++ui) {
                    const IVec3& u = U_LIST[ui];
                    i128 num = ev.mid[i].D * iabs128(jk_x*u.x + jk_y*u.y + jk_z*u.z)
                             + ev.mid[j].D * iabs128(ki_x*u.x + ki_y*u.y + ki_z*u.z)
                             + ev.mid[k].D * iabs128(ij_x*u.x + ij_y*u.y + ij_z*u.z);
                    if (num < best_num) { best_num = num; best_u = ui; }
                }
                if (best_num * best_mid_den < best_mid_num * adet) {
                    best_mid_num = best_num; best_mid_den = adet;
                }
                // Integer heuristic score: 10000*(best_num/adet) - 1500*min(|det|/Dijk, 3/2)
                i128 Dijk = ev.mid[i].D * ev.mid[j].D * ev.mid[k].D;
                i128 det_cap_1000 = (adet * 2 <= Dijk * 3) ? (adet * 1000 / Dijk) : 1500;
                i128 sc = (best_num * 10000 / adet) - (det_cap_1000 * 3 / 2);
                if (sc < best_sc) { best_sc = sc; mid_bi = i; mid_bj = j; mid_bk = k; }
                if (QB * best_num <= PB * adet && nc < 64) {
                    cands[nc++] = {sc, i, j, k, best_u};
                }
            }
        }
    sort(cands, cands + nc, [](const Cand& a, const Cand& b){ return a.sc < b.sc; });
    for (int t = 0; t < nc; ++t) {
        int i = cands[t].i, j = cands[t].j, k = cands[t].k;
        if (!exact_triple_nonsingular(ev.V[i], ev.nv[i], ev.V[j], ev.nv[j], ev.V[k], ev.nv[k])) continue;
        if (exact_triple_certifies_u(ev.V[i], ev.nv[i], ev.V[j], ev.nv[j], ev.V[k], ev.nv[k], U_LIST[cands[t].uidx], PB, QB)) {
            if (wit_ijk) { wit_ijk[0]=i; wit_ijk[1]=j; wit_ijk[2]=k; }
            if (wit_u) *wit_u = U_LIST[cands[t].uidx];
            return true;
        }
        // Also test top 10 simplest u vectors
        for (int ui = 0; ui < min((int)U_LIST.size(), 10); ++ui) {
            if (ui == cands[t].uidx) continue;
            if (exact_triple_certifies_u(ev.V[i], ev.nv[i], ev.V[j], ev.nv[j], ev.V[k], ev.nv[k], U_LIST[ui], PB, QB)) {
                if (wit_ijk) { wit_ijk[0]=i; wit_ijk[1]=j; wit_ijk[2]=k; }
                if (wit_u) *wit_u = U_LIST[ui];
                return true;
            }
        }
    }
    return false;
}

void solve_class_exact(const ClassDefQ& C, i128 PB, i128 QB, long long max_nodes, const char* dump_path = nullptr) {
    int m = (int)C.P.size();
    NodeQ root;
    root.depth = 0;
    for (int i = 0; i < m; ++i) root.B[i] = C.frames[i].Q;

    // 100%-EXACT RATIONAL SYMMETRY BREAKING (all inequalities verified in verify_zero_float.py & Lean 4!):
    if (C.id == 0) {
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(0),  Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(0),  Rat(-1), Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(1),  Rat(0));
    }
    if (C.id == 3) {
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(1),  Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(-2), Rat(-1));
    }
    if (C.id == 4) {
        root.B[0] = clip_poly_q(root.B[0], Rat(0),  Rat(-1), Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(0),  Rat(-1, 2));
    }
    if (C.id == 5 || C.id == 12) {
        root.B[m - 1] = clip_poly_q(root.B[m - 1], Rat(2), Rat(-1), Rat(1));
    }
    if (C.id == 8) {
        root.B[3] = clip_poly_q(root.B[3], Rat(-1), Rat(0),  Rat(1, 2));
        root.B[3] = clip_poly_q(root.B[3], Rat(0),  Rat(-1), Rat(-1, 2));
        root.B[3] = clip_poly_q(root.B[3], Rat(-1), Rat(1),  Rat(1));
    }
    if (C.id == 11) {
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(1), Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(1),  Rat(1), Rat(1));
    }
    if (C.id == 14) {
        root.B[0] = clip_poly_q(root.B[0], Rat(-1), Rat(0),  Rat(0));
        root.B[0] = clip_poly_q(root.B[0], Rat(1),  Rat(-2), Rat(-1));
        root.B[0] = clip_poly_q(root.B[0], Rat(-2), Rat(2),  Rat(1));
    }

    for (int i = 0; i < m; ++i) {
        if (root.B[i].n < 3) { fprintf(stderr, "FATAL: empty root on Class #%d facet %d!\n", C.id, i); abort(); }
    }

    if (dump_path != nullptr) {
        auto t0 = chrono::steady_clock::now();
        FILE* fp = fopen(dump_path, "w");
        if (!fp) { fprintf(stderr, "FATAL: cannot open %s\n", dump_path); abort(); }
        long long d_vis=0, d_vol=0, d_pvol=0, d_hol=0, d_u=0, d_fail=0;
        int d_maxd = 0;
        function<void(const NodeQ&)> dfs_dump = [&](const NodeQ& nd) {
            d_vis++;
            if (nd.depth > d_maxd) d_maxd = nd.depth;
            NodeEvalQ ev;
            build_eval_q(C, nd, ev);
            int mv = exact_check_m3_vol(ev, PB, QB);
            if (mv == 1) { d_vol++; fprintf(fp, "V\n"); return; }
            if (mv == 2) { d_pvol++; fprintf(fp, "P\n"); return; }
            IVec3 best_z, hit_z; i128 bz_n, bz_d;
            if (exact_refute_hollow(ev, best_z, bz_n, bz_d, &hit_z)) {
                d_hol++; fprintf(fp, "H %lld %lld %lld\n", (long long)hit_z.x, (long long)hit_z.y, (long long)hit_z.z); return;
            }
            int bi, bj, bk, wijk[3]; i128 bm_n, bm_d; IVec3 wu;
            if (exact_certify_rule1(ev, PB, QB, bi, bj, bk, bm_n, bm_d, wijk, &wu)) {
                d_u++; fprintf(fp, "U %d %d %d %lld %lld %lld\n", wijk[0], wijk[1], wijk[2], (long long)wu.x, (long long)wu.y, (long long)wu.z); return;
            }
            if (nd.depth >= 62) { d_fail++; fprintf(fp, "FAIL\n"); return; }
            i128 M_hol = (bz_n < bz_d) ? ((bz_d - bz_n) * 10000 / bz_d) : 0;
            i128 M_u   = (QB * bm_n < PB * bm_d) ? ((PB * bm_d - QB * bm_n) * 10000 / (PB * bm_d)) : -10000;
            int split_f = -1, split_axis = 0; Rat best_score(-1);
            if (M_hol * 10 > M_u * 12 && M_hol > 1) {
                for (int i = 0; i < m; ++i) {
                    bool crosses = false;
                    for (int k = 0; k < ev.nv[i]; ++k)
                        if (iabs128(dot_int(ev.V[i][k], best_z)) >= ev.V[i][k].D) { crosses = true; break; }
                    if (crosses) {
                        Rat u0, u1, v0, v1; poly_span_q(nd.B[i], u0, u1, v0, v1);
                        Rat e1z = rabs(C.frames[i].e1[0]*Rat(best_z.x) + C.frames[i].e1[1]*Rat(best_z.y) + C.frames[i].e1[2]*Rat(best_z.z));
                        Rat e2z = rabs(C.frames[i].e2[0]*Rat(best_z.x) + C.frames[i].e2[1]*Rat(best_z.y) + C.frames[i].e2[2]*Rat(best_z.z));
                        Rat du = (u1 - u0) * e1z, dv = (v1 - v0) * e2z;
                        if (du > best_score) { best_score = du; split_f = i; split_axis = 0; }
                        if (dv > best_score) { best_score = dv; split_f = i; split_axis = 1; }
                    }
                }
            }
            if (split_f < 0) {
                int active[3] = {bi, bj, bk};
                for (int t = 0; t < 3; ++t) {
                    int i = active[t]; Rat u0, u1, v0, v1; poly_span_q(nd.B[i], u0, u1, v0, v1);
                    if (u1 - u0 > best_score) { best_score = u1 - u0; split_f = i; split_axis = 0; }
                    if (v1 - v0 > best_score) { best_score = v1 - v0; split_f = i; split_axis = 1; }
                }
                if (best_score <= Rat(1, 1000000)) {
                    for (int i = 0; i < m; ++i) {
                        Rat u0, u1, v0, v1; poly_span_q(nd.B[i], u0, u1, v0, v1);
                        if (u1 - u0 > best_score) { best_score = u1 - u0; split_f = i; split_axis = 0; }
                        if (v1 - v0 > best_score) { best_score = v1 - v0; split_f = i; split_axis = 1; }
                    }
                }
            }
            Rat u0, u1, v0, v1; poly_span_q(nd.B[split_f], u0, u1, v0, v1);
            NodeQ c1 = nd, c2 = nd; c1.depth = nd.depth + 1; c2.depth = nd.depth + 1;
            Rat mid = (split_axis == 0) ? clean_dyadic_mid(u0, u1) : clean_dyadic_mid(v0, v1);
            fprintf(fp, "S %d %d %lld %lld\n", split_f, split_axis, (long long)mid.n, (long long)mid.d);
            if (split_axis == 0) {
                c1.B[split_f] = clip_poly_q(nd.B[split_f], Rat(1), Rat(0), mid);
                c2.B[split_f] = clip_poly_q(nd.B[split_f], Rat(-1), Rat(0), Rat(0) - mid);
            } else {
                c1.B[split_f] = clip_poly_q(nd.B[split_f], Rat(0), Rat(1), mid);
                c2.B[split_f] = clip_poly_q(nd.B[split_f], Rat(0), Rat(-1), Rat(0) - mid);
            }
            if (c1.B[split_f].n < 3 || c2.B[split_f].n < 3) abort();
            dfs_dump(c1);
            dfs_dump(c2);
        };
        dfs_dump(root);
        fclose(fp);
        auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
        printf("DUMPED CERT Class #%2d -> %s | nodes=%lld (vol=%lld, pvol=%lld, hol=%lld, u=%lld, fail=%lld) | maxd=%d | %lld.%03llds\n",
               C.id, dump_path, d_vis, d_vol, d_pvol, d_hol, d_u, d_fail, d_maxd, (long long)(ms/1000), (long long)(ms%1000));
        return;
    }

    vector<NodeQ> pool = {root};
    long long vis = 0, p_vol = 0, p_pvol = 0, p_hol = 0, p_u = 0, fail = 0;
    int maxd = 0;
    auto t0 = chrono::steady_clock::now();

    auto expand = [&](const NodeQ& nd, vector<NodeQ>& out,
                      long long& lvol, long long& lpvol, long long& lh, long long& lu, long long& lf) {
        NodeEvalQ ev;
        build_eval_q(C, nd, ev);
        int mv = exact_check_m3_vol(ev, PB, QB);
        if (mv == 1) { lvol++; return; }
        if (mv == 2) { lpvol++; return; }
        IVec3 best_z; i128 bz_n, bz_d;
        if (exact_refute_hollow(ev, best_z, bz_n, bz_d)) { lh++; return; }
        int bi, bj, bk; i128 bm_n, bm_d;
        if (exact_certify_rule1(ev, PB, QB, bi, bj, bk, bm_n, bm_d)) { lu++; return; }
        if (nd.depth >= 62) { lf++; return; }

        // Pure integer margin comparison (scaled by 10000):
        // M_hol = max(0, 1 - bz_n/bz_d), M_u = (PB/QB - bm_n/bm_d) / (PB/QB) = 1 - (QB*bm_n)/(PB*bm_d)
        i128 M_hol = (bz_n < bz_d) ? ((bz_d - bz_n) * 10000 / bz_d) : 0;
        i128 M_u   = (QB * bm_n < PB * bm_d) ? ((PB * bm_d - QB * bm_n) * 10000 / (PB * bm_d)) : -10000;

        int split_f = -1, split_axis = 0;
        Rat best_score(-1);

        if (M_hol * 10 > M_u * 12 && M_hol > 1) {
            for (int i = 0; i < m; ++i) {
                bool crosses = false;
                for (int k = 0; k < ev.nv[i]; ++k) {
                    if (iabs128(dot_int(ev.V[i][k], best_z)) >= ev.V[i][k].D) { crosses = true; break; }
                }
                if (crosses) {
                    Rat u0, u1, v0, v1;
                    poly_span_q(nd.B[i], u0, u1, v0, v1);
                    Rat e1z = rabs(C.frames[i].e1[0]*Rat(best_z.x) + C.frames[i].e1[1]*Rat(best_z.y) + C.frames[i].e1[2]*Rat(best_z.z));
                    Rat e2z = rabs(C.frames[i].e2[0]*Rat(best_z.x) + C.frames[i].e2[1]*Rat(best_z.y) + C.frames[i].e2[2]*Rat(best_z.z));
                    Rat du = (u1 - u0) * e1z;
                    Rat dv = (v1 - v0) * e2z;
                    if (du > best_score) { best_score = du; split_f = i; split_axis = 0; }
                    if (dv > best_score) { best_score = dv; split_f = i; split_axis = 1; }
                }
            }
        }
        if (split_f < 0) {
            int active[3] = {bi, bj, bk};
            for (int t = 0; t < 3; ++t) {
                int i = active[t];
                Rat u0, u1, v0, v1;
                poly_span_q(nd.B[i], u0, u1, v0, v1);
                if (u1 - u0 > best_score) { best_score = u1 - u0; split_f = i; split_axis = 0; }
                if (v1 - v0 > best_score) { best_score = v1 - v0; split_f = i; split_axis = 1; }
            }
            if (best_score <= Rat(1, 1000000)) {
                for (int i = 0; i < m; ++i) {
                    Rat u0, u1, v0, v1;
                    poly_span_q(nd.B[i], u0, u1, v0, v1);
                    if (u1 - u0 > best_score) { best_score = u1 - u0; split_f = i; split_axis = 0; }
                    if (v1 - v0 > best_score) { best_score = v1 - v0; split_f = i; split_axis = 1; }
                }
            }
        }

        if (split_f < 0 || split_f >= m || nd.B[split_f].n < 3) { lf++; return; }
        Rat u0, u1, v0, v1;
        poly_span_q(nd.B[split_f], u0, u1, v0, v1);
        NodeQ c1 = nd, c2 = nd;
        c1.depth = nd.depth + 1;
        c2.depth = nd.depth + 1;
        if (split_axis == 0) {
            Rat um = clean_dyadic_mid(u0, u1);
            c1.B[split_f] = clip_poly_q(nd.B[split_f], Rat(1),  Rat(0), um);
            c2.B[split_f] = clip_poly_q(nd.B[split_f], Rat(-1), Rat(0), Rat(0) - um);
        } else {
            Rat vm = clean_dyadic_mid(v0, v1);
            c1.B[split_f] = clip_poly_q(nd.B[split_f], Rat(0), Rat(1),  vm);
            c2.B[split_f] = clip_poly_q(nd.B[split_f], Rat(0), Rat(-1), Rat(0) - vm);
        }
        // EXACT COVER INVARIANT: both halves MUST be valid 2D polygons!
        if (c1.B[split_f].n < 3 || c2.B[split_f].n < 3) {
            fprintf(stderr, "FATAL: split dropped polygon!\n");
            abort();
        }
        out.push_back(c1);
        out.push_back(c2);
    };

    while (!pool.empty() && pool.size() < 256 && vis < max_nodes) {
        vector<NodeQ> np;
        for (const auto& nd : pool) {
            vis++; maxd = max(maxd, nd.depth);
            expand(nd, np, p_vol, p_pvol, p_hol, p_u, fail);
        }
        pool.swap(np);
    }

    atomic<long long> g_vis(vis), g_vol(p_vol), g_pvol(p_pvol), g_hol(p_hol), g_u(p_u), g_fail(fail);
    atomic<int> g_maxd(maxd);
    atomic<bool> aborted(false);

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < (int)pool.size(); ++idx) {
        vector<NodeQ> stk;
        stk.reserve(128);
        stk.push_back(pool[idx]);
        long long lv = 0, lvol = 0, lpvol = 0, lh = 0, lu = 0, lf = 0;
        int lmd = 0;
        while (!stk.empty()) {
            if (aborted.load(memory_order_relaxed)) break;
            NodeQ nd = stk.back(); stk.pop_back();
            lv++;
            if (nd.depth > lmd) lmd = nd.depth;
            if ((lv & 16383) == 0) {
                long long tot = g_vis.fetch_add(16384, memory_order_relaxed) + 16384;
                if (tot > max_nodes) { aborted.store(true, memory_order_relaxed); break; }
            }
            expand(nd, stk, lvol, lpvol, lh, lu, lf);
        }
        g_vis.fetch_add(lv & 16383, memory_order_relaxed);
        g_vol.fetch_add(lvol, memory_order_relaxed);
        g_pvol.fetch_add(lpvol, memory_order_relaxed);
        g_hol.fetch_add(lh, memory_order_relaxed);
        g_u.fetch_add(lu, memory_order_relaxed);
        g_fail.fetch_add(lf, memory_order_relaxed);
        int cur = g_maxd.load();
        while (lmd > cur && !g_maxd.compare_exchange_weak(cur, lmd)) {}
    }

    auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    string status = aborted.load() ? "BUDGET_HIT" : (g_fail.load() > 0 ? "DEPTH_FAIL" : "EXACT_PROVED!!");
    printf("Class #%2d [%-6s m=%d] B*=%lld/%lld -> %-14s | nodes=%9lld (vol=%6lld, pvol=%5lld, hol=%7lld, u=%8lld, fail=%lld) | maxd=%2d | %lld.%03llds\n",
           C.id, C.name.c_str(), m, (long long)PB, (long long)QB, status.c_str(),
           g_vis.load(), g_vol.load(), g_pvol.load(), g_hol.load(), g_u.load(), g_fail.load(),
           g_maxd.load(), (long long)(ms / 1000), (long long)(ms % 1000));
    fflush(stdout);
}

int main(int argc, char** argv) {
    long long PB = (argc > 1) ? atoll(argv[1]) : 173;
    long long QB = (argc > 2) ? atoll(argv[2]) : 100;
    long long max_nodes = (argc > 3) ? atoll(argv[3]) : 25000000LL;
    int only_id = (argc > 4) ? atoi(argv[4]) : -1;
    const char* dump_path = (argc > 5) ? argv[5] : nullptr;
    init_lattices();
    vector<ClassDefQ> classes = {
        {0,  "D1_Z3",  {{1,0,0}, {0,1,0}, {0,0,1}}, {}},
        {1,  "D2_bcc", {{1,0,0}, {0,1,0}, {-1,-1,2}}, {}},
        {3,  "D1_Z3",  {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,-1}}, {}},
        {4,  "D1_Z3",  {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,0}}, {}},
        {5,  "D2_bcc", {{1,0,0}, {0,1,0}, {-1,-1,2}, {1,1,-1}}, {}},
        {8,  "D1_Z3",  {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,0}, {1,-1,-1}}, {}},
        {9,  "D2_bcc", {{1,0,0}, {0,1,0}, {-1,-1,2}, {1,0,-1}, {1,1,-1}}, {}},
        {11, "D1_Z3",  {{1,0,0}, {0,1,0}, {0,0,1}, {1,0,-1}, {1,-1,0}, {1,-1,-1}}, {}},
        {12, "D2_bcc", {{1,0,0}, {0,1,0}, {-1,-1,2}, {0,1,-1}, {1,0,-1}, {1,1,-1}}, {}},
        {14, "D2_bcc", {{1,0,0}, {0,1,0}, {-1,-1,2}, {0,0,1}, {0,1,-1}, {1,0,-1}, {1,1,-1}}, {}},
    };
    for (auto& C : classes) {
        for (int i = 0; i < (int)C.P.size(); ++i)
            C.frames.push_back(build_frame_q(C.P, i));
    }
    classes.push_back(build_class15());
    printf("=== 100%% ZERO-FLOAT EXACT-INTEGER (__int128) CERTIFIER (threads=%d, B*=%lld/%lld, max_nodes=%lld) ===\n",
           omp_get_max_threads(), PB, QB, max_nodes);
    for (const auto& C : classes) {
        if (only_id >= 0 && C.id != only_id) continue;
        solve_class_exact(C, PB, QB, max_nodes, dump_path);
    }
    return 0;
}
