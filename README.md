# A Mahler-Free Upper Bound $\beta_3 \le 173/100$ for 3D Dual Transference and $\mathrm{Flt}(3) < 3.885$

[![CI](https://github.com/lluiseriksson/flatness-3d-mahler-transference/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/flatness-3d-mahler-transference/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete quadruple-verified research artifact for:

> **Lluís Eriksson**, *A Mahler-Free Upper Bound $\beta_3 \le 173/100$ for Three-Dimensional Dual Transference and a New Upper Bound $\mathrm{Flt}(3) < 3.885$ for Khinchin's Flatness Constant*, December 2026.

## Main Results

1. **Theorem 1 (3D Mahler Dual Transference, Mahler-Free):**
   $$\beta_3 := \sup_{C = -C \subset \mathbb{R}^3} \lambda_1(C, \Lambda)\,\lambda_1(C^*, \Lambda^*) \;\le\; \frac{173}{100} = 1.73, \qquad \mathrm{Flt}_{\mathrm{sym}}^{(0)}(3) = 2\beta_3 \le \frac{173}{50} = 3.46,$$
   breaking the Minkowski+Mahler barrier $6^{1/3} \approx 1.81712$ **without invoking Iriyeh–Shibata's 3D Mahler conjecture**.
2. **Theorem 2 (Khinchin's 3D Flatness Constant `C_73 = Flt(3)`):**
   $$\mathrm{Flt}(3) \;\le\; 1 + \frac{2}{\sqrt{3}} + \frac{173}{100} = 3.8847005\ldots < \frac{3885}{1000} < 3.89,$$
   strictly improving both Averkov–Codenotti–Macchia–Santos (2021, `< 3.972`) and Uyar (Dec 2026, `<= 3.91`).
3. **Theorem 3 & 4 (Exact 2D Book Proof & 3D Lower Bounds):**
   - 3-line Book proof of $\beta_2 = 4/3$ (formally verified directly from $0 \le s_1, s_2, t \le 1$ in Lean 4).
   - Exact $\mathbb{Q}(\sqrt{5})$ Golden Parallelepiped $C_\phi$ achieving $\lambda_1(C_\phi)\lambda_1(C_\phi^*) = \phi = \frac{1+\sqrt{5}}{2}$ (12 tight dual vectors).
   - Explicit rational $4$-facet polytope $C_4$ achieving $\beta(C_4) = \frac{10902518750}{6604276151} \approx 1.6508272 > 1.65082$.

## Quadruple Independent Verification

### 1. AST-Audited Pure-Stdlib Zero-Float Python Verifier (`verify_zero_float.py`)
```bash
python3 verify_zero_float.py
```
Verifies (0 floats, 0 third-party dependencies):
- Self-AST zero-float audit + zero `float`/`double` audit of `certify_exact_int128.cpp` (791 lines).
- Exhaustive $D = 1..6$ superlattice subgroup classification (`178` subgroups $\to$ `2` strict facet-pinned orbits: `D1_Z3`, `D2_bcc`).
- Exhaustive exact-$\mathbb{Q}$ Cramer-box classification $\to$ exactly `10` rank-3 $\mathrm{GL}_3(\mathbb{Z})$ classes ($\mathcal{C}_1,\dots,\mathcal{C}_{10}$) + `1` coplanar $m=3$ class ($\mathcal{C}_{11}$) = `11` total.
- Exact-$\mathbb{Q}$ automorphism groups and pairwise interior-disjoint polygonal tilings for all symmetry reductions (`8x, 6x, 4x, 2x, 8x, 4x, 2x, 8x`).
- Exact $\mathbb{Q}(\sqrt{5})$ Golden Parallelepiped and exact-$\mathbb{Q}$ 4-facet lower-bound witnesses, plus Theorem 2, Class $\mathcal{C}_{11}$, and 2D $(1\pm 4X)$ identities.

### 2. Zero-Float Exact-Integer (`__int128`) C++17 Certifier (`certify_exact_int128.cpp`)
```bash
g++ -O3 -march=native -fopenmp -std=c++17 -Wall -Wextra -Werror certify_exact_int128.cpp -o certify_exact_int128
./certify_exact_int128 173 100 25000000
```
Certifies all `11 / 11` exhaustive $\mathrm{GL}_3(\mathbb{Z})$ classes at $B^* = 173/100$ in `403.0 s` on 16 threads (`25,663,013` nodes, `12,831,512` certified leaves, `0` failures, `0` overflows, `0` floats). Full canonical log saved in [`exact_all11_173.log`](exact_all11_173.log).

### 3. Independent Zero-Float Python Proof-Tree Replay (`replay_cert.py`)
```bash
./certify_exact_int128 173 100 0 0 cert_c1.txt
./certify_exact_int128 173 100 0 1 cert_c2.txt
python3 -u replay_cert.py 0 cert_c1.txt 173 100
python3 -u replay_cert.py 1 cert_c2.txt 173 100
```
Independently replays exported proof trees from the root fundamental domain in pure arbitrary-precision `fractions.Fraction` (0 floats, 0 code shared with C++), verifying every Sutherland–Hodgman split, every Rule V/P/H/U leaf witness, and exact tree closure at EOF.

### 4. Standalone `Init`-Only Lean 4.36.0 Formalization (`lean/`)
```bash
cd lean && lake build && lake env lean AuditAxioms.lean
```
Builds `10/10` Lake jobs cleanly with `-DwarningAsError=true`, **16 audited theorems**, `0 sorryAx`, `0 Lean.ofReduceBool`, and zero external dependencies.

## License
MIT License — see [LICENSE](LICENSE).
