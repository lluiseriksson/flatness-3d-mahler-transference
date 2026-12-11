import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "figure.dpi": 300,
})

# ============================================================================
# FIGURE 1: 2-panel (Left: All 11 classes beta_max vs 1.73 vs 6^(1/3);
#                    Right: Flt(3) World Record Timeline)
# ============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"width_ratios": [1.35, 1.0]})

labels = [r"$\mathcal{C}_1$" + "\nD1,m=3", r"$\mathcal{C}_2$" + "\nD2,m=3", r"$\mathcal{C}_3$" + "\nD1,m=4",
          r"$\mathcal{C}_4$" + "\nD1,m=4", r"$\mathcal{C}_5$" + "\nD2,m=4", r"$\mathcal{C}_6$" + "\nD1,m=5",
          r"$\mathcal{C}_7$" + "\nD2,m=5", r"$\mathcal{C}_8$" + "\nD1,m=6", r"$\mathcal{C}_9$" + "\nD2,m=6",
          r"$\mathcal{C}_{10}$" + "\nD2,m=7", r"$\mathcal{C}_{11}$" + "\nCopl."]
max_vals = [1.618034, 1.000000, 1.650882, 1.640607, 1.650953,
            1.638360, 1.611809, 1.640046, 1.634544, 1.586456, 1.618034]
x = np.arange(len(labels))
colors = ["#2b5c8f" if "D1" in l else ("#3d8c6e" if "D2" in l else "#8a6d3b") for l in labels]

bars = ax1.bar(x, max_vals, width=0.62, color=colors, edgecolor="#1c2833", linewidth=0.7, alpha=0.90, zorder=3)
ax1.axhline(6**(1/3), color="#b03a2e", linestyle="--", linewidth=1.4, label=r"Minkowski + Mahler $6^{1/3} \approx 1.8171$", zorder=4)
ax1.axhline(1.73, color="#117a65", linestyle="-", linewidth=1.8, label=r"This work (exact $\mathbb{Z}$): $\beta_3 \leq 173/100 = 1.73$", zorder=5)
ax1.axhline(1.650827, color="#d68910", linestyle=":", linewidth=1.3, label=r"Exact $\mathbb{Q}$ witness $\beta_4 = 1.65083$", zorder=4)
ax1.axhline((1 + math.sqrt(5)) / 2, color="#6c3483", linestyle="-.", linewidth=1.1, label=r"Golden cube $\phi = \frac{1+\sqrt{5}}{2} \approx 1.6180$", zorder=4)
ax1.fill_between([-0.6, len(labels) - 0.4], 1.73, 6**(1/3), color="#117a65", alpha=0.09, zorder=1)

ax1.set_xticks(x)
ax1.set_xticklabels(labels, fontsize=7.5)
ax1.set_ylim(0.9, 1.92)
ax1.set_ylabel(r"$\beta(C) = \lambda_1(C, \mathbb{Z}^3)\,\lambda_1(C^*, \mathbb{Z}^3)$")
ax1.set_title(r"(a) Exact 11-Class $GL_3(\mathbb{Z})$ Spectrum vs. Certified Ceiling")
ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
ax1.legend(loc="lower right", framealpha=0.95, edgecolor="#cccccc")

# Panel (b): Flt(3) Bounds Comparison
flt_labels = ["Codenotti–Santos\n(2019, Lower)", "This Work\n(Exact __int128)", "Uyar\n(Dec 2026)", "ACMS\n(2021, DAM)"]
flt_vals = [2 + math.sqrt(2), 1 + 2 / math.sqrt(3) + 1.73, 3.91, 1 + 2 / math.sqrt(3) + 6**(1/3)]
flt_cols = ["#7f8c8d", "#117a65", "#2e86c1", "#b03a2e"]
y = np.arange(len(flt_labels))

ax2.barh(y, flt_vals, height=0.52, color=flt_cols, edgecolor="#1c2833", linewidth=0.8, alpha=0.92, zorder=3)
for idx, val in enumerate(flt_vals):
    tag = f"{val:.4f}" if idx != 2 else "3.9100"
    ax2.text(val + 0.012, idx, tag, va="center", ha="left", fontsize=8.5, fontweight="bold" if idx == 1 else "normal")
ax2.axvline(2 + math.sqrt(2), color="#7f8c8d", linestyle=":", linewidth=1.0, zorder=2)
ax2.set_yticks(y)
ax2.set_yticklabels(flt_labels, fontsize=8.5)
ax2.set_xlim(3.25, 4.10)
ax2.set_xlabel(r"Khinchin 3D Flatness Constant $\mathrm{Flt}(3)$")
ax2.set_title(r"(b) Standing Bounds on $\mathrm{Flt}(3)$ (Dec 2026)")
ax2.grid(axis="x", linestyle=":", alpha=0.5, zorder=0)

plt.tight_layout()
plt.savefig("fig1_beta3_flt3.pdf", bbox_inches="tight")
plt.savefig("fig1_beta3_flt3.png", dpi=240, bbox_inches="tight")
plt.close()

# ============================================================================
# FIGURE 2: Exact __int128 B&B Certified Leaves & Runtime Across All 11 Classes
# ============================================================================
cids = [r"$\mathcal{C}_1$", r"$\mathcal{C}_2$", r"$\mathcal{C}_3$", r"$\mathcal{C}_4$",
        r"$\mathcal{C}_5$", r"$\mathcal{C}_6$", r"$\mathcal{C}_7$", r"$\mathcal{C}_8$",
        r"$\mathcal{C}_9$", r"$\mathcal{C}_{10}$", r"$\mathcal{C}_{11}$"]
u_leaves    = np.array([19977, 13782, 223554, 466938, 126875, 1017222, 1602617, 2447704, 2985221, 2000977, 207054])
hol_leaves  = np.array([11819, 11810,  82932, 212539,  73456,  212130,  470887,   98307,  352498,       0, 132679])
vol_leaves  = np.array([ 5149,  6018,      0,      0,      0,       0,       0,       0,       0,       0,  49367])
times_s     = np.array([0.424, 0.391,  4.022, 10.040,  2.886,  26.793,  48.581,  87.182, 108.896, 110.761,  3.081])
tot_leaves  = u_leaves + hol_leaves + vol_leaves

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.8), gridspec_kw={"width_ratios": [1.35, 1.0]})
x = np.arange(len(cids))

ax1.bar(x, u_leaves, width=0.62, label=r"3-facet corner witness $h_{C_{ijk}}(u) \leq 173/100$", color="#1f618d", edgecolor="#1b2631", linewidth=0.5, zorder=3)
ax1.bar(x, hol_leaves, bottom=u_leaves, width=0.62, label=r"Hollowness refutation $|a_i \cdot z| < 1$", color="#d4ac0d", edgecolor="#1b2631", linewidth=0.5, zorder=3)
ax1.bar(x, vol_leaves, bottom=u_leaves + hol_leaves, width=0.62, label=r"Minkowski volume ($m=3$: $\mathrm{vol}(C)>8$ / $\mathrm{vol}(C^*)>8/B^3$)", color="#117a65", edgecolor="#1b2631", linewidth=0.5, zorder=3)
ax1.set_yscale("log")
ax1.set_xticks(x)
ax1.set_xticklabels(cids)
ax1.set_ylabel("Certified Leaf Boxes (log scale)")
ax1.set_title(r"(a) Exact `__int128` Leaf Breakdown (Total: 12.83M Leaves, 0 Fails)")
ax1.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
ax1.legend(loc="upper left", fontsize=7.6, framealpha=0.95)

ax2.bar(x, times_s, width=0.62, color="#2874a6", edgecolor="#1b2631", linewidth=0.6, alpha=0.90, zorder=3)
ax2.set_yscale("log")
ax2.set_xticks(x)
ax2.set_xticklabels(cids)
ax2.set_ylabel("Wall-Clock Time (s, 16 threads, log scale)")
ax2.set_title(r"(b) Zero-Float `__int128` Runtime (Total: 403.0 s = 6m 43s)")
ax2.grid(axis="y", linestyle=":", alpha=0.5, zorder=0)
for idx, t in enumerate(times_s):
    ax2.text(idx, t * 1.18, f"{t:.1f}s" if t >= 1 else f"{t:.2f}s", ha="center", va="bottom", fontsize=7.0, rotation=45)
ax2.set_ylim(0.2, 350)

plt.tight_layout()
plt.savefig("fig2_int128_audit.pdf", bbox_inches="tight")
plt.savefig("fig2_int128_audit.png", dpi=240, bbox_inches="tight")
plt.close()
print("FIGURES GENERATED OK: fig1_beta3_flt3.pdf, fig2_int128_audit.pdf")
