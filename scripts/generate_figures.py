"""Generate three publication-grade vector PDF figures for ARR-2026-2A2CRNRPDC9WCRDQ v2.

All theorem labels match the manuscript numbering (Sections 2-6) 1:1.
"""

from __future__ import annotations

import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def make_fig1() -> None:
    """Fig 1: Hypercubic anisotropy I_4/||p||^4, H_4 harmonic profile, and O(a^2) dispersion spread."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

    # Panel A: Angular profile in (p0, p1) plane + dimension extremal bars
    theta = np.linspace(0, np.pi / 2, 400)
    i4_2d = np.cos(theta) ** 4 + np.sin(theta) ** 4
    h4_2d = i4_2d - 0.75  # 3/(2+2) = 3/4
    l01_h4 = 4.0 * np.cos(theta) * np.sin(theta) * (np.sin(theta) ** 2 - np.cos(theta) ** 2)

    ax1.plot(np.degrees(theta), i4_2d, color="#1f4e79", lw=2.2, label=r"$I_4(\hat{n})/\|\hat{n}\|_2^4$ ($d=2$)")
    ax1.plot(np.degrees(theta), h4_2d, color="#b22222", lw=2.0, ls="--", label=r"$H_4(\hat{n})/\|\hat{n}\|_2^4$ ($d=2$)")
    ax1.plot(np.degrees(theta), l01_h4, color="#2e7d32", lw=1.8, ls=":", label=r"$L_{01} H_4(\hat{n})$")
    ax1.axhline(1.0, color="#1f4e79", lw=0.8, alpha=0.5)
    ax1.axhline(0.5, color="#1f4e79", lw=0.8, ls="-.", alpha=0.6)
    ax1.scatter([0, 45, 90], [1.0, 0.5, 1.0], color="#1f4e79", s=28, zorder=5)
    # 3-4-5 rational witness at atan(4/3) = 53.13 deg
    ang_345 = math.degrees(math.atan2(4, 3))
    ax1.scatter([ang_345], [337 / 625], color="#d97706", s=45, marker="D", zorder=6,
                label=r"3-4-5 witness $(337/625)$")
    ax1.set_xlabel(r"Azimuthal angle $\theta$ in $(p_0, p_1)$-plane (deg)")
    ax1.set_ylabel("Normalized invariant / Lie derivative")
    ax1.set_title(r"(a) Quartic $B_2$-Invariants & $L_{01}H_4$ (Thms 2.4, 2.5, 5.2)")
    ax1.set_xlim(0, 90)
    ax1.set_ylim(-1.1, 1.15)
    ax1.legend(loc="lower left", framealpha=0.92)

    # Panel B: Sharp extremal bounds vs dimension d = 2, 3, 4, 5, 6
    dims = np.array([2, 3, 4, 5, 6])
    i4_min = 1.0 / dims
    spread_disp = (dims - 1.0) / (12.0 * dims)
    ax2.plot(dims, i4_min, "o-", color="#1f4e79", lw=2.2, ms=6, label=r"Diagonal min $I_4/\|p\|_2^4 = 1/d$")
    ax2.plot(dims, 1.0 - i4_min, "s--", color="#b22222", lw=2.0, ms=6, label=r"Directional spread $(d-1)/d$")
    ax2.plot(dims, 12.0 * spread_disp, "^:", color="#2e7d32", lw=1.6, ms=5, alpha=0.0)  # invisible spacer
    ax2_r = ax2.twinx()
    ax2_r.plot(dims, spread_disp, "D-", color="#2e7d32", lw=2.0, ms=6,
               label=r"$O(a^2)$ dispersion spread $\frac{d-1}{12d}$")
    ax2_r.set_ylabel(r"Relative $O(a^2)$ dispersion spread $\frac{d-1}{12d}$", color="#2e7d32")
    ax2_r.tick_params(axis="y", labelcolor="#2e7d32")
    ax2_r.set_ylim(0.03, 0.08)

    ax2.annotate(r"$d=4: 1/4$", xy=(4, 0.25), xytext=(4.15, 0.16),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79"), fontsize=8.5, color="#1f4e79")
    ax2_r.annotate(r"$d=4: 1/16$", xy=(4, 1 / 16), xytext=(4.15, 0.056),
                   arrowprops=dict(arrowstyle="->", color="#2e7d32"), fontsize=8.5, color="#2e7d32")

    ax2.set_xlabel(r"Lattice dimension $d$")
    ax2.set_ylabel(r"Normalized $I_4$ ratio / spread")
    ax2.set_title(r"(b) Dimension Scaling & 4D Exact Constants (Thms 2.4, 3.3)")
    ax2.set_xticks(dims)
    ax2.set_ylim(0.0, 1.05)
    lines1, labels1 = ax2.get_legend_handles_labels()
    lines2, labels2 = ax2_r.get_legend_handles_labels()
    ax2.legend([lines1[0], lines1[1], lines2[0]], [labels1[0], labels1[1], labels2[0]],
               loc="center right", framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig1_hypercubic_anisotropy_and_h4.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Fig 2: Symanzik O(a^2)-isotropic stencil 1-parameter phase diagram & 4D dispersion error comparison."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

    # Panel A: Non-negative spatial-weight region t <= 0 and d*(1 - t) <= 4
    t_vals = np.linspace(-1.4, 1.2, 400)
    for d, col, ls in [(2, "#1f4e79", "-"), (3, "#2e7d32", "--"), (4, "#b22222", "-."), (5, "#6b21a8", ":")]:
        w1 = (4.0 - d * (1.0 - t_vals)) / 3.0
        ax1.plot(t_vals, w1, color=col, lw=2.0, ls=ls, label=rf"$d={d}$: $w_1(t) = \frac{{4 - {d}(1-t)}}{{3}}$")

    ax1.axhline(0.0, color="black", lw=1.0)
    ax1.axvline(0.0, color="black", lw=1.0, ls="--", alpha=0.7)
    ax1.axvspan(-1.4, 0.0, color="#dbeafe", alpha=0.35, label=r"$c_2(t) = -t/12 \geq 0$ ($t \leq 0$)")
    ax1.scatter([0.0], [0.0], color="#b22222", s=55, zorder=6)
    ax1.annotate(r"Unique 4D $D_4$ ($t=0, w_1=0$)", xy=(0.0, 0.0), xytext=(0.12, -0.55),
                 arrowprops=dict(arrowstyle="->", color="#b22222"), fontsize=8.3, color="#b22222")
    ax1.scatter([1.0], [4 / 3], color="#d97706", s=50, marker="s", zorder=6)
    ax1.annotate(r"Symanzik axial ($t=1, c_2=-1/12$)", xy=(1.0, 4 / 3), xytext=(0.08, 1.45),
                 arrowprops=dict(arrowstyle="->", color="#d97706"), fontsize=8.3, color="#b45309")
    ax1.set_xlabel(r"Affine family parameter $t$")
    ax1.set_ylabel(r"Nearest-neighbor weight $w_1(t)$")
    ax1.set_title(r"(a) 1-Parameter $O(a^2)$-Isotropic Stencil Family (Thm 4.4)")
    ax1.set_xlim(-1.4, 1.2)
    ax1.set_ylim(-1.4, 1.8)
    ax1.legend(loc="lower right", framealpha=0.92, fontsize=7.6)

    # Panel B: 4D relative dispersion error |Delta_a(p)/||p||^2 - 1| vs a*||p|| across rays
    ap = np.linspace(0.05, 1.6, 300)
    # Axis: p = (k, 0, 0, 0), k = ap
    std_ax = (2.0 * (1.0 - np.cos(ap))) / (ap ** 2) - 1.0
    # Body diagonal: p = (k/2, k/2, k/2, k/2)
    std_dg = (2.0 * 4.0 * (1.0 - np.cos(ap / 2.0))) / (ap ** 2) - 1.0
    # D4 pure face-diagonal (w_diag = 1/6) on axis, body diagonal, and 2-face diagonal (k/sqrt(2), k/sqrt(2), 0, 0)
    # ShellDiag(p) = sum_{mu != nu} [2 - cos(p_mu+p_nu) - cos(p_mu-p_nu)]
    def d4_sym(pvec):
        s = 0.0
        for i in range(4):
            for j in range(4):
                if i != j:
                    s += 2.0 - np.cos(pvec[i] + pvec[j]) - np.cos(pvec[i] - pvec[j])
        return (1.0 / 6.0) * s

    d4_ax = d4_sym([ap, 0 * ap, 0 * ap, 0 * ap]) / (ap ** 2) - 1.0
    d4_dg = d4_sym([ap / 2, ap / 2, ap / 2, ap / 2]) / (ap ** 2) - 1.0
    d4_fc = d4_sym([ap / math.sqrt(2), ap / math.sqrt(2), 0 * ap, 0 * ap]) / (ap ** 2) - 1.0
    # Symanzik axial (4/3 Shell1 - 1/12 Shell2) on axis and body diagonal
    sym_ax = ((4.0 / 3.0) * 2.0 * (1.0 - np.cos(ap)) - (1.0 / 12.0) * 2.0 * (1.0 - np.cos(2 * ap))) / (ap ** 2) - 1.0
    sym_dg = ((4.0 / 3.0) * 8.0 * (1.0 - np.cos(ap / 2)) - (1.0 / 12.0) * 8.0 * (1.0 - np.cos(ap))) / (ap ** 2) - 1.0

    ax2.semilogy(ap, np.abs(std_dg - std_ax), color="#1f4e79", lw=2.3,
                 label=r"Std. 8-pt $|\Delta_{\mathrm{diag}}-\Delta_{\mathrm{axis}}|/\rho \sim \frac{1}{16}a^2\rho$")
    ax2.semilogy(ap, np.abs(d4_fc - d4_ax), color="#b22222", lw=2.1, ls="--",
                 label=r"$D_4$ 24-cell $|\Delta_{\mathrm{face}}-\Delta_{\mathrm{axis}}|/\rho \sim \frac{1}{720}a^4\rho^2$")
    ax2.semilogy(ap, np.abs(sym_dg - sym_ax), color="#2e7d32", lw=2.1, ls="-.",
                 label=r"Symanzik axial $|\Delta_{\mathrm{diag}}-\Delta_{\mathrm{axis}}|/\rho \sim \frac{1}{96}a^4\rho^2$")
    ax2.set_xlabel(r"Dimensionless momentum $a \|p\|_2$ in $d=4$")
    ax2.set_ylabel(r"Relative directional anisotropy $|\Delta_1 - \Delta_2|/\|p\|_2^2$")
    ax2.set_title(r"(b) 4D Directional Anisotropy: $O(a^2)$ vs. $O(a^4)$ (Thms 3.3, 4.2, 4.3)")
    ax2.set_xlim(0.05, 1.6)
    ax2.set_ylim(1e-8, 5e-1)
    ax2.legend(loc="lower right", framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig2_symanzik_stencil_phase_diagram.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Fig 3: Gaussian Ward breaking O(a^2) vs marginal quartic persistence O(1) & Lorentz ceiling overflow."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

    # Panel A: Lattice spacing scaling of Gaussian Ward breaking vs marginal quartic anisotropy persistence
    a_vals = np.logspace(-3, -0.3, 200)
    m = 1.0
    # 3-4-5 finite-rotation Gaussian propagator Ward breaking (Theorem 5.3)
    g_e0 = 1.0 / (1.0 - a_vals ** 2 / 12.0 + m ** 2)
    g_rot = 1.0 / (1.0 - (a_vals ** 2 / 12.0) * (337.0 / 625.0) + m ** 2)
    ward_break = np.abs(g_rot - g_e0)
    # Symanzik axial O(a^4) finite-rotation breaking at same p = e0 vs (3/5, 4/5)
    # I_6(e0) = 1, I_6(3/5, 4/5) = (729 + 4096)/15625 = 4825/15625 = 193/625
    gs_e0 = 1.0 / (1.0 - a_vals ** 4 / 90.0 + m ** 2)
    gs_rot = 1.0 / (1.0 - (a_vals ** 4 / 90.0) * (193.0 / 625.0) + m ** 2)
    sym_break = np.abs(gs_rot - gs_e0)
    # Marginal quartic anisotropy persistence (Theorem 6.1): g_cub = 1/10 -> O(1) independent of a!
    quartic_persist = np.full_like(a_vals, 3.0 * 0.1 * (1.0 / 16.0))

    ax1.loglog(a_vals, quartic_persist, color="#b22222", lw=2.3, ls="-",
               label=r"Marginal $g_{\mathrm{cub}}=0.1$ persistence: $O(1)$ (Thm 6.1)")
    ax1.loglog(a_vals, ward_break, color="#1f4e79", lw=2.2, ls="--",
               label=r"Std. Gaussian 3-4-5 Ward breaking: $\Theta(a^2)$ (Thm 5.3)")
    ax1.loglog(a_vals, sym_break, color="#2e7d32", lw=2.1, ls="-.",
               label=r"Symanzik Gaussian 3-4-5 breaking: $\Theta(a^4)$ (Thm 5.1)")
    ax1.set_xlabel(r"Lattice spacing $a$")
    ax1.set_ylabel(r"Rotational symmetry breaking magnitude")
    ax1.set_title(r"(a) Scaling Dichotomy: $O(1)$ vs. $O(a^2)$ vs. $O(a^4)$")
    ax1.set_xlim(1e-3, 0.5)
    ax1.set_ylim(1e-16, 1e0)
    ax1.legend(loc="lower right", framealpha=0.92, fontsize=7.6)

    # Panel B: Relativistic mass-shell hyperboloid vs fixed-a lattice spectral ceiling 4d/a^2 (Theorem 6.3)
    u_vals = np.linspace(1.0, 12.0, 300)
    m_mass = 1.0
    p_prime = ((u_vals ** 2 - 1.0) / (2.0 * u_vals)) * m_mass
    e_sq = m_mass ** 2 + p_prime ** 2
    p_sq = p_prime ** 2

    a_fixed = 0.8
    ceil_4d = 4.0 * 4.0 / (a_fixed ** 2)  # 16 / 0.64 = 25

    ax2.plot(u_vals, p_sq, color="#1f4e79", lw=2.3, label=r"Boosted momentum squared $p'(u)^2 = \left(\frac{u^2-1}{2u}m\right)^2$")
    ax2.axhline(ceil_4d, color="#b22222", lw=2.0, ls="--",
                label=rf"4D lattice ceiling $4d/a^2 = {ceil_4d:.0f}$ ($a=0.8$)")
    u_cross = (math.sqrt(ceil_4d) + math.sqrt(ceil_4d + 1.0))
    ax2.axvspan(u_cross, 12.0, color="#fee2e2", alpha=0.45, label="Forbidden overflow ($p'^2 > 4d/a^2$)")
    ax2.scatter([u_cross], [ceil_4d], color="#b22222", s=45, zorder=6)
    ax2.set_xlabel(r"Rational Lorentz boost parameter $u > 1$ ($\gamma = \frac{u^2+1}{2u}$)")
    ax2.set_ylabel(r"Momentum squared $p'^2$")
    ax2.set_title(r"(b) Lorentz Boost Overflow vs. Lattice Ceiling (Thm 6.3)")
    ax2.set_xlim(1.0, 12.0)
    ax2.set_ylim(0.0, 40.0)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=7.6)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_gaussian_ward_and_obstructions.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", OUT_DIR)
