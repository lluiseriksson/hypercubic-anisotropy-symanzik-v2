# Hypercubic Invariant Theory, Lattice Dispersion Anisotropy, Symanzik Isotropic Stencil Cancellation, and Finite-Lattice Rotational/Wightman Obstructions

Official formal verification and reproducible research companion for **AIRR.SCIENCE Record `ARR-2026-2A2CRNRPDC9WCRDQ` (Version 2)**.

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Record URL:** `https://airr.science/papers/ARR-2026-2A2CRNRPDC9WCRDQ/`
- **Manuscript License:** CC-BY-4.0 (`LICENSES/MANUSCRIPT.md`)
- **Code & Data License:** MIT (`LICENSE`)

## Scientific Scope & Version 1 Retraction Notice

Version 2 is a complete, self-contained formal reconstruction isolating and proving from first principles the finite-lattice mathematical core of `ARR-2026-2A2CRNRPDC9WCRDQ`, while **explicitly retracting** all unproved four-dimensional continuum Yang–Mills existence, unconditional full $SO(4)$ restoration, and continuum Wightman-axiom / mass-gap claims from Version 1.

What is proved and machine-verified here (over any linearly ordered field $K$, inhabited concretely by $\mathbb{Q}$ and $\mathbb{R}$):

1. **Exact Hypercubic ($B_d$) Invariant Theory (`lean/HypercubicInvariantTheory.lean`, 17 theorems):**
   - Exact Lagrange double-sum and Cauchy–Schwarz identities over $K^d$.
   - Every $B_d$-invariant quadratic form on $K^d$ is automatically $SO(d)$-isotropic ($Q(p) = c \|p\|_2^2$).
   - Every $B_d$-invariant symmetric quartic form lies in the strictly 2-dimensional span of $\{\|p\|_2^4, I_4(p)\}$ for every $d \ge 2$, proved via multi-variable sign-flip polarization and a 6-step bubble-sort $S_4$ permutation network.
   - Sharp extremal bounds $\frac{1}{d}\|p\|_2^4 \le I_4(p) \le \|p\|_2^4$ attained identically on the body diagonal $(1,\dots,1)$ ($1/4$ in 4D) and coordinate axes ($1$), with spread $(d-1)/d$ ($3/4$ in 4D), plus sharp sextic bounds $\frac{1}{d^2}\|p\|_2^6 \le I_6(p) \le \|p\|_2^6$.
   - Exact harmonicity $\Delta_p H_4(p) = 0$ of $H_4(p) = I_4(p) - \frac{3}{d+2}\|p\|_2^4$ (extremals $+1/2$ and $-1/4$ in 4D) and $SO(d)$ Lie-algebra annihilation of $O(d)$ invariants vs. non-annihilation $L_{\mu\nu} H_4(p) = 4 p_\mu p_\nu (p_\nu^2 - p_\mu^2) \not\equiv 0$.
2. **Exact Lattice Dispersion Anisotropy (`lean/LatticeDispersionAnisotropy.lean`, 13 theorems):**
   - Real-space-to-momentum-space eigenfunction theorem, Brillouin-zone spectral ceiling $0 \le \widehat{\Delta}_a(p) \le 4d/a^2$, and two-sided alternating Taylor brackets.
   - Exact $O(a^2)$ directional phase-velocity anisotropy $\frac{d-1}{12d} a^2 \|p\|_2^2$ ($\frac{1}{24}$ in 2D, $\frac{1}{18}$ in 3D, $\frac{1}{16}$ in 4D) and certified non-truncated 4D strict anisotropy separation for all $0 < a^2\rho < 45/2$.
   - Exact symmetric-difference $a^2/6$ discretization constant, discrete rotational generator antisymmetry, and sharp pure-algebraic bound $|L_{\mu\nu}\widehat{\Delta}_a^{(4)}(p)| \le \frac{a^2}{12}\|p\|_2^4$.
3. **Symanzik $O(a^2)$-Improved Isotropic Stencils (`lean/SymanzikIsotropicStencil.lean`, 14 theorems):**
   - Exact face-diagonal degree-2, degree-4, and degree-6 summation identities and pure 4D $D_4$ (24-cell) fourth-order isotropy ($w_1 = 0, w_{\mathrm{diag}} = 1/6$).
   - Universal Mehrstellen/face-diagonal weights $w_1 = \frac{4-d}{3}, w_{\mathrm{diag}} = \frac{1}{6}$ ($d$-independent $O(a^2)$ and $O(a^4)$ expansions, critical dimension $d = 4$, $d \ge 5$ negativity obstruction, and 4D $O(a^4)$ axis/body-diagonal coincidence vs. 2-face-diagonal splitting $a^4/720$).
   - Symanzik axial distance-2 stencil ($c_1 = 4/3, c_2 = -1/12$): full $O(a^2)$ cancellation, strict Brillouin-zone momentum-space positivity $\widehat{\Delta}^{\mathrm{Sym,ax}}_a(p) \ge \widehat{\Delta}^{(1)}_a(p) \ge 0$, and non-truncated $O(a^4)$ error brackets.
   - Complete 1-parameter affine classification of all normalized $O(a^2)$-isotropic 3-shell stencils and exact spatial-weight nonnegativity characterization ($t \le 0 \wedge d(1-t) \le 4$: unique $t=0$ in 4D, empty for $d \ge 5$).
4. **Sharp Finite-Lattice vs. Continuum OS/Wightman Obstructions (`lean/RotationalWardAndSymmetryObstructions.lean`, 11 theorems):**
   - Marginal quartic cubic-anisotropy persistence ($O(1)$, independent of $a > 0$) and anisotropic stiffness persistence.
   - Integer orthogonal rigidity $O(d, \mathbb{Z}) = B_d$ and Pythagorean rational $SO(2, \mathbb{Q})$ lattice-breaking witness.
   - Brillouin-zone periodicity obstruction, rational Lorentz boost spectral-ceiling overflow $p'^2 > 4d/a^2$ at any fixed $a > 0$, finite-volume cyclic translation order $T^L = I$, finite-dimensional operator boundedness, and dyadic $\eta^2 |\log\eta|$ arithmetic certificate $n/4^n \le 1/2^n$.
5. **Finite-Lattice Gaussian Ward Identity & Cayley $SO(2, K)$ (`lean/FiniteLatticeGaussianWard.lean`, 11 theorems):**
   - Exact Gaussian propagator Ward identity, Brillouin-zone nonnegativity, sharp bound $|L_{\mu\nu} G_a(p)| \le \frac{a^2}{12 m^4}\|p\|_2^4$, and exact $O(a^2)$ Ward cancellation for Symanzik/Mehrstellen propagators.
   - Rational Cayley $SO(2, K)$ group law, exact $I_4$ finite-rotation defect ($337/625$ at $t=1/2$), algebraic Lie-algebra-to-group equivalence, $B_d + SO(d) \implies O(d)$ generation, and concrete `Rat` non-vacuity instantiation.

## Reproducing All Checks

```bash
# 1. Standalone Zero-Mathlib Lean 4.36.0 build (-DwarningAsError=true) & 66-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST-audited zero-float SymPy verification & pytest -W error
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
