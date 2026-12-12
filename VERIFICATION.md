# Verification Ledger — `ARR-2026-2A2CRNRPDC9WCRDQ` (Version 2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Verification

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies; zero Mathlib).
- **Compiler flags:** `-DwarningAsError=true` on all 6 targets in `lakefile.toml`.
- **Forbidden constructs:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`.
- **Audited headline theorems:** `66` across 5 modular libraries (`HypercubicInvariantTheory`, `LatticeDispersionAnisotropy`, `SymanzikIsotropicStencil`, `RotationalWardAndSymmetryObstructions`, `FiniteLatticeGaussianWard`), audited in `lean/AuditAxioms.lean`.
- **Allowed axioms:** strictly subset of `[propext, Classical.choice, Quot.sound]`.

## 2. AST-Audited Zero-Float Exact Python/SymPy Verification

- **Entrypoint:** `src/verify_zero_float.py` and `tests/test_hypercubic_symanzik.py`.
- **AST guard:** inspects both files via Python's `ast` module and fails on any `float` literal, any `float`/`evalf`/`N`/`nsimplify` call, or any `math`/`cmath`/`numpy`/`scipy`/`mpmath`/`decimal` import.
- **Checks verified:**
  1. Full hyperoctahedral $B_d$ Reynolds averaging in $d = 2$ (order 8), $d = 3$ (order 48), $d = 4$ (order 384) confirming exact invariant ranks 1 (deg 2) and 2 (deg 4), harmonicity $\Delta_p H_4 = 0$, and $L_{01} H_4$ non-annihilation.
  2. Exact SymPy Taylor expansions up to $O(a^8)$ for standard, axial distance-2, and face-diagonal stencils in $d = 2, 3, 4, 5$, verifying Mehrstellen/face-diagonal cancellation, 4D $D_4$ 24-cell isotropy, 4D $O(a^4)$ face-splitting ($1/720$), Symanzik axial positivity, and complete 1-parameter nonnegativity intervals.
  3. Exact enumeration of integer orthogonal groups $|O(2, \mathbb{Z})| = 8 = |B_2|$ and $|O(3, \mathbb{Z})| = 48 = |B_3|$, Pythagorean $R_{3,4,5}$ lattice breaking, rational Lorentz boost overflow above $4d/a^2$, and marginal quartic persistence.
  4. Exact symbolic Gaussian propagator Ward identity, Symanzik cancellation, Cayley $SO(2, \mathbb{Q})$ group law, and 1:1 rational witness match with Lean Theorem 5.11.
- **Output artifact:** `data/verification_summary.json`.
