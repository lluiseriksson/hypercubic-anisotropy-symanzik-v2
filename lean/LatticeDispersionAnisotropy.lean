/-
  LatticeDispersionAnisotropy.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 2 (Part A):
  - Real-space-to-momentum-space eigenfunction theorem for the 2d-point hypercubic Laplacian
  - Exact nonnegativity and Brillouin-zone spectral ceiling 0 <= Delta_a(p) <= 4d/a^2
  - Exact B_d invariance and two-sided Taylor-bracket expansion with O(a^4) remainder R_6(a, p)
  - Exact O(a^2) directional phase-velocity anisotropy (d-1)/(12d) * a^2 ||p||^2 (1/24, 1/18, 1/16 in d=2,3,4)
  - Certified non-truncated strict anisotropy separation in 4D for all 0 < a^2 rho < 45/2 (entire BZ)
  - Symmetric-difference plane-wave symbol and exact a^2/6 error constant (v1 Appendix B)
  - Discrete rotational generator antisymmetry and exact O(a^2) Lie-algebra breaking bound
-/
import HypercubicInvariantTheory

namespace HypercubicSymanzik

open Lean.Grind

section LatticeDispersion

variable {K : Type} [OrderedField K]

/-- Algebraic angle-addition cosine/sine pair over K (abstracts real cos, sin with zero axioms). -/
structure AnglePair (K : Type) [Field K] where
  c : K → K
  s : K → K
  c_zero : c 0 = 1
  s_zero : s 0 = 0
  c_neg : ∀ x, c (-x) = c x
  s_neg : ∀ x, s (-x) = -s x
  c_add : ∀ x y, c (x + y) = c x * c y - s x * s y
  s_add : ∀ x y, s (x + y) = s x * c y + c x * s y
  pythag : ∀ x, c x * c x + s x * s x = 1

/-- Universal alternating Taylor-bracket envelope for (cos, sin) over an ordered field K. -/
structure CosineBracket (K : Type) [Field K] [LE K] extends AnglePair K where
  cos_lo4 : ∀ x : K,
    x * x - (x * x * x * x) / 12 ≤ (2 : K) * (1 - c x)
  cos_hi6 : ∀ x : K,
    (2 : K) * (1 - c x) ≤ x * x - (x * x * x * x) / 12 + (x * x * x * x * x * x) / 360
  cos_lo8 : ∀ x : K,
    x * x - (x * x * x * x) / 12 + (x * x * x * x * x * x) / 360 -
      (x * x * x * x * x * x * x * x) / 20160 ≤ (2 : K) * (1 - c x)
  sin_nonneg_bracket : ∀ x : K, (0 : K) ≤ x →
    x - (x * x * x) / 6 ≤ s x ∧ s x ≤ x - (x * x * x) / 6 + (x * x * x * x * x) / 120

/-- Dot product on K^d. -/
def dotK {d : Nat} (p x : Fin d → K) : K :=
  finSum (fun μ => p μ * x μ)

/-- Shift of lattice coordinate x by s along direction mu. -/
def shiftCoord {d : Nat} (x : Fin d → K) (μ : Fin d) (s : K) : Fin d → K :=
  fun ν => if ν = μ then x ν + s else x ν

/-- Real-space 2d-point standard hypercubic lattice Laplacian at spacing a. -/
def discreteLaplacian {d : Nat} (a : K) (ψ : (Fin d → K) → K) (x : Fin d → K) : K :=
  ((1 : K) / (a * a)) *
    finSum (fun μ => (2 : K) * ψ x - ψ (shiftCoord x μ a) - ψ (shiftCoord x μ (-a)))

/-- Momentum-space symbol of the standard 2d-point hypercubic lattice Laplacian. -/
def laplSymbol {d : Nat} (ap : AnglePair K) (a : K) (p : Fin d → K) : K :=
  ((2 : K) / (a * a)) * finSum (fun μ => (1 : K) - ap.c (a * p μ))

/-- Truncated O(a^2) dispersion symbol ||p||_2^2 - (a^2/12) I_4(p). -/
def disp4 {d : Nat} (a : K) (p : Fin d → K) : K :=
  norm2Sq p - (a * a / 12) * invI4 p

/-- Remainder R_6(a, p) = laplSymbol(a, p) - disp4(a, p). -/
def dispRemainder6 {d : Nat} (ap : AnglePair K) (a : K) (p : Fin d → K) : K :=
  laplSymbol ap a p - disp4 a p

/-- Real-space symmetric difference operator D_mu^s at spacing a. -/
def symDiff {d : Nat} (a : K) (μ : Fin d) (ψ : (Fin d → K) → K) (x : Fin d → K) : K :=
  (ψ (shiftCoord x μ a) - ψ (shiftCoord x μ (-a))) / ((2 : K) * a)

/-- Discrete real-space rotational generator L_{mu nu}^{(a)} = x_mu D_nu^s - x_nu D_mu^s. -/
def discreteRotGen {d : Nat} (a : K) (μ ν : Fin d) (ψ : (Fin d → K) → K) (x : Fin d → K) : K :=
  x μ * symDiff a ν ψ x - x ν * symDiff a μ ψ x

theorem dotK_shiftCoord {d : Nat} (p x : Fin d → K) (μ : Fin d) (s : K) :
    dotK p (shiftCoord x μ s) = dotK p x + s * p μ := by
  unfold dotK shiftCoord
  have hrew : ∀ ν : Fin d, p ν * (if ν = μ then x ν + s else x ν) =
      p ν * x ν + (if ν = μ then s * p μ else 0) := by
    intro ν
    by_cases h : ν = μ
    · subst h; simp; grind
    · simp [h]; grind
  rw [finSum_congr hrew, finSum_add, finSum_single μ _]

/-- Theorem 2.1: Real-space-to-momentum-space eigenfunction theorem for the 2d-point Laplacian. -/
theorem discrete_laplacian_plane_wave_eigenvalue {d : Nat} (ap : AnglePair K) (a : K)
    (p x : Fin d → K) :
    discreteLaplacian a (fun y => ap.c (dotK p y)) x =
      laplSymbol ap a p * ap.c (dotK p x) := by
  unfold discreteLaplacian laplSymbol
  have hterm : ∀ μ : Fin d,
      (2 : K) * ap.c (dotK p x) - ap.c (dotK p (shiftCoord x μ a)) -
        ap.c (dotK p (shiftCoord x μ (-a))) =
      ((2 : K) * ((1 : K) - ap.c (a * p μ))) * ap.c (dotK p x) := by
    intro μ
    rw [dotK_shiftCoord p x μ a, dotK_shiftCoord p x μ (-a)]
    have hneg : (-a) * p μ = -(a * p μ) := by grind
    rw [hneg, ap.c_add, ap.c_add, ap.c_neg, ap.s_neg]
    grind
  rw [finSum_congr hterm, finSum_mul_const, finSum_const_mul]
  grind

/-- Lemma: From c(x)^2 + s(x)^2 = 1, every cosine value satisfies -1 <= c(x) <= 1. -/
theorem anglePair_c_bounds (ap : AnglePair K) (x : K) :
    -(1 : K) ≤ ap.c x ∧ ap.c x ≤ (1 : K) := by
  have hp := ap.pythag x
  have hs : (0 : K) ≤ ap.s x * ap.s x := sq_nonneg (ap.s x)
  have hcsq : ap.c x * ap.c x ≤ (1 : K) * (1 : K) := by grind
  have habs := absK_le_of_sq_le (x := ap.c x) (b := 1) (by have := OrderedRing.zero_lt_one (R := K); grind) hcsq
  cases Std.IsLinearOrder.le_total (0 : K) (ap.c x) with
  | inl h =>
    rw [absK_of_nonneg h] at habs
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    constructor <;> grind
  | inr h =>
    rw [absK_of_nonpos h] at habs
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    constructor <;> grind

/-- Theorem 2.2: Exact nonnegativity and Brillouin-zone spectral ceiling 0 <= Delta_a(p) <= 4d/a^2. -/
theorem lattice_laplacian_nonneg_and_ceiling {d : Nat} (ap : AnglePair K) {a : K} (ha : (0 : K) < a)
    (p : Fin d → K) :
    (0 : K) ≤ laplSymbol ap a p ∧ laplSymbol ap a p ≤ ((4 : K) * natK d) / (a * a) := by
  unfold laplSymbol
  have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2pos : (0 : K) < (2 : K) / (a * a) := by
    have hinv := inv_pos ha2
    have hdiv : (2 : K) / (a * a) = (2 : K) * (a * a)⁻¹ := Field.div_eq_mul_inv _ _
    rw [hdiv]; exact mul_pos_pos (by grind) hinv
  constructor
  · apply OrderedRing.mul_nonneg (by grind)
    apply finSum_nonneg; intro μ
    have hb := (anglePair_c_bounds ap (a * p μ)).2
    grind
  · have hsum : finSum (fun μ : Fin d => (1 : K) - ap.c (a * p μ)) ≤ natK d * (2 : K) := by
      rw [← finSum_const]
      apply finSum_le_finSum; intro μ
      have hb := (anglePair_c_bounds ap (a * p μ)).1
      grind
    have hmul := mul_nonneg_le_left (by grind : (0 : K) ≤ (2 : K) / (a * a)) hsum
    have hrhs : ((2 : K) / (a * a)) * (natK d * (2 : K)) = ((4 : K) * natK d) / (a * a) := by
      have ha2ne : a * a ≠ 0 := by grind
      grind
    rw [hrhs] at hmul; exact hmul

/-- Theorem 2.3: Standard hypercubic lattice Laplacian symbol is strictly B_d-invariant. -/
theorem lattice_laplacian_bd_invariant {d : Nat} (ap : AnglePair K) (a : K) :
    IsBdInvariant (laplSymbol ap a (d := d)) := by
  constructor
  · intro i p; unfold laplSymbol signFlip
    congr 1; apply finSum_congr; intro μ
    by_cases h : μ = i
    · simp only [h, ite_true]
      have : a * -p i = -(a * p i) := by grind
      rw [this, ap.c_neg]
    · simp [h]
  · intro i j p; unfold laplSymbol coordSwap
    congr 1; exact finSum_swapIdx i j (fun μ => (1 : K) - ap.c (a * p μ))

/-- Theorem 2.4: Exact two-sided Taylor-bracket expansion of Delta_a(p) with explicit O(a^4) remainder. -/
theorem lattice_laplacian_taylor_bracket {d : Nat} (cb : CosineBracket K) {a : K} (ha : (0 : K) < a)
    (p : Fin d → K) :
    disp4 a p ≤ laplSymbol cb.toAnglePair a p ∧
    laplSymbol cb.toAnglePair a p ≤ disp4 a p + (a * a * a * a / 360) * invI6 p ∧
    (0 : K) ≤ dispRemainder6 cb.toAnglePair a p ∧
    dispRemainder6 cb.toAnglePair a p ≤ (a * a * a * a / 360) * norm2Pow6 p := by
  have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
  have ha2ne : a * a ≠ 0 := by grind
  have hinv_nn : (0 : K) ≤ (1 : K) / (a * a) := div_nonneg_of_pos (by have := OrderedRing.zero_lt_one (R := K); grind) ha2
  have hrew : laplSymbol cb.toAnglePair a p =
      ((1 : K) / (a * a)) * finSum (fun μ => (2 : K) * (1 - cb.c (a * p μ))) := by
    unfold laplSymbol
    rw [finSum_const_mul]; grind
  have hlo_sum : finSum (fun μ => (a * p μ) * (a * p μ) - ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12) ≤
      finSum (fun μ => (2 : K) * (1 - cb.c (a * p μ))) :=
    finSum_le_finSum (fun μ => cb.cos_lo4 (a * p μ))
  have hhi_sum : finSum (fun μ => (2 : K) * (1 - cb.c (a * p μ))) ≤
      finSum (fun μ => (a * p μ) * (a * p μ) - ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12 +
        ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 360) :=
    finSum_le_finSum (fun μ => cb.cos_hi6 (a * p μ))
  have hlo_id : ((1 : K) / (a * a)) *
      finSum (fun μ => (a * p μ) * (a * p μ) - ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12) =
      disp4 a p := by
    rw [finSum_sub]
    have h1 : finSum (fun μ => (a * p μ) * (a * p μ)) = (a * a) * norm2Sq p := by
      unfold norm2Sq; rw [← finSum_const_mul]; apply finSum_congr; intro μ; grind
    have h2 : finSum (fun μ => ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12) =
        ((a * a * a * a) / 12) * invI4 p := by
      unfold invI4; rw [← finSum_const_mul]; apply finSum_congr; intro μ; grind
    rw [h1, h2]; unfold disp4; grind
  have hhi_id : ((1 : K) / (a * a)) *
      finSum (fun μ => (a * p μ) * (a * p μ) - ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12 +
        ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 360) =
      disp4 a p + (a * a * a * a / 360) * invI6 p := by
    rw [finSum_add]
    have hadd : ((1 : K) / (a * a)) * (finSum (fun μ => (a * p μ) * (a * p μ) -
        ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12) +
        finSum (fun μ => ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 360)) =
      ((1 : K) / (a * a)) * finSum (fun μ => (a * p μ) * (a * p μ) -
        ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 12) +
      ((1 : K) / (a * a)) * finSum (fun μ => ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) *
        (a * p μ) * (a * p μ)) / 360) := by grind
    have h2 : finSum (fun μ => ((a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ)) / 360) =
        ((a * a * a * a * a * a) / 360) * invI6 p := by
      unfold invI6; rw [← finSum_const_mul]; apply finSum_congr; intro μ; grind
    rw [hadd, hlo_id, h2]; grind
  have hlo := mul_nonneg_le_left hinv_nn hlo_sum
  have hhi := mul_nonneg_le_left hinv_nn hhi_sum
  rw [hlo_id, ← hrew] at hlo
  rw [← hrew, hhi_id] at hhi
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have ha4_nn : (0 : K) ≤ a * a * a * a / 360 := by
    have ha4 : (0 : K) ≤ (a * a) * (a * a) := OrderedRing.mul_nonneg (sq_nonneg a) (sq_nonneg a)
    have hrew4 : a * a * a * a = (a * a) * (a * a) := by grind
    rw [hrew4]
    exact div_nonneg_of_pos ha4 (by grind)
  have hi6_le := mul_nonneg_le_left ha4_nn (invI6_sharp_bounds p).1
  refine ⟨hlo, hhi, ?_, ?_⟩
  · unfold dispRemainder6; grind
  · unfold dispRemainder6; grind

/-- Theorem 2.5: Exact sharp directional envelope of the O(a^2) dispersion symbol disp4. -/
theorem disp4_sharp_directional_envelope {d : Nat} (hd : 0 < d) (a : K) (p : Fin d → K) :
    norm2Sq p - (a * a / 12) * norm2Pow4 p ≤ disp4 a p ∧
    disp4 a p ≤ norm2Sq p - (a * a / ((12 : K) * natK d)) * norm2Pow4 p := by
  have hd_pos : (0 : K) < natK d := natK_pos hd
  have h12 : (0 : K) < (12 : K) := by
    have : natK (K := K) 12 = 12 := by simp [natK]; grind
    rw [← this]; exact natK_pos (by decide)
  have hc_nn : (0 : K) ≤ a * a / 12 := div_nonneg_of_pos (sq_nonneg a) h12
  have hhi := mul_nonneg_le_left hc_nn (invI4_sharp_upper_bound p).2
  have hlo_raw := (invI4_sharp_lower_bound p).2
  have hlo_div : norm2Pow4 p / natK d ≤ invI4 p := by
    have h1 := div_le_div_right_pos hlo_raw hd_pos
    have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
    grind
  have hlo := mul_nonneg_le_left hc_nn hlo_div
  have hcoef : (a * a / 12) * (norm2Pow4 p / natK d) = (a * a / ((12 : K) * natK d)) * norm2Pow4 p := by
    have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
    grind
  unfold disp4
  rw [hcoef] at hlo
  constructor <;> grind

/-- Theorem 2.6: Exact directional phase-velocity anisotropy spread = ((d-1)/(12d)) * a^2 * rho. -/
theorem disp4_exact_anisotropy_spread (d : Nat) (hd : 0 < d) (a r : K) (hr : r ≠ 0) :
    let pDiag : Fin d → K := fun _ => r
    let ρ : K := norm2Sq pDiag
    disp4 a pDiag / ρ - (ρ - (a * a / 12) * (ρ * ρ)) / ρ =
      ((natK d - 1) / ((12 : K) * natK d)) * a * a * ρ := by
  intro pDiag ρ
  have hρ : ρ = natK d * (r * r) := by
    dsimp only [ρ, pDiag]; unfold norm2Sq; rw [finSum_const]
  have hi4 : invI4 pDiag = natK d * ((r * r) * (r * r)) := by
    dsimp only [pDiag]; unfold invI4; rw [finSum_const]
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
  have hρ_ne : ρ ≠ 0 := by
    rw [hρ]
    intro h0
    have hr2 : r * r ≠ 0 := by
      intro h; have : r * r = 0 := h; grind
    have : natK (K := K) d = 0 := by
      have := congrArg (fun z => z * (r * r)⁻¹) h0; grind
    exact hd_ne this
  unfold disp4
  rw [hi4]
  have hρ' : norm2Sq pDiag = ρ := rfl
  rw [hρ']
  -- Now purely rational field algebra in (ρ, natK d, r, a)
  have hrel : natK d * ((r * r) * (r * r)) = ρ * ρ / natK d := by
    rw [hρ]; grind
  rw [hrel]; grind

/-- Theorem 2.7: Explicit 2D, 3D, and 4D phase-velocity anisotropy constants: 1/24, 1/18, and 1/16,
    plus square-root-free 4D equal-norm witness (2r,0,0,0) vs (r,r,r,r). -/
theorem disp4_anisotropy_dimensions_2_3_4 (a r : K) :
    ((natK (K := K) 2 - 1) / ((12 : K) * natK 2) = (1 : K) / 24) ∧
    ((natK (K := K) 3 - 1) / ((12 : K) * natK 3) = (1 : K) / 18) ∧
    ((natK (K := K) 4 - 1) / ((12 : K) * natK 4) = (1 : K) / 16) ∧
    (let pAxis : Fin 4 → K := fun μ => if μ = (0 : Fin 4) then (2 : K) * r else 0
     let pDiag : Fin 4 → K := fun _ => r
     norm2Sq pAxis = norm2Sq pDiag ∧
     disp4 a pDiag - disp4 a pAxis = ((1 : K) / 16) * a * a * (norm2Sq pDiag * norm2Sq pDiag)) := by
  have h2 : natK (K := K) 2 = 2 := by simp [natK]; grind
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
  refine ⟨by rw [h2]; grind, by rw [h3]; grind, by rw [h4]; grind, ?_⟩
  intro pAxis pDiag
  have hn_ax : norm2Sq pAxis = (4 : K) * (r * r) := by
    dsimp only [pAxis]; unfold norm2Sq
    simp only [finSum]; grind
  have hn_dg : norm2Sq pDiag = (4 : K) * (r * r) := by
    dsimp only [pDiag]; unfold norm2Sq
    simp only [finSum]; grind
  have hi_ax : invI4 pAxis = (16 : K) * (r * r * r * r) := by
    dsimp only [pAxis]; unfold invI4
    simp only [finSum]; grind
  have hi_dg : invI4 pDiag = (4 : K) * (r * r * r * r) := by
    dsimp only [pDiag]; unfold invI4
    simp only [finSum]; grind
  refine ⟨by rw [hn_ax, hn_dg], ?_⟩
  unfold disp4; rw [hn_ax, hn_dg, hi_ax, hi_dg]; grind

/-- Theorem 2.8: Certified non-truncated strict anisotropy separation in 4D for all 0 < a^2 rho < 45/2
    (covering the entire 4D Brillouin zone for equal-norm axis vs. diagonal rays). -/
theorem nonlinear_dispersion_strict_anisotropy_4d (cb : CosineBracket K) {a r : K}
    (ha : (0 : K) < a) (hr : r ≠ 0)
    (hsmall : a * a * ((4 : K) * (r * r)) < (45 : K) / 2) :
    let pAxis : Fin 4 → K := fun μ => if μ = (0 : Fin 4) then (2 : K) * r else 0
    let pDiag : Fin 4 → K := fun _ => r
    let ρ : K := norm2Sq pDiag
    ((1 : K) / 16) * a * a * (ρ * ρ) - ((1 : K) / 360) * (a * a * a * a) * (ρ * ρ * ρ) ≤
      laplSymbol cb.toAnglePair a pDiag - laplSymbol cb.toAnglePair a pAxis ∧
    laplSymbol cb.toAnglePair a pAxis < laplSymbol cb.toAnglePair a pDiag := by
  intro pAxis pDiag ρ
  have htb_dg := lattice_laplacian_taylor_bracket cb ha pDiag
  have htb_ax := lattice_laplacian_taylor_bracket cb ha pAxis
  have h4d := (disp4_anisotropy_dimensions_2_3_4 a r).2.2.2
  have hρ : ρ = (4 : K) * (r * r) := by
    dsimp only [ρ, pDiag]; unfold norm2Sq
    simp only [finSum]; grind
  have hi6_ax : invI6 pAxis = ρ * ρ * ρ := by
    dsimp only [pAxis]; unfold invI6
    simp only [finSum]; rw [hρ]; grind
  have hdiff_disp : disp4 a pDiag - disp4 a pAxis = ((1 : K) / 16) * a * a * (ρ * ρ) := h4d.2
  have hbound : ((1 : K) / 16) * a * a * (ρ * ρ) - ((1 : K) / 360) * (a * a * a * a) * (ρ * ρ * ρ) ≤
      laplSymbol cb.toAnglePair a pDiag - laplSymbol cb.toAnglePair a pAxis := by
    have h1 := htb_dg.1
    have h2 := htb_ax.2.1
    rw [hi6_ax] at h2
    grind
  refine ⟨hbound, ?_⟩
  have hr2_pos : (0 : K) < r * r := by
    cases Std.IsLinearOrder.le_total (0 : K) r with
    | inl h => exact mul_pos_pos (by grind) (by grind)
    | inr h =>
      have hneg : (0 : K) < -r := by grind
      have := mul_pos_pos hneg hneg; grind
  have hρ_pos : (0 : K) < ρ := by
    rw [hρ]
    have h4 : (0 : K) < (4 : K) := by
      have : natK (K := K) 4 = 4 := by simp [natK]; grind
      rw [← this]; exact natK_pos (by decide)
    exact mul_pos_pos h4 hr2_pos
  have ha2_pos : (0 : K) < a * a := mul_pos_pos ha ha
  have hfac_pos : (0 : K) < a * a * (ρ * ρ) := mul_pos_pos ha2_pos (mul_pos_pos hρ_pos hρ_pos)
  have hgap_pos : (0 : K) < (1 : K) / 16 - ((1 : K) / 360) * (a * a * ρ) := by
    rw [hρ]; grind
  have hstrict : (0 : K) < ((1 : K) / 16 - ((1 : K) / 360) * (a * a * ρ)) * (a * a * (ρ * ρ)) :=
    mul_pos_pos hgap_pos hfac_pos
  have hrew : ((1 : K) / 16 - ((1 : K) / 360) * (a * a * ρ)) * (a * a * (ρ * ρ)) =
      ((1 : K) / 16) * a * a * (ρ * ρ) - ((1 : K) / 360) * (a * a * a * a) * (ρ * ρ * ρ) := by grind
  rw [hrew] at hstrict
  grind

/-- Theorem 2.9: Symmetric difference plane-wave symbol and exact a^2/6 discretization error constant
    (mechanizing v1 Appendix B). -/
theorem symmetric_difference_plane_wave_and_a2_over_6 {d : Nat} (cb : CosineBracket K)
    {a : K} (ha : (0 : K) < a) (μ : Fin d) (p x : Fin d → K) (hp : (0 : K) ≤ p μ) :
    symDiff a μ (fun y => cb.s (dotK p y)) x = (cb.s (a * p μ) / a) * cb.c (dotK p x) ∧
    -(a * a / 6) * (p μ * p μ * p μ) ≤ cb.s (a * p μ) / a - p μ ∧
    cb.s (a * p μ) / a - p μ ≤ -(a * a / 6) * (p μ * p μ * p μ) +
      (a * a * a * a / 120) * (p μ * p μ * p μ * p μ * p μ) := by
  have ha_ne : a ≠ 0 := by grind
  have hwave : symDiff a μ (fun y => cb.s (dotK p y)) x = (cb.s (a * p μ) / a) * cb.c (dotK p x) := by
    unfold symDiff; dsimp only []
    rw [dotK_shiftCoord p x μ a, dotK_shiftCoord p x μ (-a)]
    have hneg : (-a) * p μ = -(a * p μ) := by grind
    rw [hneg, cb.s_add, cb.s_add, cb.c_neg, cb.s_neg]
    grind
  have hbr := cb.sin_nonneg_bracket (a * p μ) (OrderedRing.mul_nonneg (by grind) hp)
  have hlo := div_le_div_right_pos hbr.1 ha
  have hhi := div_le_div_right_pos hbr.2 ha
  refine ⟨hwave, ?_, ?_⟩
  · have h1 : (a * p μ - (a * p μ) * (a * p μ) * (a * p μ) / 6) / a =
        p μ - (a * a / 6) * (p μ * p μ * p μ) := by grind
    rw [h1] at hlo; grind
  · have h2 : (a * p μ - (a * p μ) * (a * p μ) * (a * p μ) / 6 +
        (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) * (a * p μ) / 120) / a =
        p μ - (a * a / 6) * (p μ * p μ * p μ) +
          (a * a * a * a / 120) * (p μ * p μ * p μ * p μ * p μ) := by grind
    rw [h2] at hhi; grind

/-- Theorem 2.10: Discrete rotational generator antisymmetry and diagonal vanishing. -/
theorem discrete_rotational_generator_antisymmetry {d : Nat} (a : K) (μ ν : Fin d)
    (ψ : (Fin d → K) → K) (x : Fin d → K) :
    discreteRotGen a μ ν ψ x = -discreteRotGen a ν μ ψ x ∧
    discreteRotGen a μ μ ψ x = 0 := by
  unfold discreteRotGen
  constructor <;> grind

/-- Gradient of the O(a^2) dispersion symbol disp4. -/
def gradDisp4 {d : Nat} (a : K) (p : Fin d → K) (μ : Fin d) : K :=
  gradNorm2Sq p μ - (a * a / 12) * gradInvI4 p μ

/-- Theorem 2.11: Exact SO(d) Lie-algebra rotational variation of disp4 equals -(a^2/12) L_{mu nu} H_4. -/
theorem disp4_rotational_variation_exact {d : Nat} (a : K) (μ ν : Fin d) (p : Fin d → K) :
    rotGen μ ν (gradDisp4 a) p = -(a * a / 3) * p μ * p ν * (p ν * p ν - p μ * p μ) ∧
    rotGen μ ν (gradDisp4 a) p = -(a * a / 12) * rotGen μ ν (gradHarmH4 d) p := by
  unfold rotGen gradDisp4 gradHarmH4 gradNorm2Sq gradNorm2Pow4 gradInvI4
  constructor <;> grind

/-- Theorem 2.12: Pure-algebraic sharp bound |x y (y^2 - x^2)| <= (1/4)(x^2 + y^2)^2 and
    |L_{mu nu} disp4(a, p)| <= (a^2/12) ||p||_2^4 over any linearly ordered field K. -/
theorem disp4_rotational_variation_sharp_bound {d : Nat} (a : K) (μ ν : Fin d) (hneq : μ ≠ ν)
    (p : Fin d → K) :
    (p μ * p μ + p ν * p ν) * (p μ * p μ + p ν * p ν) *
      (p μ * p μ + p ν * p ν) * (p μ * p μ + p ν * p ν) -
      (16 : K) * (p μ * p ν * (p ν * p ν - p μ * p μ)) * (p μ * p ν * (p ν * p ν - p μ * p μ)) =
      ((p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν) - (4 : K) * (p μ * p μ) * (p ν * p ν)) *
      ((p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν) - (4 : K) * (p μ * p μ) * (p ν * p ν)) ∧
    absK (rotGen μ ν (gradDisp4 a) p) ≤ (a * a / 12) * norm2Pow4 p := by
  let x := p μ
  let y := p ν
  have hid : (x * x + y * y) * (x * x + y * y) * (x * x + y * y) * (x * x + y * y) -
      (16 : K) * (x * y * (y * y - x * x)) * (x * y * (y * y - x * x)) =
      ((x * x - y * y) * (x * x - y * y) - (4 : K) * (x * x) * (y * y)) *
      ((x * x - y * y) * (x * x - y * y) - (4 : K) * (x * x) * (y * y)) := by grind
  refine ⟨hid, ?_⟩
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hsq_nn : (0 : K) ≤ ((x * x - y * y) * (x * x - y * y) - (4 : K) * (x * x) * (y * y)) *
      ((x * x - y * y) * (x * x - y * y) - (4 : K) * (x * x) * (y * y)) := sq_nonneg _
  have hsq_xy : (x * y * (y * y - x * x)) * (x * y * (y * y - x * x)) ≤
      ((x * x + y * y) * (x * x + y * y) / 4) * ((x * x + y * y) * (x * x + y * y) / 4) := by
    have h16 : (0 : K) < (16 : K) := by grind
    have hle : (16 : K) * ((x * y * (y * y - x * x)) * (x * y * (y * y - x * x))) ≤
        (x * x + y * y) * (x * x + y * y) * (x * x + y * y) * (x * x + y * y) := by grind
    have hdiv := div_le_div_right_pos hle h16
    grind
  have hpair_le : x * x + y * y ≤ norm2Sq p := by
    unfold norm2Sq
    have hsub : finSum (fun k : Fin d => (if k = μ then x * x else 0) + (if k = ν then y * y else 0)) ≤
        finSum (fun k : Fin d => p k * p k) := by
      apply finSum_le_finSum; intro k
      by_cases h1 : k = μ
      · subst h1; simp [hneq, x]; grind
      · by_cases h2 : k = ν
        · subst h2; simp [Ne.symm hneq, y]; grind
        · simp [h1, h2]; have := sq_nonneg (p k); grind
    rw [finSum_add, finSum_single μ _, finSum_single ν _] at hsub
    exact hsub
  have hxy_nn : (0 : K) ≤ x * x + y * y := by
    have h1 := sq_nonneg x; have h2 := sq_nonneg y; grind
  have hpair2_le : (x * x + y * y) * (x * x + y * y) ≤ norm2Pow4 p := by
    unfold norm2Pow4
    have h1 := mul_nonneg_le_right hxy_nn hpair_le
    have h2 := mul_nonneg_le_left (norm2Sq_nonneg p) hpair_le
    exact Std.IsPreorder.le_trans _ _ _ h1 h2
  have h4pos : (0 : K) < (4 : K) := by grind
  have h12pos : (0 : K) < (12 : K) := by grind
  have h3pos : (0 : K) < (3 : K) := by grind
  have hbound_xy : absK (x * y * (y * y - x * x)) ≤ (x * x + y * y) * (x * x + y * y) / 4 :=
    absK_le_of_sq_le (div_nonneg_of_pos (OrderedRing.mul_nonneg hxy_nn hxy_nn) h4pos) hsq_xy
  have hbound_norm : absK (x * y * (y * y - x * x)) ≤ norm2Pow4 p / 4 :=
    Std.IsPreorder.le_trans _ _ _ hbound_xy (div_le_div_right_pos hpair2_le h4pos)
  rw [(disp4_rotational_variation_exact a μ ν p).1]
  have hrot_sq : (-(a * a / 3) * x * y * (y * y - x * x)) * (-(a * a / 3) * x * y * (y * y - x * x)) ≤
      ((a * a / 12) * norm2Pow4 p) * ((a * a / 12) * norm2Pow4 p) := by
    have ha3_nn : (0 : K) ≤ a * a / 3 := div_nonneg_of_pos (sq_nonneg a) h3pos
    have h1 := mul_nonneg_le_left ha3_nn hbound_norm
    have h2 : (a * a / 3) * (norm2Pow4 p / 4) = (a * a / 12) * norm2Pow4 p := by grind
    rw [h2] at h1
    have hnn_lhs : (0 : K) ≤ (a * a / 3) * absK (x * y * (y * y - x * x)) :=
      OrderedRing.mul_nonneg ha3_nn (absK_nonneg _)
    have hnn_rhs : (0 : K) ≤ (a * a / 12) * norm2Pow4 p :=
      OrderedRing.mul_nonneg (div_nonneg_of_pos (sq_nonneg a) h12pos) (norm2Pow4_nonneg p)
    have hsq1 := mul_nonneg_le_right hnn_lhs h1
    have hsq2 := mul_nonneg_le_left hnn_rhs h1
    have hsq3 := Std.IsPreorder.le_trans _ _ _ hsq1 hsq2
    have hrew : ((a * a / 3) * absK (x * y * (y * y - x * x))) * ((a * a / 3) * absK (x * y * (y * y - x * x))) =
        (-(a * a / 3) * x * y * (y * y - x * x)) * (-(a * a / 3) * x * y * (y * y - x * x)) := by
      have hs := absK_sq (x * y * (y * y - x * x))
      have : ((a * a / 3) * absK (x * y * (y * y - x * x))) * ((a * a / 3) * absK (x * y * (y * y - x * x))) =
          (a * a / 3) * (a * a / 3) * (absK (x * y * (y * y - x * x)) * absK (x * y * (y * y - x * x))) := by grind
      rw [this, hs]; grind
    rw [← hrew]; exact hsq3
  exact absK_le_of_sq_le
    (OrderedRing.mul_nonneg (div_nonneg_of_pos (sq_nonneg a) h12pos) (norm2Pow4_nonneg p)) hrot_sq

/-- Theorem 2.13: Unconditional alternating Taylor polynomial hierarchy for 2(1 - cos x) on x^2 <= 30
    (zero CosineBracket hypothesis; covers the entire Brillouin zone [-pi, pi] since pi^2 < 10 < 30). -/
theorem taylor_alternating_unconditional_brackets (x : K) (hx : x * x ≤ 30) :
    let T2 := x * x
    let T4 := x * x - (x * x * x * x) / 12
    let T6 := T4 + (x * x * x * x * x * x) / 360
    let T8 := T6 - (x * x * x * x * x * x * x * x) / 20160
    T4 ≤ T8 ∧ T8 ≤ T6 ∧ T6 ≤ T2 := by
  intro T2 T4 T6 T8
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hx2_nn : (0 : K) ≤ x * x := sq_nonneg x
  have hx4_nn : (0 : K) ≤ x * x * x * x := by
    have h := OrderedRing.mul_nonneg hx2_nn hx2_nn
    have heq : x * x * x * x = (x * x) * (x * x) := by grind
    rw [heq]; exact h
  have hx6_nn : (0 : K) ≤ x * x * x * x * x * x := by
    have h := OrderedRing.mul_nonneg hx4_nn hx2_nn
    have heq : x * x * x * x * x * x = (x * x * x * x) * (x * x) := by grind
    rw [heq]; exact h
  have hx8_nn : (0 : K) ≤ x * x * x * x * x * x * x * x := by
    have h := OrderedRing.mul_nonneg hx4_nn hx4_nn
    have heq : x * x * x * x * x * x * x * x = (x * x * x * x) * (x * x * x * x) := by grind
    rw [heq]; exact h
  have h56 : (0 : K) ≤ (56 : K) - x * x := by grind
  have h30 : (0 : K) ≤ (30 : K) - x * x := by grind
  have h20160 : (0 : K) < (20160 : K) := by grind
  have h360 : (0 : K) < (360 : K) := by grind
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : T8 - T4 = (x * x * x * x * x * x / 20160) * ((56 : K) - x * x) := by
      dsimp only [T8, T6, T4]; grind
    have hnn := OrderedRing.mul_nonneg (div_nonneg_of_pos hx6_nn h20160) h56
    grind
  · have hnn := div_nonneg_of_pos hx8_nn h20160
    dsimp only [T8]; grind
  · have hdiff : T2 - T6 = (x * x * x * x / 360) * ((30 : K) - x * x) := by
      dsimp only [T2, T6, T4]; grind
    have hnn := OrderedRing.mul_nonneg (div_nonneg_of_pos hx4_nn h360) h30
    grind

end LatticeDispersion

end HypercubicSymanzik
