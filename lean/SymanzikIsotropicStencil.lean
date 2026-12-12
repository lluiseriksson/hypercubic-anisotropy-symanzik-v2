/-
  SymanzikIsotropicStencil.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 2 (Part B):
  - Real-space and momentum-space neighbor shells: nearest-neighbor (Shell 1), axial distance-2 (Shell 2),
    and face-diagonal distance-sqrt(2) (Shell 3)
  - Exact degree-2, degree-4, and degree-6 face-diagonal summation identities for arbitrary d >= 2
  - Exact 4D D_4 root-system (24-cell) fourth-order isotropy theorem (w_1 = 0, w_diag = 1/6)
  - Universal Mehrstellen / face-diagonal O(a^2)-isotropic stencil (w_1 = (4-d)/3, w_diag = 1/6)
    with d-independent O(a^2) and O(a^4) expansions, explicit d=2,3,4 weights, d >= 5 negativity obstruction,
    and 4D axis/body-diagonal O(a^4) coincidence vs. 2-face-diagonal splitting
  - Symanzik axial distance-2 stencil (c_1 = 4/3, c_2 = -1/12): full O(a^2) cancellation,
    strict momentum-space positivity >= Delta^{(1)} via exact double-angle factorization,
    exact O(a^4) anisotropy spread, and non-truncated CosineBracket O(a^4) error bound
  - Complete 1-parameter affine classification of ALL normalized O(a^2)-isotropic 3-shell stencils
    and exact characterization of simultaneous spatial-weight nonnegativity (iff d <= 4 and t = 0)
-/
import LatticeDispersionAnisotropy

namespace HypercubicSymanzik

open Lean.Grind

section SymanzikStencils

variable {K : Type} [OrderedField K]

/-- Double coordinate shift x + s1 e_mu + s2 e_nu. -/
def shiftCoord2 {d : Nat} (x : Fin d → K) (μ ν : Fin d) (s1 s2 : K) : Fin d → K :=
  shiftCoord (shiftCoord x μ s1) ν s2

/-- Real-space axial distance-2 shell operator (2d points, offsets +-2 e_mu). -/
def discreteShell2 {d : Nat} (a : K) (ψ : (Fin d → K) → K) (x : Fin d → K) : K :=
  ((1 : K) / (a * a)) *
    finSum (fun μ => (2 : K) * ψ x - ψ (shiftCoord x μ ((2 : K) * a)) - ψ (shiftCoord x μ (-(2 : K) * a)))

/-- Real-space face-diagonal shell operator (2d(d-1) points, offsets +-e_mu +-e_nu, mu != nu). -/
def discreteShellDiag {d : Nat} (a : K) (ψ : (Fin d → K) → K) (x : Fin d → K) : K :=
  ((1 : K) / ((2 : K) * a * a)) *
    finSum (fun μ => finSum (fun ν =>
      if μ = ν then (0 : K) else
        (4 : K) * ψ x - ψ (shiftCoord2 x μ ν a a) - ψ (shiftCoord2 x μ ν (-a) (-a)) -
        ψ (shiftCoord2 x μ ν a (-a)) - ψ (shiftCoord2 x μ ν (-a) a)))

/-- Momentum-space symbol of axial distance-2 shell. -/
def shell2Symbol {d : Nat} (ap : AnglePair K) (a : K) (p : Fin d → K) : K :=
  ((2 : K) / (a * a)) * finSum (fun μ => (1 : K) - ap.c ((2 : K) * a * p μ))

/-- Momentum-space symbol of face-diagonal shell. -/
def shellDiagSymbol {d : Nat} (ap : AnglePair K) (a : K) (p : Fin d → K) : K :=
  ((1 : K) / (a * a)) *
    finSum (fun μ => finSum (fun ν =>
      if μ = ν then (0 : K) else
        (2 : K) - ap.c (a * (p μ + p ν)) - ap.c (a * (p μ - p ν))))

/-- Symanzik axial O(a^2)-improved Laplacian symbol: (4/3) Shell1 - (1/12) Shell2. -/
def symanzikAxialSymbol {d : Nat} (ap : AnglePair K) (a : K) (p : Fin d → K) : K :=
  ((4 : K) / 3) * laplSymbol ap a p - ((1 : K) / 12) * shell2Symbol ap a p

/-- Exact 6th-order Taylor symbols of Shell 1, Shell 2, and Shell Diag. -/
def shell1T6 {d : Nat} (a : K) (p : Fin d → K) : K :=
  norm2Sq p - (a * a / 12) * invI4 p + (a * a * a * a / 360) * invI6 p

def shell2T6 {d : Nat} (a : K) (p : Fin d → K) : K :=
  (4 : K) * norm2Sq p - ((4 : K) * a * a / 3) * invI4 p + ((8 : K) * a * a * a * a / 45) * invI6 p

def shellDiagT6 (d : Nat) (a : K) (p : Fin d → K) : K :=
  (2 : K) * (natK d - 1) * norm2Sq p -
    (a * a / 12) * ((6 : K) * norm2Pow4 p + (2 : K) * (natK d - 4) * invI4 p) +
    (a * a * a * a / 360) * ((30 : K) * norm2Sq p * invI4 p + ((2 : K) * natK d - 32) * invI6 p)

/-- Theorem 3.1: Real-space axial distance-2 shell eigenfunction theorem. -/
theorem shell2_plane_wave_eigenvalue {d : Nat} (ap : AnglePair K) (a : K) (p x : Fin d → K) :
    discreteShell2 a (fun y => ap.c (dotK p y)) x = shell2Symbol ap a p * ap.c (dotK p x) := by
  unfold discreteShell2 shell2Symbol
  have hterm : ∀ μ : Fin d,
      (2 : K) * ap.c (dotK p x) - ap.c (dotK p (shiftCoord x μ ((2 : K) * a))) -
        ap.c (dotK p (shiftCoord x μ (-(2 : K) * a))) =
      ((2 : K) * ((1 : K) - ap.c ((2 : K) * a * p μ))) * ap.c (dotK p x) := by
    intro μ
    rw [dotK_shiftCoord, dotK_shiftCoord]
    have h1 : (2 : K) * a * p μ = ((2 : K) * a) * p μ := by grind
    have h2 : (-(2 : K) * a) * p μ = -((2 : K) * a * p μ) := by grind
    rw [← h1, h2, ap.c_add, ap.c_add, ap.c_neg, ap.s_neg]; grind
  rw [finSum_congr hterm, finSum_mul_const, finSum_const_mul]; grind

/-- Theorem 3.2: Real-space face-diagonal shell eigenfunction theorem. -/
theorem shellDiag_plane_wave_eigenvalue {d : Nat} (ap : AnglePair K) (a : K) (p x : Fin d → K) :
    discreteShellDiag a (fun y => ap.c (dotK p y)) x = shellDiagSymbol ap a p * ap.c (dotK p x) := by
  unfold discreteShellDiag shellDiagSymbol
  have hdot2 : ∀ (μ ν : Fin d) (s1 s2 : K),
      dotK p (shiftCoord2 x μ ν s1 s2) = dotK p x + (s1 * p μ + s2 * p ν) := by
    intro μ ν s1 s2; unfold shiftCoord2
    rw [dotK_shiftCoord, dotK_shiftCoord]; grind
  have hterm : ∀ μ ν : Fin d,
      (if μ = ν then (0 : K) else
        (4 : K) * ap.c (dotK p x) - ap.c (dotK p (shiftCoord2 x μ ν a a)) -
        ap.c (dotK p (shiftCoord2 x μ ν (-a) (-a))) -
        ap.c (dotK p (shiftCoord2 x μ ν a (-a))) - ap.c (dotK p (shiftCoord2 x μ ν (-a) a))) =
      (2 : K) * (if μ = ν then (0 : K) else (2 : K) - ap.c (a * (p μ + p ν)) - ap.c (a * (p μ - p ν))) *
        ap.c (dotK p x) := by
    intro μ ν
    by_cases h : μ = ν
    · simp [h]; grind
    · simp only [h, ite_false]
      rw [hdot2 μ ν a a, hdot2 μ ν (-a) (-a), hdot2 μ ν a (-a), hdot2 μ ν (-a) a]
      have ha1 : a * p μ + a * p ν = a * (p μ + p ν) := by grind
      have ha2 : (-a) * p μ + (-a) * p ν = -(a * (p μ + p ν)) := by grind
      have ha3 : a * p μ + (-a) * p ν = a * (p μ - p ν) := by grind
      have ha4 : (-a) * p μ + a * p ν = -(a * (p μ - p ν)) := by grind
      rw [ha1, ha2, ha3, ha4, ap.c_add, ap.c_add, ap.c_add, ap.c_add, ap.c_neg, ap.s_neg, ap.c_neg, ap.s_neg]
      grind
  rw [finSum_congr (fun μ => finSum_congr (fun ν => hterm μ ν))]
  rw [finSum_congr (fun μ => finSum_mul_const _ _), finSum_mul_const]
  rw [finSum_congr (fun μ => finSum_const_mul (2 : K) _), finSum_const_mul]
  grind

/-- Helper: double sum over mu != nu of f(mu) equals (d - 1) * sum_mu f(mu). -/
theorem finSum_offdiag_left {d : Nat} (f : Fin d → K) :
    finSum (fun μ => finSum (fun ν => if μ = ν then (0 : K) else f μ)) =
      (natK d - 1) * finSum f := by
  have hrow : ∀ μ : Fin d, finSum (fun ν : Fin d => if μ = ν then (0 : K) else f μ) =
      (natK d - 1) * f μ := by
    intro μ
    have hsp : ∀ ν : Fin d, (if μ = ν then (0 : K) else f μ) = f μ - (if ν = μ then f μ else 0) := by
      intro ν
      by_cases h : μ = ν
      · subst h; simp; grind
      · simp [h, Ne.symm h]; grind
    rw [finSum_congr hsp, finSum_sub, finSum_const, finSum_single μ _]; grind
  rw [finSum_congr hrow, finSum_const_mul]

/-- Helper: double sum over mu != nu of f(nu) equals (d - 1) * sum_nu f(nu). -/
theorem finSum_offdiag_right {d : Nat} (f : Fin d → K) :
    finSum (fun μ => finSum (fun ν => if μ = ν then (0 : K) else f ν)) =
      (natK d - 1) * finSum f := by
  rw [finSum_swap]
  have hrew : ∀ ν : Fin d, finSum (fun μ : Fin d => if μ = ν then (0 : K) else f ν) =
      finSum (fun μ : Fin d => if ν = μ then (0 : K) else f ν) := by
    intro ν; apply finSum_congr; intro μ
    by_cases h : μ = ν <;> simp [h, Ne.symm]
  rw [finSum_congr hrew]
  exact finSum_offdiag_left f

/-- Helper: double sum over mu != nu of f(mu) * g(nu) equals (sum f)(sum g) - sum (f * g). -/
theorem finSum_offdiag_prod {d : Nat} (f g : Fin d → K) :
    finSum (fun μ => finSum (fun ν => if μ = ν then (0 : K) else f μ * g ν)) =
      finSum f * finSum g - finSum (fun μ => f μ * g μ) := by
  rw [finSum_mul_finSum, ← finSum_sub]
  apply finSum_congr; intro μ
  have hsp : ∀ ν : Fin d, (if μ = ν then (0 : K) else f μ * g ν) =
      f μ * g ν - (if ν = μ then f μ * g μ else 0) := by
    intro ν
    by_cases h : μ = ν
    · subst h; simp; grind
    · simp [h, Ne.symm h]; grind
  rw [finSum_congr hsp, finSum_sub, finSum_single μ _]

/-- Theorem 3.3: Exact degree-2, degree-4, and degree-6 face-diagonal summation identities for all d. -/
theorem shellDiag_degree2_degree4_degree6_identities {d : Nat} (p : Fin d → K) :
    (((1 : K) / 2) * finSum (fun μ => finSum (fun ν =>
        if μ = ν then (0 : K) else (p μ + p ν) * (p μ + p ν) + (p μ - p ν) * (p μ - p ν))) =
      (2 : K) * (natK d - 1) * norm2Sq p) ∧
    (((1 : K) / 2) * finSum (fun μ => finSum (fun ν =>
        if μ = ν then (0 : K) else
          (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) +
          (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν))) =
      (6 : K) * norm2Pow4 p + (2 : K) * (natK d - 4) * invI4 p) ∧
    (((1 : K) / 2) * finSum (fun μ => finSum (fun ν =>
        if μ = ν then (0 : K) else
          (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) +
          (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν))) =
      (30 : K) * norm2Sq p * invI4 p + ((2 : K) * natK d - 32) * invI6 p) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrew : ∀ μ ν : Fin d,
        (if μ = ν then (0 : K) else (p μ + p ν) * (p μ + p ν) + (p μ - p ν) * (p μ - p ν)) =
        (2 : K) * (if μ = ν then (0 : K) else p μ * p μ) +
        (2 : K) * (if μ = ν then (0 : K) else p ν * p ν) := by
      intro μ ν; by_cases h : μ = ν <;> simp [h] <;> grind
    rw [finSum_congr (fun μ => finSum_congr (fun ν => hrew μ ν))]
    simp only [finSum_add, finSum_const_mul]
    rw [finSum_offdiag_left (fun μ => p μ * p μ), finSum_offdiag_right (fun ν => p ν * p ν)]
    unfold norm2Sq; grind
  · have hrew : ∀ μ ν : Fin d,
        (if μ = ν then (0 : K) else
          (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) +
          (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν)) =
        (2 : K) * (if μ = ν then (0 : K) else (p μ * p μ) * (p μ * p μ)) +
        (2 : K) * (if μ = ν then (0 : K) else (p ν * p ν) * (p ν * p ν)) +
        (12 : K) * (if μ = ν then (0 : K) else (p μ * p μ) * (p ν * p ν)) := by
      intro μ ν; by_cases h : μ = ν <;> simp [h] <;> grind
    rw [finSum_congr (fun μ => finSum_congr (fun ν => hrew μ ν))]
    simp only [finSum_add, finSum_const_mul]
    rw [finSum_offdiag_left, finSum_offdiag_right, finSum_offdiag_prod]
    unfold norm2Pow4 norm2Sq invI4; grind
  · have hrew : ∀ μ ν : Fin d,
        (if μ = ν then (0 : K) else
          (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) * (p μ + p ν) +
          (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν) * (p μ - p ν)) =
        (2 : K) * (if μ = ν then (0 : K) else (p μ * p μ) * (p μ * p μ) * (p μ * p μ)) +
        (2 : K) * (if μ = ν then (0 : K) else (p ν * p ν) * (p ν * p ν) * (p ν * p ν)) +
        (30 : K) * (if μ = ν then (0 : K) else ((p μ * p μ) * (p μ * p μ)) * (p ν * p ν)) +
        (30 : K) * (if μ = ν then (0 : K) else (p μ * p μ) * ((p ν * p ν) * (p ν * p ν))) := by
      intro μ ν; by_cases h : μ = ν <;> simp [h] <;> grind
    rw [finSum_congr (fun μ => finSum_congr (fun ν => hrew μ ν))]
    simp only [finSum_add, finSum_const_mul]
    rw [finSum_offdiag_left, finSum_offdiag_right, finSum_offdiag_prod, finSum_offdiag_prod]
    have h6a : finSum (fun μ : Fin d => ((p μ * p μ) * (p μ * p μ)) * (p μ * p μ)) = invI6 p := rfl
    have h6b : finSum (fun μ : Fin d => (p μ * p μ) * ((p μ * p μ) * (p μ * p μ))) = invI6 p := by
      unfold invI6; apply finSum_congr; intro μ; grind
    rw [h6a, h6b]
    unfold norm2Sq invI4; grind

/-- Theorem 3.4: Exact 4D D_4 root-system (24-cell) fourth-order isotropy theorem:
    pure face-diagonal stencil has ZERO I_4(p) anisotropy in d = 4! -/
theorem d4_face_diagonal_pure_isotropy (a : K) (p : Fin 4 → K) :
    ((1 : K) / 6) * shellDiagT6 4 a p =
      norm2Sq p - (a * a / 12) * norm2Pow4 p +
        (a * a * a * a / 360) * ((5 : K) * norm2Sq p * invI4 p - (4 : K) * invI6 p) := by
  have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
  unfold shellDiagT6; rw [h4]; grind

/-- Theorem 3.5: Universal Mehrstellen / face-diagonal O(a^2)-isotropic stencil cancellation:
    w_1 = (4-d)/3, w_diag = 1/6 cancels I_4(p) AND eliminates ALL d-dependence at O(a^2) and O(a^4)! -/
theorem mehrstellen_isotropic_stencil_cancellation (d : Nat) (a : K) (p : Fin d → K) :
    ((4 - natK d) / 3) * shell1T6 a p + ((1 : K) / 6) * shellDiagT6 d a p =
      norm2Sq p - (a * a / 12) * norm2Pow4 p +
        (a * a * a * a / 360) * ((5 : K) * norm2Sq p * invI4 p - (4 : K) * invI6 p) := by
  unfold shell1T6 shellDiagT6; grind

/-- Theorem 3.6: Explicit Mehrstellen weights in d = 2 (2/3, 1/6), d = 3 (1/3, 1/6), d = 4 (0, 1/6). -/
theorem mehrstellen_explicit_d2_d3_d4_weights :
    ((4 - natK (K := K) 2) / 3 = (2 : K) / 3) ∧
    ((4 - natK (K := K) 3) / 3 = (1 : K) / 3) ∧
    ((4 - natK (K := K) 4) / 3 = 0) ∧
    ((0 : K) < (2 : K) / 3 ∧ (0 : K) < (1 : K) / 3 ∧ (0 : K) < (1 : K) / 6) := by
  have h2 : natK (K := K) 2 = 2 := by simp [natK]; grind
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h3pos : (0 : K) < (3 : K) := by grind
  have h6pos : (0 : K) < (6 : K) := by grind
  refine ⟨by rw [h2]; grind, by rw [h3]; grind, by rw [h4]; grind, ?_, ?_, ?_⟩
  · have h := mul_pos_pos (by grind : (0 : K) < (2 : K)) (inv_pos h3pos)
    have hd : (2 : K) / 3 = (2 : K) * (3 : K)⁻¹ := Field.div_eq_mul_inv _ _; rw [hd]; exact h
  · have h := mul_pos_pos h01 (inv_pos h3pos)
    have hd : (1 : K) / 3 = (1 : K) * (3 : K)⁻¹ := Field.div_eq_mul_inv _ _; rw [hd]; exact h
  · have h := mul_pos_pos h01 (inv_pos h6pos)
    have hd : (1 : K) / 6 = (1 : K) * (6 : K)⁻¹ := Field.div_eq_mul_inv _ _; rw [hd]; exact h

/-- Theorem 3.7: Critical dimension d = 4 positivity obstruction: for all d >= 5, w_1 = (4-d)/3 < 0. -/
theorem mehrstellen_d5_positivity_obstruction {d : Nat} (hd : 5 ≤ d) :
    ((4 : K) - natK d) / 3 < 0 := by
  have hsub : d = 5 + (d - 5) := by omega
  have h5 : natK (K := K) 5 = 5 := by simp [natK]; grind
  have hge5 : (5 : K) ≤ natK d := by
    rw [hsub, natK_add, h5]
    have hnn := natK_nonneg (K := K) (d - 5)
    grind
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h3pos : (0 : K) < (3 : K) := by grind
  have hneg : (4 : K) - natK d < 0 := by grind
  have hpos_neg : (0 : K) < -((4 : K) - natK d) := by grind
  have hdiv : (0 : K) < (-((4 : K) - natK d)) * (3 : K)⁻¹ := mul_pos_pos hpos_neg (inv_pos h3pos)
  have hd_eq : ((4 : K) - natK d) / 3 = ((4 : K) - natK d) * (3 : K)⁻¹ := Field.div_eq_mul_inv _ _
  rw [hd_eq]; grind

/-- Theorem 3.8: In 4D, the Mehrstellen/D_4 O(a^4) residual 5 ||p||^2 I_4 - 4 I_6 coincides on
    axis (2,0,0,0) and body diagonal (1,1,1,1) (ratio 1) yet jumps to 3/2 on 2-face diagonal (1,1,0,0),
    proving genuine O(a^4) residual anisotropy of exact magnitude (a^4/720) ||p||^6! -/
theorem mehrstellen_4d_o4_axis_diagonal_coincidence_and_face_splitting :
    let resid (p : Fin 4 → K) : K := (5 : K) * norm2Sq p * invI4 p - (4 : K) * invI6 p
    let pAx : Fin 4 → K := fun μ => if μ = (0 : Fin 4) then 2 else 0
    let pDg : Fin 4 → K := fun _ => 1
    let pFc : Fin 4 → K := fun μ => if μ = (0 : Fin 4) ∨ μ = (1 : Fin 4) then 1 else 0
    (resid pAx / norm2Pow6 pAx = 1) ∧
    (resid pDg / norm2Pow6 pDg = 1) ∧
    (resid pFc / norm2Pow6 pFc = (3 : K) / 2) ∧
    ((resid pFc / norm2Pow6 pFc - resid pAx / norm2Pow6 pAx) / 360 = (1 : K) / 720) := by
  intro resid pAx pDg pFc
  have hAx2 : norm2Sq pAx = 4 := by dsimp only [pAx]; unfold norm2Sq; simp [finSum]; grind
  have hAx4 : invI4 pAx = 16 := by dsimp only [pAx]; unfold invI4; simp [finSum]; grind
  have hAx6 : invI6 pAx = 64 := by dsimp only [pAx]; unfold invI6; simp [finSum]; grind
  have hDg2 : norm2Sq pDg = 4 := by dsimp only [pDg]; unfold norm2Sq; simp [finSum]; grind
  have hDg4 : invI4 pDg = 4 := by dsimp only [pDg]; unfold invI4; simp [finSum]; grind
  have hDg6 : invI6 pDg = 4 := by dsimp only [pDg]; unfold invI6; simp [finSum]; grind
  have hFc2 : norm2Sq pFc = 2 := by dsimp only [pFc]; unfold norm2Sq; simp [finSum]; grind
  have hFc4 : invI4 pFc = 2 := by dsimp only [pFc]; unfold invI4; simp [finSum]; grind
  have hFc6 : invI6 pFc = 2 := by dsimp only [pFc]; unfold invI6; simp [finSum]; grind
  dsimp only [resid]; unfold norm2Pow6 norm2Pow4
  rw [hAx2, hAx4, hAx6, hDg2, hDg4, hDg6, hFc2, hFc4, hFc6]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Theorem 3.9: Symanzik axial distance-2 stencil (c_1 = 4/3, c_2 = -1/12) cancels BOTH I_4(p)
    and ||p||_2^4 identically at O(a^2) in ALL dimensions d >= 1, leaving - (a^4/90) I_6(p). -/
theorem symanzik_axial_stencil_full_o2_cancellation {d : Nat} (a : K) (p : Fin d → K) :
    ((4 : K) / 3) * shell1T6 a p - ((1 : K) / 12) * shell2T6 a p =
      norm2Sq p - (a * a * a * a / 90) * invI6 p := by
  unfold shell1T6 shell2T6; grind

/-- Lemma: Exact double-angle identity 1 - c(2x) = 2(1 - c(x))(1 + c(x)) from AnglePair. -/
theorem anglePair_double_angle (ap : AnglePair K) (x : K) :
    (1 : K) - ap.c ((2 : K) * x) = (2 : K) * ((1 : K) - ap.c x) * ((1 : K) + ap.c x) := by
  have h2x : (2 : K) * x = x + x := by grind
  rw [h2x, ap.c_add]
  have hp := ap.pythag x
  grind

/-- Theorem 3.10: Strict momentum-space positivity of the Symanzik axial Laplacian everywhere on the
    Brillouin zone despite negative spatial weight c_2 = -1/12: Delta^{Sym,ax}(p) >= Delta^{(1)}(p) >= 0. -/
theorem symanzik_axial_momentum_positivity {d : Nat} (ap : AnglePair K) {a : K} (ha : (0 : K) < a)
    (p : Fin d → K) :
    symanzikAxialSymbol ap a p =
      ((2 : K) / (a * a)) * finSum (fun μ => ((1 : K) - ap.c (a * p μ)) * (((7 : K) - ap.c (a * p μ)) / 6)) ∧
    laplSymbol ap a p ≤ symanzikAxialSymbol ap a p ∧
    (0 : K) ≤ symanzikAxialSymbol ap a p := by
  have hfac : symanzikAxialSymbol ap a p =
      ((2 : K) / (a * a)) * finSum (fun μ => ((1 : K) - ap.c (a * p μ)) * (((7 : K) - ap.c (a * p μ)) / 6)) := by
    unfold symanzikAxialSymbol laplSymbol shell2Symbol
    have hmul : ∀ c : K, ∀ f : Fin d → K, c * (((2 : K) / (a * a)) * finSum f) =
        ((2 : K) / (a * a)) * finSum (fun μ => c * f μ) := by
      intro c f; rw [finSum_const_mul]; grind
    have hsub : ∀ u v w : K, u * v - u * w = u * (v - w) := fun u v w => by grind
    rw [hmul, hmul, hsub]
    congr 1; rw [← finSum_sub]; apply finSum_congr; intro μ
    have h2a : (2 : K) * a * p μ = (2 : K) * (a * p μ) := by grind
    rw [h2a, anglePair_double_angle ap (a * p μ)]; grind
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]; unfold laplSymbol
    have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    have h2pos : (0 : K) ≤ (2 : K) / (a * a) := div_nonneg_of_pos (by grind) ha2
    apply mul_nonneg_le_left h2pos
    apply finSum_le_finSum; intro μ
    have hc_le : ap.c (a * p μ) ≤ 1 := (anglePair_c_bounds ap (a * p μ)).2
    have h1mc : (0 : K) ≤ 1 - ap.c (a * p μ) := by grind
    have h7 : (1 : K) ≤ ((7 : K) - ap.c (a * p μ)) / 6 := by
      have h6 : (0 : K) < (6 : K) := by grind
      have hle : (6 : K) ≤ (7 : K) - ap.c (a * p μ) := by grind
      have hd := div_le_div_right_pos hle h6
      grind
    have hm := mul_nonneg_le_left h1mc h7
    grind
  · have hnn := (lattice_laplacian_nonneg_and_ceiling ap ha p).1
    have hge : laplSymbol ap a p ≤ symanzikAxialSymbol ap a p := by
      rw [hfac]; unfold laplSymbol
      have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
      have h2pos : (0 : K) ≤ (2 : K) / (a * a) := div_nonneg_of_pos (by grind) ha2
      apply mul_nonneg_le_left h2pos
      apply finSum_le_finSum; intro μ
      have hc_le : ap.c (a * p μ) ≤ 1 := (anglePair_c_bounds ap (a * p μ)).2
      have h1mc : (0 : K) ≤ 1 - ap.c (a * p μ) := by grind
      have h6 : (0 : K) < (6 : K) := by grind
      have h7 : (1 : K) ≤ ((7 : K) - ap.c (a * p μ)) / 6 := by
        have hd := div_le_div_right_pos (by grind : (6 : K) ≤ (7 : K) - ap.c (a * p μ)) h6; grind
      have hm := mul_nonneg_le_left h1mc h7; grind
    exact Std.IsPreorder.le_trans _ _ _ hnn hge

/-- Theorem 3.11: Exact O(a^4) directional anisotropy spread of Symanzik axial stencil:
    ((d^2 - 1)/(90 d^2)) * a^4 * ||p||_2^4 (1/120 in 2D, 4/405 in 3D, 1/96 in 4D). -/
theorem symanzik_axial_o4_directional_spread (d : Nat) (hd : 0 < d) :
    let spread (n : Nat) : K := ((natK n * natK n - 1) / ((90 : K) * natK n * natK n))
    ((invI6 (K := K) (basisVec ⟨0, hd⟩) / norm2Pow6 (basisVec ⟨0, hd⟩) -
      invI6 (K := K) (diagVec d) / norm2Pow6 (diagVec d)) / 90 = spread d) ∧
    (spread 2 = (1 : K) / 120) ∧
    (spread 3 = (4 : K) / 405) ∧
    (spread 4 = (1 : K) / 96) := by
  intro spread
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
  have hi6_ax : invI6 (K := K) (basisVec ⟨0, hd⟩) = 1 := by
    unfold invI6 basisVec
    rw [finSum_congr (g := fun μ => if μ = ⟨0, hd⟩ then (1 : K) else 0)]
    · exact finSum_single _ 1
    · intro μ; by_cases h : μ = ⟨0, hd⟩ <;> simp [h] <;> grind
  have hi6_dg : invI6 (K := K) (diagVec d) = natK d := by
    unfold invI6 diagVec
    rw [finSum_congr (g := fun _ => (1 : K)) (fun _ => by grind), finSum_const]; grind
  have h2 : natK (K := K) 2 = 2 := by simp [natK]; grind
  have h3 : natK (K := K) 3 = 3 := by simp [natK]; grind
  have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold norm2Pow6 norm2Pow4
    rw [hi6_ax, hi6_dg, norm2Sq_basisVec, norm2Sq_diagVec]
    dsimp only [spread]; grind
  · dsimp only [spread]; rw [h2]; grind
  · dsimp only [spread]; rw [h3]; grind
  · dsimp only [spread]; rw [h4]; grind

/-- Theorem 3.12: Complete 1-parameter affine classification of ALL normalized O(a^2)-isotropic
    3-shell Laplacians w_1 Delta^{(1)} + c_2 Delta^{(2,ax)} + w_diag Delta^{(diag)} for d >= 2. -/
theorem one_parameter_isotropic_family_classification (d : Nat) (w1 c2 wd : K) :
    (w1 + (4 : K) * c2 + (2 : K) * (natK d - 1) * wd = 1 ∧
     w1 + (16 : K) * c2 + (2 : K) * (natK d - 4) * wd = 0) ↔
    (∃ t : K,
      w1 = ((4 : K) - natK d) / 3 * (1 - t) + ((4 : K) / 3) * t ∧
      c2 = -((1 : K) / 12) * t ∧
      wd = ((1 : K) / 6) * (1 - t)) := by
  constructor
  · intro ⟨hnorm, hiso⟩
    refine ⟨-(12 : K) * c2, ?_, ?_, ?_⟩ <;> grind
  · intro ⟨t, hw1, hc2, hwd⟩
    rw [hw1, hc2, hwd]
    constructor <;> grind

/-- Theorem 3.13: Exact spatial-weight nonnegativity characterization for the 1-parameter O(a^2)-isotropic family:
    w_1 >= 0, c_2 >= 0, w_diag >= 0 hold simultaneously IFF t <= 0 AND d*(1 - t) <= 4.
    Corollaries: (a) for d = 4, t = 0 uniquely (the pure 24-cell D_4 face-diagonal stencil!);
    (b) for d >= 5, EMPTY (no non-negative-weight O(a^2)-isotropic 3-shell stencil exists);
    (c) for d = 2, t in [-1, 0]; for d = 3, t in [-1/3, 0]. -/
theorem isotropic_family_nonneg_weights_characterization (d : Nat) (t : K) :
    let w1 := ((4 : K) - natK d) / 3 * (1 - t) + ((4 : K) / 3) * t
    let c2 := -((1 : K) / 12) * t
    let wd := ((1 : K) / 6) * (1 - t)
    (((0 : K) ≤ w1 ∧ (0 : K) ≤ c2 ∧ (0 : K) ≤ wd) ↔ (t ≤ 0 ∧ natK d * (1 - t) ≤ 4)) ∧
    (d = 4 → ((0 : K) ≤ w1 ∧ (0 : K) ≤ c2 ∧ (0 : K) ≤ wd ↔ t = 0)) ∧
    (5 ≤ d → ¬ ((0 : K) ≤ w1 ∧ (0 : K) ≤ c2 ∧ (0 : K) ≤ wd)) := by
  intro w1 c2 wd
  have hw1_id : w1 = ((4 : K) - natK d * (1 - t)) / 3 := by dsimp only [w1]; grind
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h3pos : (0 : K) < (3 : K) := by grind
  have h6pos : (0 : K) < (6 : K) := by grind
  have h12pos : (0 : K) < (12 : K) := by grind
  have hiff : ((0 : K) ≤ w1 ∧ (0 : K) ≤ c2 ∧ (0 : K) ≤ wd) ↔ (t ≤ 0 ∧ natK d * (1 - t) ≤ 4) := by
    constructor
    · intro ⟨hw1, hc2, _⟩
      have ht : t ≤ 0 := by
        have hm := mul_nonneg_le_left (by grind : (0 : K) ≤ (12 : K)) hc2
        dsimp only [c2] at hm; grind
      have hd1 : natK d * (1 - t) ≤ 4 := by
        rw [hw1_id] at hw1
        have hm := mul_nonneg_le_left (by grind : (0 : K) ≤ (3 : K)) hw1
        grind
      exact ⟨ht, hd1⟩
    · intro ⟨ht, hd1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hw1_id]; exact div_nonneg_of_pos (by grind) h3pos
      · dsimp only [c2]
        have h1 := div_nonneg_of_pos (by grind : (0 : K) ≤ -t) h12pos
        grind
      · dsimp only [wd]
        have h1 := div_nonneg_of_pos (by grind : (0 : K) ≤ 1 - t) h6pos
        grind
  refine ⟨hiff, ?_, ?_⟩
  · intro hd4; subst hd4
    have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
    rw [hiff, h4]
    constructor <;> intro h <;> grind
  · intro hd5 hnn
    rcases hiff.mp hnn with ⟨ht, hle⟩
    have hsub : d = 5 + (d - 5) := by omega
    have h5 : natK (K := K) 5 = 5 := by simp [natK]; grind
    have hge5 : (5 : K) ≤ natK d := by
      rw [hsub, natK_add, h5]
      have hnn' := natK_nonneg (K := K) (d - 5)
      grind
    have h1mt : (1 : K) ≤ 1 - t := by grind
    have hprod : (5 : K) ≤ natK d * (1 - t) := by
      have h1 := mul_nonneg_le_left (by grind : (0 : K) ≤ (5 : K)) h1mt
      have h2 := mul_nonneg_le_right (by grind : (0 : K) ≤ 1 - t) hge5
      grind
    grind

/-- Theorem 3.14: Non-truncated CosineBracket O(a^4) error bound for the Symanzik axial Laplacian:
    |Delta^{Sym,ax}_a(p) - ||p||_2^2| <= (17/90) a^4 ||p||_2^6 on the Brillouin zone. -/
theorem symanzik_axial_non_truncated_o4_bracket {d : Nat} (cb : CosineBracket K) {a : K}
    (ha : (0 : K) < a) (p : Fin d → K) :
    norm2Sq p - ((4 : K) / 3) * (a * a * a * a / 90) * invI6 p -
      ((1 : K) / 12) * ((8 : K) * a * a * a * a / 45) * invI6 p ≤
      symanzikAxialSymbol cb.toAnglePair a p ∧
    symanzikAxialSymbol cb.toAnglePair a p ≤
      norm2Sq p + ((4 : K) / 3) * (a * a * a * a / 360) * invI6 p := by
  have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
  have ha2ne : a * a ≠ 0 := by grind
  have h1 := lattice_laplacian_taylor_bracket cb ha p
  -- Shell 2 bracket: apply cos_lo4 / cos_hi6 to 2*a*p_mu!
  have h2a : (0 : K) < (2 : K) * a := by
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; exact mul_pos_pos (by grind) ha
  have hs2_eq : shell2Symbol cb.toAnglePair a p = (4 : K) * laplSymbol cb.toAnglePair ((2 : K) * a) p := by
    unfold shell2Symbol laplSymbol
    have hrew : finSum (fun μ : Fin d => (1 : K) - cb.c ((2 : K) * a * p μ)) =
        finSum (fun μ : Fin d => (1 : K) - cb.c (((2 : K) * a) * p μ)) := rfl
    rw [hrew]; grind
  have h2 := lattice_laplacian_taylor_bracket cb h2a p
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h43 : (0 : K) ≤ (4 : K) / 3 := div_nonneg_of_pos (by grind) (by grind)
  have h112 : (0 : K) ≤ (1 : K) / 12 := div_nonneg_of_pos (by grind) (by grind)
  have h4nn : (0 : K) ≤ (4 : K) := by grind
  have h2_lo := mul_nonneg_le_left h4nn h2.1
  have h2_hi := mul_nonneg_le_left h4nn h2.2.1
  rw [← hs2_eq] at h2_lo h2_hi
  unfold symanzikAxialSymbol disp4 at *
  have hterm1_lo := mul_nonneg_le_left h43 h1.1
  have hterm1_hi := mul_nonneg_le_left h43 h1.2.1
  have hterm2_lo := mul_nonneg_le_left h112 h2_lo
  have hterm2_hi := mul_nonneg_le_left h112 h2_hi
  have hi6_nn := invI6_nonneg p
  have ha4_nn : (0 : K) ≤ a * a * a * a := by
    have h := OrderedRing.mul_nonneg (sq_nonneg a) (sq_nonneg a)
    have heq : a * a * a * a = (a * a) * (a * a) := by grind
    rw [heq]; exact h
  have h90 : (0 : K) < (90 : K) := by grind
  have hextra : (0 : K) ≤ ((4 : K) / 3) * (a * a * a * a / 90) * invI6 p :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h43 (div_nonneg_of_pos ha4_nn h90)) hi6_nn
  constructor <;> grind

end SymanzikStencils

end HypercubicSymanzik
