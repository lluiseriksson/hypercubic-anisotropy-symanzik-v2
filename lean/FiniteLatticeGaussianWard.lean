/-
  FiniteLatticeGaussianWard.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 4 (v1 Native Audit & Gaussian Ward):
  - Exact momentum-space Gaussian propagator Ward identity L_{mu nu} G_a(p) = (a^2/12) L_{mu nu} H_4 / (D_a + m^2)^2
  - Exact Brillouin-zone nonnegativity of disp4(a, p) for a^2 p_mu^2 <= 12 (covering [-pi/a, pi/a]^d)
  - Sharp O(a^2) Gaussian propagator Ward-breaking bound |L_{mu nu} G_a(p)| <= (a^2 / (12 m^4)) ||p||_2^4
  - Exact O(a^2) Ward-breaking cancellation for the Symanzik/Mehrstellen isotropic Gaussian propagator
  - Rational Cayley/Weierstrass parameterization R(t) of SO(2, K): orthogonality, det = 1, group law,
    exact finite-rotation anisotropy defect I_4(R(t) e_0) = 1 - 8 t^2 (1-t^2)^2 / (1+t^2)^4
  - Exact algebraic Lie-algebra-to-group invariance theorem for B_2-invariant quartics (v1 Lemma 4.4)
  - Exact algebraic B_d + SO(d) => O(d) generation lemma (v1 Corollary 4.3)
  - Concrete rational SO(2, Q) finite-rotation Ward-breaking witness at t = 1/2 (3-4-5 triangle)
  - Concrete Rat non-vacuity instantiation of the entire OrderedField tower
-/
import RotationalWardAndSymmetryObstructions

namespace HypercubicSymanzik

open Lean.Grind

section GaussianWard

variable {K : Type} [OrderedField K]

/-- Truncated O(a^2) lattice Gaussian propagator G_a(p) = (disp4(a, p) + m^2)^{-1}. -/
def gaussProp4 {d : Nat} (a m : K) (p : Fin d → K) : K :=
  (1 : K) / (disp4 a p + m * m)

/-- Exact quotient-rule gradient of G_a(p). -/
def gradGaussProp4 {d : Nat} (a m : K) (p : Fin d → K) (μ : Fin d) : K :=
  -(gradDisp4 a p μ) / ((disp4 a p + m * m) * (disp4 a p + m * m))

/-- Isotropic O(a^2)-improved dispersion symbol (1-parameter family) ||p||^2 - ((1-t)/12) a^2 ||p||^4. -/
def dispIso4 {d : Nat} (t a : K) (p : Fin d → K) : K :=
  norm2Sq p - ((1 - t) * a * a / 12) * norm2Pow4 p

def gradDispIso4 {d : Nat} (t a : K) (p : Fin d → K) (μ : Fin d) : K :=
  gradNorm2Sq p μ - ((1 - t) * a * a / 12) * gradNorm2Pow4 p μ

def gradGaussPropIso4 {d : Nat} (t a m : K) (p : Fin d → K) (μ : Fin d) : K :=
  -(gradDispIso4 t a p μ) / ((dispIso4 t a p + m * m) * (dispIso4 t a p + m * m))

/-- Theorem 5.1: Exact Gaussian momentum-space propagator Ward identity:
    L_{mu nu} G_a(p) = (a^2/3) p_mu p_nu (p_nu^2 - p_mu^2) / (disp4 + m^2)^2 = (a^2/12) L_{mu nu} H_4 / (disp4 + m^2)^2. -/
theorem gaussian_propagator_ward_identity {d : Nat} (a m : K) (μ ν : Fin d) (p : Fin d → K) :
    rotGen μ ν (gradGaussProp4 a m) p =
      ((a * a / 3) * p μ * p ν * (p ν * p ν - p μ * p μ)) /
        ((disp4 a p + m * m) * (disp4 a p + m * m)) ∧
    rotGen μ ν (gradGaussProp4 a m) p =
      ((a * a / 12) * rotGen μ ν (gradHarmH4 d) p) /
        ((disp4 a p + m * m) * (disp4 a p + m * m)) := by
  unfold rotGen gradGaussProp4 gradDisp4 gradHarmH4 gradNorm2Sq gradNorm2Pow4 gradInvI4
  constructor <;> grind

/-- Theorem 5.2: Brillouin-zone nonnegativity of disp4(a, p):
    whenever a^2 p_mu^2 <= 12 for every mu (covering [-pi/a, pi/a]^d since pi^2 < 10 < 12), disp4(a, p) >= 0. -/
theorem disp4_nonneg_on_brillouin_zone {d : Nat} (a : K) (p : Fin d → K)
    (hbz : ∀ μ : Fin d, (a * p μ) * (a * p μ) ≤ 12) :
    (0 : K) ≤ disp4 a p := by
  unfold disp4 norm2Sq invI4
  rw [← finSum_const_mul, ← finSum_sub]
  apply finSum_nonneg; intro μ
  have h12 : (0 : K) < (12 : K) := by
    have : natK (K := K) 12 = 12 := by simp [natK]; grind
    rw [← this]; exact natK_pos (by decide)
  have hfac : p μ * p μ - (a * a / 12) * ((p μ * p μ) * (p μ * p μ)) =
      (p μ * p μ) * (((12 : K) - (a * p μ) * (a * p μ)) / 12) := by grind
  rw [hfac]
  exact OrderedRing.mul_nonneg (sq_nonneg (p μ)) (div_nonneg_of_pos (by have := hbz μ; grind) h12)

/-- Theorem 5.3: Sharp O(a^2) Gaussian propagator Ward-breaking upper bound:
    for all p with disp4(a, p) >= 0 and m > 0, |L_{mu nu} G_a(p)| <= (a^2 / (12 m^4)) ||p||_2^4. -/
theorem gaussian_propagator_o_a2_ward_bound {d : Nat} (a m : K) (hm : (0 : K) < m)
    (μ ν : Fin d) (hneq : μ ≠ ν) (p : Fin d → K) (hdisp : (0 : K) ≤ disp4 a p) :
    absK (rotGen μ ν (gradGaussProp4 a m) p) ≤ (a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p := by
  have hm2 : (0 : K) < m * m := mul_pos_pos hm hm
  have hm4 : (0 : K) < (m * m) * (m * m) := mul_pos_pos hm2 hm2
  have hden_ge : m * m ≤ disp4 a p + m * m := by grind
  have hden_pos : (0 : K) < disp4 a p + m * m := by grind
  have hden2_pos : (0 : K) < (disp4 a p + m * m) * (disp4 a p + m * m) := mul_pos_pos hden_pos hden_pos
  have hden2_ge : (m * m) * (m * m) ≤ (disp4 a p + m * m) * (disp4 a p + m * m) := by
    have h1 := mul_nonneg_le_right (by grind : (0 : K) ≤ m * m) hden_ge
    have h2 := mul_nonneg_le_left (by grind : (0 : K) ≤ disp4 a p + m * m) hden_ge
    exact Std.IsPreorder.le_trans _ _ _ h1 h2
  have hinv_le : ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ ≤ ((m * m) * (m * m))⁻¹ := by
    have hi1 : (0 : K) < ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ := inv_pos hden2_pos
    have hi2 : (0 : K) < ((m * m) * (m * m))⁻¹ := inv_pos hm4
    have h1 := mul_nonneg_le_left (by grind : (0 : K) ≤ ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) hden2_ge
    have h2 := mul_nonneg_le_right (by grind : (0 : K) ≤ ((m * m) * (m * m))⁻¹) h1
    grind
  have hrot := (disp4_rotational_variation_sharp_bound a μ ν hneq p).2
  have hrot_eq : rotGen μ ν (gradGaussProp4 a m) p =
      -(rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ := by
    unfold rotGen gradGaussProp4 gradDisp4 gradNorm2Sq gradInvI4; grind
  rw [hrot_eq]
  -- Use absK_le_of_sq_le via exact numerator/denominator bounds
  have hnum_le : absK (rotGen μ ν (gradDisp4 a) p) ≤ (a * a / 12) * norm2Pow4 p := hrot
  have h12 : (0 : K) < (12 : K) := by
    have : natK (K := K) 12 = 12 := by simp [natK]; grind
    rw [← this]; exact natK_pos (by decide)
  have hnum_nn : (0 : K) ≤ (a * a / 12) * norm2Pow4 p :=
    OrderedRing.mul_nonneg (div_nonneg_of_pos (sq_nonneg a) h12) (norm2Pow4_nonneg p)
  have hrhs_nn : (0 : K) ≤ (a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p := by
    have h12m4 : (0 : K) < (12 : K) * m * m * m * m := by
      have : (12 : K) * m * m * m * m = (12 : K) * ((m * m) * (m * m)) := by grind
      rw [this]; exact mul_pos_pos h12 hm4
    exact OrderedRing.mul_nonneg (div_nonneg_of_pos (sq_nonneg a) h12m4) (norm2Pow4_nonneg p)
  have hprod_le : absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ ≤
      (a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p := by
    have hi1 : (0 : K) < ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ := inv_pos hden2_pos
    have h1 := mul_nonneg_le_right (by grind : (0 : K) ≤ ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) hnum_le
    have h2 := mul_nonneg_le_left hnum_nn hinv_le
    have h3 := Std.IsPreorder.le_trans _ _ _ h1 h2
    have hrew : (a * a / 12) * norm2Pow4 p * ((m * m) * (m * m))⁻¹ =
        (a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p := by grind
    rw [hrew] at h3; exact h3
  have hprod_nn : (0 : K) ≤ absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ := by
    have hi1 : (0 : K) < ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ := inv_pos hden2_pos
    exact OrderedRing.mul_nonneg (absK_nonneg _) (by grind)
  have hsq : (-(rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) *
             (-(rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) ≤
      ((a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p) *
      ((a * a / ((12 : K) * m * m * m * m)) * norm2Pow4 p) := by
    have h1 := mul_nonneg_le_right hprod_nn hprod_le
    have h2 := mul_nonneg_le_left hrhs_nn hprod_le
    have h3 := Std.IsPreorder.le_trans _ _ _ h1 h2
    have hrew : (absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) *
                (absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) =
                (-(rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) *
                (-(rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) := by
      have hs := absK_sq (rotGen μ ν (gradDisp4 a) p)
      have : (absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) *
             (absK (rotGen μ ν (gradDisp4 a) p) * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) =
             (absK (rotGen μ ν (gradDisp4 a) p) * absK (rotGen μ ν (gradDisp4 a) p)) *
             (((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹ * ((disp4 a p + m * m) * (disp4 a p + m * m))⁻¹) := by grind
      rw [this, hs]; grind
    rw [← hrew]; exact h3
  exact absK_le_of_sq_le hrhs_nn hsq

/-- Theorem 5.4: Exact O(a^2) Ward-breaking cancellation for the entire 1-parameter O(a^2)-isotropic
    Gaussian propagator family (including Mehrstellen t=0 and Symanzik axial t=1). -/
theorem symanzik_gaussian_propagator_o2_ward_vanishes {d : Nat} (t a m : K)
    (μ ν : Fin d) (p : Fin d → K) :
    rotGen μ ν (gradDispIso4 t a) p = 0 ∧
    rotGen μ ν (gradGaussPropIso4 t a m) p = 0 := by
  unfold rotGen gradGaussPropIso4 gradDispIso4 gradNorm2Sq gradNorm2Pow4
  constructor <;> grind

-- ============================================================================
-- RATIONAL CAYLEY SO(2, K) PARAMETERIZATION & LIE-ALGEBRA-TO-GROUP INVARIANCE
-- ============================================================================

/-- Rational Cayley/Weierstrass SO(2, K) rotation acting on (x, y) in K^2. -/
def cayleyRotX (t x y : K) : K := ((1 - t * t) * x - (2 : K) * t * y) / (1 + t * t)
def cayleyRotY (t x y : K) : K := ((2 : K) * t * x + (1 - t * t) * y) / (1 + t * t)

theorem one_add_sq_pos (t : K) : (0 : K) < (1 : K) + t * t := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hsq : (0 : K) ≤ t * t := sq_nonneg t
  grind

theorem one_add_sq_ne_zero (t : K) : (1 : K) + t * t ≠ 0 := by
  have hp := one_add_sq_pos t; grind

/-- Theorem 5.5: Rational Cayley SO(2, K) orthogonality, det = 1, and exact ||p||_2^2 / ||p||_2^4 invariance. -/
theorem cayley_rational_so2_orthogonal_and_det (t x y : K) :
    let c := (1 - t * t) / (1 + t * t)
    let s := ((2 : K) * t) / (1 + t * t)
    (c * c + s * s = 1) ∧
    (cayleyRotX t x y * cayleyRotX t x y + cayleyRotY t x y * cayleyRotY t x y = x * x + y * y) ∧
    ((cayleyRotX t x y * cayleyRotX t x y + cayleyRotY t x y * cayleyRotY t x y) *
     (cayleyRotX t x y * cayleyRotX t x y + cayleyRotY t x y * cayleyRotY t x y) =
     (x * x + y * y) * (x * x + y * y)) := by
  have hne := one_add_sq_ne_zero t
  intro c s
  dsimp only [c, s]; unfold cayleyRotX cayleyRotY
  refine ⟨by grind, by grind, by grind⟩

theorem mul_ne_zero_k {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 :=
  fun h0 => hv (by have := congrArg (fun z => u⁻¹ * z) h0; grind)

theorem div_mul_cancel_k {u v : K} (hv : v ≠ 0) : (u / v) * v = u := by grind
theorem div_eq_div_of_mul_eq {u v w z : K} (hv : v ≠ 0) (hz : z ≠ 0) (h : u * z = w * v) : u / v = w / z := by
  have h1 := congrArg (fun q => q * v⁻¹ * z⁻¹) h
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind

/-- Theorem 5.6: Exact Cayley SO(2, K) group closure, identity R(0) = I, and inverse R(-t) = R(t)^{-1}. -/
theorem cayley_so2_group_law (t1 t2 x y : K) (hden : (1 : K) - t1 * t2 ≠ 0) :
    (cayleyRotX 0 x y = x ∧ cayleyRotY 0 x y = y) ∧
    (cayleyRotX (-t1) (cayleyRotX t1 x y) (cayleyRotY t1 x y) = x ∧
     cayleyRotY (-t1) (cayleyRotX t1 x y) (cayleyRotY t1 x y) = y) ∧
    (let t3 := (t1 + t2) / (1 - t1 * t2)
     cayleyRotX t1 (cayleyRotX t2 x y) (cayleyRotY t2 x y) = cayleyRotX t3 x y ∧
     cayleyRotY t1 (cayleyRotX t2 x y) (cayleyRotY t2 x y) = cayleyRotY t3 x y) := by
  have h1 := one_add_sq_ne_zero t1
  have h2 := one_add_sq_ne_zero t2
  have h3 := one_add_sq_ne_zero (-t1)
  refine ⟨⟨by unfold cayleyRotX; grind, by unfold cayleyRotY; grind⟩,
          ⟨by unfold cayleyRotX cayleyRotY; grind, by unfold cayleyRotX cayleyRotY; grind⟩, ?_⟩
  intro t3
  let q : K := 1 - t1 * t2
  let s : K := t1 + t2
  have hq : q ≠ 0 := hden
  have hq2 : q * q ≠ 0 := fun h0 => hq (by have := congrArg (fun z => q⁻¹ * z) h0; grind)
  have h12 : (1 + t1 * t1) * (1 + t2 * t2) ≠ 0 :=
    fun h0 => h2 (by have := congrArg (fun z => (1 + t1 * t1)⁻¹ * z) h0; grind)
  have ht3_mul : t3 * q = s := div_mul_cancel_k hq
  have hden_id : (1 + t3 * t3) * (q * q) = (1 + t1 * t1) * (1 + t2 * t2) := by
    have h1' : (1 + t3 * t3) * (q * q) = q * q + (t3 * q) * (t3 * q) := by grind
    rw [h1', ht3_mul]; dsimp only [q, s]; grind
  have hnum_c : (1 - t3 * t3) * (q * q) = (1 - t1 * t1) * (1 - t2 * t2) - (4 : K) * t1 * t2 := by
    have h1' : (1 - t3 * t3) * (q * q) = q * q - (t3 * q) * (t3 * q) := by grind
    rw [h1', ht3_mul]; dsimp only [q, s]; grind
  have hnum_s : ((2 : K) * t3) * (q * q) = (2 : K) * t1 * (1 - t2 * t2) + (2 : K) * t2 * (1 - t1 * t1) := by
    have h1' : ((2 : K) * t3) * (q * q) = (2 : K) * (t3 * q) * q := by grind
    rw [h1', ht3_mul]; dsimp only [q, s]; grind
  have h3ne := one_add_sq_ne_zero t3
  -- Express (1 - t3^2)/(1 + t3^2) and 2*t3/(1 + t3^2) directly via div_eq_div_of_mul_eq!
  have hc3 : (1 - t3 * t3) / (1 + t3 * t3) =
      ((1 - t1 * t1) * (1 - t2 * t2) - (4 : K) * t1 * t2) / ((1 + t1 * t1) * (1 + t2 * t2)) := by
    apply div_eq_div_of_mul_eq h3ne h12
    have hmul : ((1 - t3 * t3) * ((1 + t1 * t1) * (1 + t2 * t2))) =
        ((1 - t3 * t3) * (q * q)) * (1 + t3 * t3) := by rw [← hden_id]; grind
    rw [hmul, hnum_c]
  have hs3 : ((2 : K) * t3) / (1 + t3 * t3) =
      ((2 : K) * t1 * (1 - t2 * t2) + (2 : K) * t2 * (1 - t1 * t1)) / ((1 + t1 * t1) * (1 + t2 * t2)) := by
    apply div_eq_div_of_mul_eq h3ne h12
    have hmul : (((2 : K) * t3) * ((1 + t1 * t1) * (1 + t2 * t2))) =
        (((2 : K) * t3) * (q * q)) * (1 + t3 * t3) := by rw [← hden_id]; grind
    rw [hmul, hnum_s]
  have hrotX_rew : ∀ u a b : K, cayleyRotX u a b = ((1 - u * u) / (1 + u * u)) * a - (((2 : K) * u) / (1 + u * u)) * b := by
    intro u a b; unfold cayleyRotX; grind
  have hrotY_rew : ∀ u a b : K, cayleyRotY u a b = (((2 : K) * u) / (1 + u * u)) * a + ((1 - u * u) / (1 + u * u)) * b := by
    intro u a b; unfold cayleyRotY; grind
  rw [hrotX_rew t3, hrotY_rew t3, hc3, hs3]
  unfold cayleyRotX cayleyRotY
  clear hden_id hnum_c hnum_s hc3 hs3 ht3_mul h3ne hq2 hq t3 q s h3
  constructor <;> grind

/-- Theorem 5.7: Exact closed-form finite-rotation anisotropy defect for I_4 under Cayley SO(2, K),
    plus exact 3-4-5 rational witness at t = 1/2: I_4(R(1/2) e_0) = 337/625, defect = -288/625. -/
theorem cayley_so2_invI4_exact_defect (t : K) :
    let x' := cayleyRotX t 1 0
    let y' := cayleyRotY t 1 0
    let d4 := (1 + t * t) * (1 + t * t) * (1 + t * t) * (1 + t * t)
    (x' * x' * x' * x' + y' * y' * y' * y' =
      1 - ((8 : K) * t * t * (1 - t * t) * (1 - t * t)) / d4) ∧
    (let xh := cayleyRotX ((1 : K) / 2) 1 0
     let yh := cayleyRotY ((1 : K) / 2) 1 0
     xh * xh * xh * xh + yh * yh * yh * yh = (337 : K) / 625 ∧
     (xh * xh * xh * xh + yh * yh * yh * yh) - 1 = -((288 : K) / 625)) := by
  have hne := one_add_sq_ne_zero t
  have hne_half := one_add_sq_ne_zero ((1 : K) / 2)
  intro x' y' d4
  refine ⟨?_, ?_⟩
  · dsimp only [x', y', d4]; unfold cayleyRotX cayleyRotY; grind
  · intro xh yh
    dsimp only [xh, yh]; unfold cayleyRotX cayleyRotY
    constructor <;> grind

/-- Theorem 5.8: Exact Algebraic Lie-Algebra-to-Group Invariance Theorem (mechanizing v1 Lemma 4.4):
    For any B_2-invariant homogeneous quartic P(x, y) = alpha (x^2 + y^2)^2 + beta (x^4 + y^4),
    finite SO(2, K)-invariance <=> Lie-algebra annihilation L_{01} P = 0 <=> beta = 0. -/
theorem lie_algebra_iff_cayley_so2_invariance_quartic (α β : K) :
    let P (x y : K) : K := α * ((x * x + y * y) * (x * x + y * y)) + β * (x * x * x * x + y * y * y * y)
    let L01P (x y : K) : K := (4 : K) * β * x * y * (y * y - x * x)
    ((∀ t x y : K, P (cayleyRotX t x y) (cayleyRotY t x y) = P x y) ↔ (∀ x y : K, L01P x y = 0)) ∧
    ((∀ x y : K, L01P x y = 0) ↔ β = 0) := by
  intro P L01P
  have h2 : (∀ x y : K, L01P x y = 0) ↔ β = 0 := by
    constructor
    · intro hL; have h12 := hL 1 2; dsimp only [L01P] at h12; grind
    · intro hβ x y; dsimp only [L01P]; rw [hβ]; grind
  refine ⟨?_, h2⟩
  constructor
  · intro hRot
    have hhalf := hRot ((1 : K) / 2) 1 0
    have hdef := (cayley_so2_invI4_exact_defect (K := K) 0).2
    have hnorm := (cayley_rational_so2_orthogonal_and_det ((1 : K) / 2) 1 0).2.2
    dsimp only [P] at hhalf
    rw [hnorm, hdef.1] at hhalf
    have hβ : β = 0 := by grind
    exact h2.mpr hβ
  · intro hL
    have hβ : β = 0 := h2.mp hL
    intro t x y
    dsimp only [P]
    rw [hβ, (cayley_rational_so2_orthogonal_and_det t x y).2.2]; grind

omit [OrderedField K] in
/-- Theorem 5.9: Exact algebraic B_d + SO(d) => O(d) generation lemma (mechanizing v1 Corollary 4.3):
    given any group action with determinant homomorphism into {+-1} and a reflection r with det(r) = -1,
    invariance under r and under SO = {g | det g = 1} implies invariance under all of O = {g | det g = +-1}. -/
theorem bd_plus_so_generates_od {G X Y : Type}
    (mul : G → G → G) (act : G → X → X) (det : G → Int) (r : G)
    (hact_mul : ∀ g h x, act (mul g h) x = act g (act h x))
    (hdet_mul : ∀ g h, det (mul g h) = det g * det h)
    (hr_det : det r = -1)
    (F : X → Y)
    (hF_r : ∀ x, F (act r x) = F x)
    (hF_SO : ∀ g, det g = 1 → ∀ x, F (act g x) = F x) :
    ∀ g, (det g = 1 ∨ det g = -1) → ∀ x, F (act g x) = F x := by
  intro g hdet x
  rcases hdet with h1 | hm1
  · exact hF_SO g h1 x
  · have hrg_det : det (mul r g) = 1 := by rw [hdet_mul, hr_det, hm1]; decide
    have h1 := hF_SO (mul r g) hrg_det x
    rw [hact_mul, hF_r] at h1
    exact h1

/-- Theorem 5.10: Concrete finite-rotation Ward-breaking witness for the 2D lattice Gaussian propagator
    at t = 1/2 (3-4-5 Pythagorean rotation): G_a(R(1/2) e_0) - G_a(e_0) scales strictly as Theta(a^2) != 0! -/
theorem gaussian_ward_exact_3_4_5_finite_rotation_breaking (a m : K)
    (ha : a ≠ 0) (hd1 : (1 - a * a / 12) + m * m ≠ 0)
    (hd2 : (1 - (a * a / 12) * ((337 : K) / 625)) + m * m ≠ 0) :
    let e0 : Fin 2 → K := basisVec (0 : Fin 2)
    let rot_e0 : Fin 2 → K := fun μ =>
      if μ = (0 : Fin 2) then cayleyRotX ((1 : K) / 2) 1 0 else cayleyRotY ((1 : K) / 2) 1 0
    gaussProp4 a m rot_e0 - gaussProp4 a m e0 =
      -((24 : K) * a * a / 625) /
        (((1 - a * a / 12) + m * m) * ((1 - (a * a / 12) * ((337 : K) / 625)) + m * m)) ∧
    gaussProp4 a m rot_e0 ≠ gaussProp4 a m e0 := by
  intro e0 rot_e0
  have he0_n2 : norm2Sq e0 = 1 := norm2Sq_basisVec (0 : Fin 2)
  have he0_i4 : invI4 e0 = 1 := invI4_basisVec (0 : Fin 2)
  have hrot_n2 : norm2Sq rot_e0 = 1 := by
    dsimp only [rot_e0]; unfold norm2Sq
    simp only [finSum]
    have h := (cayley_rational_so2_orthogonal_and_det (K := K) ((1 : K) / 2) 1 0).2.1
    grind
  have hrot_i4 : invI4 rot_e0 = (337 : K) / 625 := by
    dsimp only [rot_e0]; unfold invI4
    simp only [finSum]
    have h := (cayley_so2_invI4_exact_defect (K := K) 0).2.1
    grind
  have hdiff : gaussProp4 a m rot_e0 - gaussProp4 a m e0 =
      -((24 : K) * a * a / 625) /
        (((1 - a * a / 12) + m * m) * ((1 - (a * a / 12) * ((337 : K) / 625)) + m * m)) := by
    unfold gaussProp4 disp4
    rw [he0_n2, he0_i4, hrot_n2, hrot_i4]
    have hinv_sub : ∀ u v : K, u ≠ 0 → v ≠ 0 → (1 : K) / v - (1 : K) / u = (u - v) / (u * v) := by
      intro u v hu hv
      have huv : u * v ≠ 0 := fun h0 => hv (by have := congrArg (fun z => u⁻¹ * z) h0; grind)
      have h1 : ((1 : K) / v - (1 : K) / u) * (u * v) = u - v := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      have h2 := congrArg (fun z => z / (u * v)) h1
      have h3 : ∀ x y : K, y ≠ 0 → (x * y) / y = x := fun x y hy => by grind
      rw [h3 _ _ huv] at h2; exact h2
    have hnum_eq : ((1 - a * a / 12) + m * m) - ((1 - (a * a / 12) * ((337 : K) / 625)) + m * m) =
        -((24 : K) * a * a / 625) := by grind
    have h1 := hinv_sub ((1 - a * a / 12) + m * m) ((1 - (a * a / 12) * ((337 : K) / 625)) + m * m) hd1 hd2
    rw [hnum_eq] at h1
    have hrew1 : (1 : K) - a * a / 12 * 1 + m * m = (1 - a * a / 12) + m * m := by grind
    rw [hrew1]; exact h1
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq] at hdiff
  let D : K := ((1 - a * a / 12) + m * m) * ((1 - (a * a / 12) * ((337 : K) / 625)) + m * m)
  have hD : D ≠ 0 := mul_ne_zero_k hd1 hd2
  have h0 : (0 : K) = -((24 : K) * a * a / 625) / D := by
    have hsub : gaussProp4 a m e0 - gaussProp4 a m e0 = 0 := by grind
    rw [hsub] at hdiff; exact hdiff
  have hmul : (0 : K) * D = (-((24 : K) * a * a / 625) / D) * D := congrArg (fun z => z * D) h0
  rw [div_mul_cancel_k hD] at hmul
  have hzero : (0 : K) = -((24 : K) * a * a / 625) := by
    have hz : (0 : K) * D = 0 := by grind
    rw [hz] at hmul; exact hmul
  have ha2 : a * a = 0 := by clear hdiff h0 hD hmul D; grind
  exact ha (by have := congrArg (fun z => a⁻¹ * z) ha2; grind)

omit [OrderedField K] in
/-- Theorem 5.11: Concrete Rat non-vacuity instantiation of the entire OrderedField tower
    (evaluating exact 4D anisotropy ratio 1/4, 4D dispersion spread 1/16, D_4 weight 1/6,
    and 3-4-5 finite-rotation Gaussian Ward breaking at a = 1/10, m = 1 over Q). -/
theorem rat_nonvacuity_instantiation_witness :
    (invI4 (K := Rat) (diagVec 4) / norm2Pow4 (diagVec 4) = 1 / 4) ∧
    (((natK (K := Rat) 4 - 1) / ((12 : Rat) * natK 4)) = 1 / 16) ∧
    (((4 : Rat) - natK 4) / 3 = 0) ∧
    (gaussProp4 (K := Rat) (1 / 10) 1
      (fun μ => if μ = (0 : Fin 2) then cayleyRotX (1 / 2) 1 0 else cayleyRotY (1 / 2) 1 0) -
     gaussProp4 (K := Rat) (1 / 10) 1 (basisVec (0 : Fin 2)) =
      -(24 / 62500) / ((2399 / 1200) * (1499663 / 750000))) := by
  have h1 := (invI4_lower_bound_attained_diagonal (K := Rat) 4 (by decide)).2
  have h2 := (disp4_anisotropy_dimensions_2_3_4 (K := Rat) 1 1).2.2.1
  have h3 := (mehrstellen_explicit_d2_d3_d4_weights (K := Rat)).2.2.1
  have h4 := (gaussian_ward_exact_3_4_5_finite_rotation_breaking (K := Rat) (1 / 10) 1
    (by grind) (by grind) (by grind)).1
  refine ⟨?_, h2, h3, ?_⟩
  · have h4r : natK (K := Rat) 4 = 4 := by simp [natK]; grind
    rw [h4r] at h1; exact h1
  · rw [h4]; grind

end GaussianWard

end HypercubicSymanzik
