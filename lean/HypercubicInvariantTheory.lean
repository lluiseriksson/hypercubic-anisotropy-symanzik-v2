/-
  HypercubicInvariantTheory.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 1:
  - Linearly ordered fields K (bundled over Init's Lean.Grind.Field + OrderedRing, with verified Rat instance)
  - Exact Lagrange double-sum & Cauchy-Schwarz identities on K^d
  - Hyperoctahedral group B_d = (Z/2Z)^d \rtimes S_d action (sign flips and coordinate transpositions)
  - Every B_d-invariant quadratic form on K^d is strictly SO(d)-isotropic: Q(p) = c * ||p||_2^2
  - Every B_d-invariant symmetric quartic form lies in the 2D span of {||p||_2^4, I_4(p)}
  - Linear independence of {||p||_2^4, I_4(p)} for all d >= 2 (dim = 2 strictly)
  - Exact sharp extremal bounds 1/d <= I_4(p)/||p||_2^4 <= 1 with diagonal and axis attainment
  - Exact sharp sextic bounds 1/d^2 <= I_6(p)/||p||_2^6 <= 1
  - Canonical traceless hypercubic harmonic H_4(p) = I_4(p) - 3/(d+2) ||p||_2^4:
    exact harmonicity Delta_p H_4 = 0, exact extremal values (+1/2 and -1/4 in 4D),
    and SO(d) Lie-algebra annihilation of O(d) invariants vs. non-annihilation L_{mu nu} H_4 != 0
-/
import Std

namespace HypercubicSymanzik

open Lean.Grind

/-- Bundled linearly ordered field over Lean 4.36.0 Init (zero Mathlib, inhabited by Rat). -/
class OrderedField (K : Type) extends Field K, LE K, LT K, Std.IsLinearOrder K, Std.LawfulOrderLT K, OrderedRing K

instance : OrderedField Rat where

section OrderedFieldCore

variable {K : Type} [OrderedField K]

/-- Natural number cast into an ordered field K. -/
def natK : Nat → K
  | 0 => 0
  | n + 1 => natK n + 1

theorem natK_zero : natK (K := K) 0 = 0 := rfl
theorem natK_one : natK (K := K) 1 = 1 := by simp [natK]; grind
theorem natK_succ (n : Nat) : natK (K := K) (n + 1) = natK n + 1 := rfl

theorem natK_add (m n : Nat) : natK (K := K) (m + n) = natK m + natK n := by
  induction n with
  | zero => simp [natK]; grind
  | succ n ih => rw [Nat.add_succ, natK_succ, ih, natK_succ]; grind

theorem natK_mul (m n : Nat) : natK (K := K) (m * n) = natK m * natK n := by
  induction n with
  | zero => simp [natK]; grind
  | succ n ih => rw [Nat.mul_succ, natK_add, ih, natK_succ]; grind

theorem natK_nonneg (n : Nat) : (0 : K) ≤ natK n := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ n ih =>
    rw [natK_succ]
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind

theorem natK_pos {n : Nat} (hn : 0 < n) : (0 : K) < natK n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [natK_succ]
    have h1 : (0 : K) < 1 := OrderedRing.zero_lt_one
    have hk : (0 : K) ≤ natK k := natK_nonneg k
    grind

theorem natK_ne_zero {n : Nat} (hn : 0 < n) : natK (K := K) n ≠ 0 := by
  have hp : (0 : K) < natK n := natK_pos hn
  grind

theorem sq_nonneg (x : K) : (0 : K) ≤ x * x := by
  cases Std.IsLinearOrder.le_total (0 : K) x with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have h1 : (0 : K) ≤ -x := by grind
    have h2 : (0 : K) ≤ (-x) * (-x) := OrderedRing.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    rw [← h3]; exact h2

theorem mul_nonneg_le_left {a b c : K} (hc : (0 : K) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : K) ≤ b - a := by grind
  have h2 : (0 : K) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  have h3 : c * (b - a) = c * b - c * a := by grind
  grind

theorem mul_nonneg_le_right {a b c : K} (hc : (0 : K) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h1 := mul_nonneg_le_left hc hab
  have h2 : c * a = a * c := by grind
  have h3 : c * b = b * c := by grind
  grind

theorem mul_pos_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := by
  have hnn : (0 : K) ≤ a * b := OrderedRing.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := by
    intro h
    have ha' : a ≠ 0 := by grind
    have hb' : b ≠ 0 := by grind
    have : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    have hinv : a⁻¹ * a = 1 := by grind
    have : b = 0 := by
      calc b = 1 * b := by grind
      _ = (a⁻¹ * a) * b := by rw [hinv]
      _ = a⁻¹ * (a * b) := by grind
      _ = 0 := this
    exact hb' this
  grind

theorem inv_pos {a : K} (ha : (0 : K) < a) : (0 : K) < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  have h1 : a * a⁻¹ = 1 := by grind
  cases Std.IsLinearOrder.le_total (0 : K) a⁻¹ with
  | inl hle =>
    have hinv_ne : a⁻¹ ≠ 0 := by
      intro h0; rw [h0] at h1
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
    grind
  | inr hle =>
    have hneg : (0 : K) ≤ -a⁻¹ := by grind
    have hm : (0 : K) ≤ a * (-a⁻¹) := OrderedRing.mul_nonneg (by grind) hneg
    have h2 : a * (-a⁻¹) = -(a * a⁻¹) := by grind
    rw [h2, h1] at hm
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind

theorem div_nonneg_of_pos {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) : (0 : K) ≤ a / b := by
  have hdiv : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b
  rw [hdiv]
  exact OrderedRing.mul_nonneg ha (by have := inv_pos hb; grind)

theorem div_le_div_right_pos {a b c : K} (hab : a ≤ b) (hc : (0 : K) < c) : a / c ≤ b / c := by
  have h1 : a / c = a * c⁻¹ := Field.div_eq_mul_inv a c
  have h2 : b / c = b * c⁻¹ := Field.div_eq_mul_inv b c
  rw [h1, h2]
  exact mul_nonneg_le_right (by have := inv_pos hc; grind) hab

/-- Absolute value over an arbitrary linearly ordered field K. -/
noncomputable def absK (x : K) : K := by
  open Classical in exact if (0 : K) ≤ x then x else -x

theorem absK_nonneg (x : K) : (0 : K) ≤ absK x := by
  unfold absK
  by_cases h : (0 : K) ≤ x
  · simp [h]
  · simp only [h, ite_false]
    cases Std.IsLinearOrder.le_total (0 : K) x with
    | inl h0 => exact absurd h0 h
    | inr hle => grind

theorem absK_of_nonneg {x : K} (hx : (0 : K) ≤ x) : absK x = x := by
  unfold absK; simp [hx]

theorem absK_of_nonpos {x : K} (hx : x ≤ (0 : K)) : absK x = -x := by
  unfold absK
  by_cases h0 : (0 : K) ≤ x
  · have hxeq : x = 0 := Std.IsPartialOrder.le_antisymm _ _ hx h0
    simp [hxeq]; grind
  · simp [h0]

theorem absK_sq (x : K) : absK x * absK x = x * x := by
  cases Std.IsLinearOrder.le_total (0 : K) x with
  | inl hx => rw [absK_of_nonneg hx]
  | inr hx => rw [absK_of_nonpos hx]; grind

theorem absK_le_of_sq_le {x b : K} (hb : (0 : K) ≤ b) (hsq : x * x ≤ b * b) : absK x ≤ b := by
  cases Std.IsLinearOrder.le_total (absK x) b with
  | inl h => exact h
  | inr h =>
    have hax : (0 : K) ≤ absK x := absK_nonneg x
    have h1 : (0 : K) ≤ (absK x - b) * (absK x + b) :=
      OrderedRing.mul_nonneg (by grind) (by grind)
    have h2 : (absK x - b) * (absK x + b) = absK x * absK x - b * b := by grind
    rw [h2, absK_sq] at h1
    have heq : x * x = b * b := by grind
    have hprod : (absK x - b) * (absK x + b) = 0 := by rw [h2, absK_sq, heq]; grind
    cases Classical.em (absK x + b = 0) with
    | inl hsum => grind
    | inr hsum =>
      have hsub : absK x - b = 0 := by
        have := congrArg (fun z => z * (absK x + b)⁻¹) hprod; grind
      grind

/-- Finite sum over Fin d into K. -/
def finSum : {d : Nat} → (Fin d → K) → K
  | 0, _ => 0
  | d + 1, f => finSum (fun i : Fin d => f i.castSucc) + f (Fin.last d)

theorem finSum_zero (d : Nat) : finSum (K := K) (fun _ : Fin d => (0 : K)) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [finSum, ih]; grind

theorem finSum_congr {d : Nat} {f g : Fin d → K} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h (Fin.last d)]

theorem finSum_add {d : Nat} (f g : Fin d → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction d with
  | zero => simp only [finSum]; grind
  | succ d ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem finSum_neg {d : Nat} (f : Fin d → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction d with
  | zero => simp only [finSum]; grind
  | succ d ih => simp only [finSum]; rw [ih (fun i => f i.castSucc)]; grind

theorem finSum_sub {d : Nat} (f g : Fin d → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction d with
  | zero => simp only [finSum]; grind
  | succ d ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]; grind

theorem finSum_const_mul {d : Nat} (c : K) (f : Fin d → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction d with
  | zero => simp only [finSum]; grind
  | succ d ih => simp only [finSum]; rw [ih (fun i => f i.castSucc)]; grind

theorem finSum_mul_const {d : Nat} (f : Fin d → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  have h1 : finSum (fun i => f i * c) = finSum (fun i => c * f i) :=
    finSum_congr (fun i => by grind)
  rw [h1, finSum_const_mul]; grind

theorem finSum_const {d : Nat} (c : K) : finSum (fun _ : Fin d => c) = natK d * c := by
  induction d with
  | zero => simp only [finSum, natK]; grind
  | succ d ih => simp only [finSum, natK]; rw [ih]; grind

theorem finSum_nonneg {d : Nat} {f : Fin d → K} (h : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ finSum f := by
  induction d with
  | zero => exact Std.IsPreorder.le_refl 0
  | succ d ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last d)
    grind

theorem finSum_le_finSum {d : Nat} {f g : Fin d → K} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  have hnn : (0 : K) ≤ finSum (fun i => g i - f i) := finSum_nonneg (fun i => by have := h i; grind)
  rw [finSum_sub] at hnn; grind

theorem fin_castSucc_ne_last {d : Nat} (i : Fin d) : i.castSucc ≠ Fin.last d := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

theorem finSum_single {d : Nat} (k : Fin d) (v : K) :
    finSum (fun i : Fin d => if i = k then v else (0 : K)) = v := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    simp only [finSum]
    cases k using Fin.lastCases with
    | last =>
      have h0 : finSum (fun i : Fin d => if i.castSucc = Fin.last d then v else (0 : K)) = 0 := by
        rw [finSum_congr (g := fun _ : Fin d => (0 : K))]
        · exact finSum_zero d
        · intro i; simp [fin_castSucc_ne_last]
      rw [h0]; simp; grind
    | cast j =>
      have hlast : (if Fin.last d = j.castSucc then v else (0 : K)) = 0 := by
        simp [Ne.symm (fin_castSucc_ne_last j)]
      rw [hlast]
      have hcongr : finSum (fun i : Fin d => if i.castSucc = j.castSucc then v else (0 : K))
          = finSum (fun i : Fin d => if i = j then v else (0 : K)) := by
        apply finSum_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, this]
      rw [hcongr, ih j]; grind

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; symm; exact finSum_zero n
  | succ m ih => simp only [finSum]; rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_mul_finSum {m n : Nat} (f : Fin m → K) (g : Fin n → K) :
    finSum f * finSum g = finSum (fun i => finSum (fun j => f i * g j)) := by
  rw [← finSum_mul_const f (finSum g)]
  apply finSum_congr; intro i; exact (finSum_const_mul (f i) g).symm

/-- Transposition on Fin d. -/
def swapIdx {d : Nat} (i j : Fin d) (μ : Fin d) : Fin d :=
  if μ = i then j else if μ = j then i else μ

theorem finSum_swapIdx {d : Nat} (i j : Fin d) (f : Fin d → K) :
    finSum (fun μ => f (swapIdx i j μ)) = finSum f := by
  by_cases hij : i = j
  · subst hij
    apply finSum_congr; intro μ; unfold swapIdx; by_cases h : μ = i <;> simp [h]
  · have hdiff : finSum (fun μ => f (swapIdx i j μ) - f μ) = 0 := by
      have hdecomp : ∀ μ : Fin d, f (swapIdx i j μ) - f μ =
          (if μ = i then f j - f i else 0) + (if μ = j then f i - f j else 0) := by
        intro μ; unfold swapIdx
        by_cases h1 : μ = i
        · subst h1; simp [hij]; grind
        · by_cases h2 : μ = j
          · subst h2; simp [Ne.symm hij]; grind
          · simp [h1, h2]; grind
      rw [finSum_congr hdecomp, finSum_add, finSum_single i (f j - f i), finSum_single j (f i - f j)]
      grind
    rw [finSum_sub] at hdiff; grind

theorem finSum_two_support {d : Nat} {i j : Fin d} (hij : i ≠ j) (f : Fin d → K)
    (hsupp : ∀ μ, μ ≠ i → μ ≠ j → f μ = 0) :
    finSum f = f i + f j := by
  have hsplit : ∀ μ : Fin d, f μ = (if μ = i then f i else 0) + (if μ = j then f j else 0) := by
    intro μ
    by_cases h1 : μ = i
    · subst h1; simp [hij]; grind
    · by_cases h2 : μ = j
      · subst h2; simp [Ne.symm hij]; grind
      · simp [h1, h2, hsupp μ h1 h2]; grind
  rw [finSum_congr hsplit, finSum_add, finSum_single i _, finSum_single j _]

theorem finSum_three_support {d : Nat} {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin d → K)
    (hsupp : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → f μ = 0) :
    finSum f = f i + f j + f k := by
  have hsplit : ∀ μ : Fin d, f μ =
      (if μ = i then f i else 0) + (if μ = j then f j else 0) + (if μ = k then f k else 0) := by
    intro μ
    by_cases h1 : μ = i
    · subst h1; simp [hij, hik]; grind
    · by_cases h2 : μ = j
      · subst h2; simp [Ne.symm hij, hjk]; grind
      · by_cases h3 : μ = k
        · subst h3; simp [Ne.symm hik, Ne.symm hjk]; grind
        · simp [h1, h2, h3, hsupp μ h1 h2 h3]; grind
  rw [finSum_congr hsplit, finSum_add, finSum_add, finSum_single i _, finSum_single j _, finSum_single k _]

theorem finSum_four_support {d : Nat} {i j k l : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (f : Fin d → K) (hsupp : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → μ ≠ l → f μ = 0) :
    finSum f = f i + f j + f k + f l := by
  have hsplit : ∀ μ : Fin d, f μ =
      (if μ = i then f i else 0) + (if μ = j then f j else 0) +
      (if μ = k then f k else 0) + (if μ = l then f l else 0) := by
    intro μ
    by_cases h1 : μ = i
    · subst h1; simp [hij, hik, hil]; grind
    · by_cases h2 : μ = j
      · subst h2; simp [Ne.symm hij, hjk, hjl]; grind
      · by_cases h3 : μ = k
        · subst h3; simp [Ne.symm hik, Ne.symm hjk, hkl]; grind
        · by_cases h4 : μ = l
          · subst h4; simp [Ne.symm hil, Ne.symm hjl, Ne.symm hkl]; grind
          · simp [h1, h2, h3, h4, hsupp μ h1 h2 h3 h4]; grind
  rw [finSum_congr hsplit, finSum_add, finSum_add, finSum_add,
      finSum_single i _, finSum_single j _, finSum_single k _, finSum_single l _]

-- ============================================================================
-- PILLAR 1: HYPERCUBIC (B_d) INVARIANT THEORY & QUARTIC ANISOTROPY SHARP BOUNDS
-- ============================================================================

/-- Euclidean norm squared ||p||_2^2 = sum_mu p_mu^2. -/
def norm2Sq {d : Nat} (p : Fin d → K) : K :=
  finSum (fun μ => p μ * p μ)

/-- Fourth power of Euclidean norm ||p||_2^4. -/
def norm2Pow4 {d : Nat} (p : Fin d → K) : K :=
  norm2Sq p * norm2Sq p

/-- Sixth power of Euclidean norm ||p||_2^6. -/
def norm2Pow6 {d : Nat} (p : Fin d → K) : K :=
  norm2Sq p * norm2Pow4 p

/-- Hypercubic quartic anisotropy invariant I_4(p) = sum_mu p_mu^4. -/
def invI4 {d : Nat} (p : Fin d → K) : K :=
  finSum (fun μ => (p μ * p μ) * (p μ * p μ))

/-- Hypercubic sextic anisotropy invariant I_6(p) = sum_mu p_mu^6. -/
def invI6 {d : Nat} (p : Fin d → K) : K :=
  finSum (fun μ => (p μ * p μ) * (p μ * p μ) * (p μ * p μ))

/-- Canonical traceless spherical-harmonic degree-4 hypercubic invariant H_4(p). -/
def harmH4 (d : Nat) (p : Fin d → K) : K :=
  invI4 p - ((3 : K) / natK (d + 2)) * norm2Pow4 p

/-- Coordinate sign-flip generator sigma_i of B_d. -/
def signFlip {d : Nat} (i : Fin d) (p : Fin d → K) : Fin d → K :=
  fun μ => if μ = i then -p μ else p μ

/-- Coordinate transposition generator tau_{ij} of B_d. -/
def coordSwap {d : Nat} (i j : Fin d) (p : Fin d → K) : Fin d → K :=
  fun μ => p (swapIdx i j μ)

/-- Standard coordinate basis vector e_k in K^d. -/
def basisVec {d : Nat} (k : Fin d) : Fin d → K :=
  fun μ => if μ = k then 1 else 0

/-- Body-diagonal vector (1, ..., 1) in K^d. -/
def diagVec (d : Nat) : Fin d → K :=
  fun _ => 1

/-- Invariance under the hyperoctahedral group B_d = (Z/2Z)^d \rtimes S_d. -/
def IsBdInvariant {d : Nat} (f : (Fin d → K) → K) : Prop :=
  (∀ (i : Fin d) (p : Fin d → K), f (signFlip i p) = f p) ∧
  (∀ (i j : Fin d) (p : Fin d → K), f (coordSwap i j p) = f p)

theorem norm2Sq_nonneg {d : Nat} (p : Fin d → K) : (0 : K) ≤ norm2Sq p :=
  finSum_nonneg (fun μ => sq_nonneg (p μ))

theorem norm2Pow4_nonneg {d : Nat} (p : Fin d → K) : (0 : K) ≤ norm2Pow4 p :=
  OrderedRing.mul_nonneg (norm2Sq_nonneg p) (norm2Sq_nonneg p)

theorem invI4_nonneg {d : Nat} (p : Fin d → K) : (0 : K) ≤ invI4 p :=
  finSum_nonneg (fun μ => sq_nonneg (p μ * p μ))

theorem invI6_nonneg {d : Nat} (p : Fin d → K) : (0 : K) ≤ invI6 p :=
  finSum_nonneg (fun μ => OrderedRing.mul_nonneg (sq_nonneg (p μ * p μ)) (sq_nonneg (p μ)))

theorem norm2Sq_basisVec {d : Nat} (k : Fin d) : norm2Sq (K := K) (basisVec k) = 1 := by
  unfold norm2Sq basisVec
  rw [finSum_congr (g := fun μ => if μ = k then (1 : K) else 0)]
  · exact finSum_single k 1
  · intro μ; by_cases h : μ = k <;> simp [h] <;> grind

theorem invI4_basisVec {d : Nat} (k : Fin d) : invI4 (K := K) (basisVec k) = 1 := by
  unfold invI4 basisVec
  rw [finSum_congr (g := fun μ => if μ = k then (1 : K) else 0)]
  · exact finSum_single k 1
  · intro μ; by_cases h : μ = k <;> simp [h] <;> grind

theorem norm2Sq_diagVec (d : Nat) : norm2Sq (K := K) (diagVec d) = natK d := by
  unfold norm2Sq diagVec
  rw [finSum_congr (g := fun _ => (1 : K)) (fun _ => by grind), finSum_const]; grind

theorem invI4_diagVec (d : Nat) : invI4 (K := K) (diagVec d) = natK d := by
  unfold invI4 diagVec
  rw [finSum_congr (g := fun _ => (1 : K)) (fun _ => by grind), finSum_const]; grind

/-- Theorem 1.1: Exact Lagrange double-sum identity over any linearly ordered field K. -/
theorem lagrange_identity_fin {d : Nat} (a b : Fin d → K) :
    finSum (fun μ => finSum (fun ν => (a μ * b ν - a ν * b μ) * (a μ * b ν - a ν * b μ))) =
      (2 : K) * (finSum (fun μ => a μ * a μ) * finSum (fun ν => b ν * b ν) -
        finSum (fun μ => a μ * b μ) * finSum (fun ν => a ν * b ν)) := by
  have hexp : ∀ μ ν : Fin d,
      (a μ * b ν - a ν * b μ) * (a μ * b ν - a ν * b μ) =
      (a μ * a μ) * (b ν * b ν) + (a ν * a ν) * (b μ * b μ) -
      (2 : K) * ((a μ * b μ) * (a ν * b ν)) := fun μ ν => by grind
  rw [finSum_congr (fun μ => finSum_congr (fun ν => hexp μ ν))]
  rw [finSum_congr (fun μ => finSum_sub _ _), finSum_sub]
  rw [finSum_congr (fun μ => finSum_add _ _), finSum_add]
  have h1 : finSum (fun μ => finSum (fun ν => (a μ * a μ) * (b ν * b ν))) =
      finSum (fun μ => a μ * a μ) * finSum (fun ν => b ν * b ν) :=
    (finSum_mul_finSum (fun μ => a μ * a μ) (fun ν => b ν * b ν)).symm
  have h2 : finSum (fun μ => finSum (fun ν => (a ν * a ν) * (b μ * b μ))) =
      finSum (fun μ => a μ * a μ) * finSum (fun ν => b ν * b ν) := by
    rw [finSum_swap]
    exact (finSum_mul_finSum (fun ν => a ν * a ν) (fun μ => b μ * b μ)).symm
  have h3 : finSum (fun μ => finSum (fun ν => (2 : K) * ((a μ * b μ) * (a ν * b ν)))) =
      (2 : K) * (finSum (fun μ => a μ * b μ) * finSum (fun ν => a ν * b ν)) := by
    rw [finSum_congr (fun μ => finSum_const_mul (2 : K) _), finSum_const_mul, ← finSum_mul_finSum]
  rw [h1, h2, h3]; grind

/-- Theorem 1.2: Cauchy-Schwarz inequality on K^d. -/
theorem cauchy_schwarz_fin {d : Nat} (a b : Fin d → K) :
    finSum (fun μ => a μ * b μ) * finSum (fun μ => a μ * b μ) ≤
      finSum (fun μ => a μ * a μ) * finSum (fun μ => b μ * b μ) := by
  have hnn : (0 : K) ≤ finSum (fun μ => finSum (fun ν =>
      (a μ * b ν - a ν * b μ) * (a μ * b ν - a ν * b μ))) :=
    finSum_nonneg (fun μ => finSum_nonneg (fun ν => sq_nonneg _))
  rw [lagrange_identity_fin] at hnn
  have h2 : (0 : K) < (2 : K) := by
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have hdiv := div_nonneg_of_pos hnn h2
  grind

/-- Theorem 1.3: ||p||_2^2 is B_d-invariant. -/
theorem norm2Sq_bd_invariant {d : Nat} : IsBdInvariant (norm2Sq (K := K) (d := d)) := by
  constructor
  · intro i p; unfold norm2Sq signFlip
    apply finSum_congr; intro μ; by_cases h : μ = i <;> simp [h] <;> grind
  · intro i j p; unfold norm2Sq coordSwap; exact finSum_swapIdx i j (fun μ => p μ * p μ)

/-- Theorem 1.4: I_4(p) is B_d-invariant. -/
theorem invI4_bd_invariant {d : Nat} : IsBdInvariant (invI4 (K := K) (d := d)) := by
  constructor
  · intro i p; unfold invI4 signFlip
    apply finSum_congr; intro μ; by_cases h : μ = i <;> simp [h] <;> grind
  · intro i j p; unfold invI4 coordSwap
    exact finSum_swapIdx i j (fun μ => (p μ * p μ) * (p μ * p μ))

/-- Theorem 1.5: H_4(p) is B_d-invariant. -/
theorem harmH4_bd_invariant (d : Nat) : IsBdInvariant (harmH4 (K := K) d) := by
  constructor
  · intro i p; unfold harmH4 norm2Pow4
    rw [invI4_bd_invariant.1 i p, norm2Sq_bd_invariant.1 i p]
  · intro i j p; unfold harmH4 norm2Pow4
    rw [invI4_bd_invariant.2 i j p, norm2Sq_bd_invariant.2 i j p]

/-- Quadratic form associated with a symmetric matrix A on K^d. -/
def quadForm {d : Nat} (A : Fin d → Fin d → K) (p : Fin d → K) : K :=
  finSum (fun i => finSum (fun j => A i j * p i * p j))

theorem quadForm_basisVec {d : Nat} (A : Fin d → Fin d → K) (k : Fin d) :
    quadForm A (basisVec k) = A k k := by
  unfold quadForm basisVec
  have h1 : ∀ i : Fin d, finSum (fun j : Fin d =>
      A i j * (if i = k then (1 : K) else 0) * (if j = k then (1 : K) else 0)) =
      if i = k then A k k else 0 := by
    intro i
    by_cases hi : i = k
    · subst hi
      rw [finSum_congr (g := fun j => if j = i then A i i else 0)]
      · simp; exact finSum_single i (A i i)
      · intro j; by_cases hj : j = i <;> simp [hj] <;> grind
    · rw [finSum_congr (g := fun _ => (0 : K)) (fun j => by simp [hi]; grind), finSum_zero]
      simp [hi]
  rw [finSum_congr h1, finSum_single k (A k k)]

theorem quadForm_two_basis {d : Nat} (A : Fin d → Fin d → K) (hSym : ∀ i j, A i j = A j i)
    {a b : Fin d} (hab : a ≠ b) (s : K) :
    quadForm A (fun μ => (if μ = a then (1 : K) else 0) + (if μ = b then s else 0)) =
      A a a + (2 : K) * s * A a b + s * s * A b b := by
  unfold quadForm
  let v : Fin d → K := fun μ => (if μ = a then (1 : K) else 0) + (if μ = b then s else 0)
  have hva : v a = 1 := by simp [v, hab]; grind
  have hvb : v b = s := by simp [v, Ne.symm hab]; grind
  have hv0 : ∀ μ, μ ≠ a → μ ≠ b → v μ = 0 := by intro μ h1 h2; simp [v, h1, h2]; grind
  have hin : ∀ i : Fin d, finSum (fun j => A i j * v i * v j) =
      A i a * v i * v a + A i b * v i * v b := fun i =>
    finSum_two_support hab _ (fun j h1 h2 => by rw [hv0 j h1 h2]; grind)
  change finSum (fun i => finSum (fun j => A i j * v i * v j)) = _
  rw [finSum_congr hin]
  rw [finSum_two_support hab _ (fun i h1 h2 => by rw [hv0 i h1 h2]; grind)]
  rw [hva, hvb, hSym b a]; grind

/-- Theorem 1.6: Every B_d-invariant quadratic form on K^d is strictly SO(d)-isotropic: Q(p) = c * ||p||_2^2. -/
theorem quadratic_bd_invariant_is_isotropic {d : Nat} (hd : 0 < d)
    (A : Fin d → Fin d → K) (hSym : ∀ i j, A i j = A j i)
    (hInv : IsBdInvariant (quadForm A)) :
    (∀ i j : Fin d, i ≠ j → A i j = 0) ∧
    (∀ i : Fin d, A i i = A ⟨0, hd⟩ ⟨0, hd⟩) ∧
    (∀ p : Fin d → K, quadForm A p = A ⟨0, hd⟩ ⟨0, hd⟩ * norm2Sq p) := by
  have hoff : ∀ i j : Fin d, i ≠ j → A i j = 0 := by
    intro i j hij
    let pPlus : Fin d → K := fun μ => (if μ = i then 1 else 0) + (if μ = j then 1 else 0)
    let pMinus : Fin d → K := fun μ => (if μ = i then 1 else 0) + (if μ = j then -1 else 0)
    have hflip : signFlip j pPlus = pMinus := by
      funext μ; unfold signFlip; dsimp only [pPlus, pMinus]
      by_cases h1 : μ = j
      · subst h1; simp [Ne.symm hij]; grind
      · simp [h1]
    have heq : quadForm A pMinus = quadForm A pPlus := by
      rw [← hflip]; exact hInv.1 j pPlus
    rw [quadForm_two_basis A hSym hij (-1), quadForm_two_basis A hSym hij 1] at heq
    grind
  have hdiag : ∀ i : Fin d, A i i = A ⟨0, hd⟩ ⟨0, hd⟩ := by
    intro i
    have hswap : coordSwap i ⟨0, hd⟩ (basisVec (K := K) ⟨0, hd⟩) = basisVec (K := K) i := by
      funext μ; unfold coordSwap basisVec swapIdx
      by_cases h1 : μ = i
      · subst h1; simp
      · by_cases h2 : μ = ⟨0, hd⟩
        · subst h2; simp [Ne.symm h1]
        · simp [h1, h2]
    have heq := hInv.2 i ⟨0, hd⟩ (basisVec (K := K) ⟨0, hd⟩)
    rw [hswap, quadForm_basisVec, quadForm_basisVec] at heq
    exact heq
  refine ⟨hoff, hdiag, ?_⟩
  intro p
  unfold quadForm norm2Sq
  rw [← finSum_const_mul]
  apply finSum_congr; intro i
  have hrow : ∀ j : Fin d, A i j * p i * p j =
      if j = i then A ⟨0, hd⟩ ⟨0, hd⟩ * (p i * p i) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [hdiag j]; grind
    · simp [hji, hoff i j (Ne.symm hji)]; grind
  rw [finSum_congr hrow, finSum_single i _]

/-- Homogeneous quartic form associated with a 4-tensor T on K^d. -/
def quarticForm {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K) (p : Fin d → K) : K :=
  finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
    T a b c e * p a * p b * p c * p e))))

/-- Total symmetry of a 4-tensor T under all S_4 index permutations. -/
def IsSym4 {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K) : Prop :=
  (∀ a b c e, T a b c e = T b a c e) ∧
  (∀ a b c e, T a b c e = T a c b e) ∧
  (∀ a b c e, T a b c e = T a b e c)

omit [OrderedField K] in
theorem isSym4_perms {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T) :
    (∀ a b c e, T a b c e = T b a c e) ∧
    (∀ a b c e, T a b c e = T a c b e) ∧
    (∀ a b c e, T a b c e = T a b e c) ∧
    (∀ a b c e, T a b c e = T c b a e) ∧
    (∀ a b c e, T a b c e = T a e c b) ∧
    (∀ a b c e, T a b c e = T e b c a) := by
  rcases hS with ⟨h12, h23, h34⟩
  refine ⟨h12, h23, h34, ?_, ?_, ?_⟩
  · intro a b c e; rw [h12 a b c e, h23 b a c e, h12 b c a e]
  · intro a b c e; rw [h23 a b c e, h34 a c b e, h23 a c e b]
  · intro a b c e
    calc T a b c e = T c b a e := by rw [h12, h23, h12]
      _ = T c b e a := h34 c b a e
      _ = T e b c a := by rw [h12, h23, h12]

def countIdx {d : Nat} (k a b c e : Fin d) : Nat :=
  (if a = k then 1 else 0) + (if b = k then 1 else 0) +
  (if c = k then 1 else 0) + (if e = k then 1 else 0)

def paritySign (n : Nat) : K :=
  if n % 2 = 0 then 1 else -1

/-- 6-step adjacent-swap sorting network on 4-tuples of Fin d (by .val). -/
def step12 {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) : Fin d × Fin d × Fin d × Fin d :=
  let (a, b, c, e) := q; if a.val ≤ b.val then (a, b, c, e) else (b, a, c, e)
def step23 {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) : Fin d × Fin d × Fin d × Fin d :=
  let (a, b, c, e) := q; if b.val ≤ c.val then (a, b, c, e) else (a, c, b, e)
def step34 {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) : Fin d × Fin d × Fin d × Fin d :=
  let (a, b, c, e) := q; if c.val ≤ e.val then (a, b, c, e) else (a, b, e, c)

def sort4 {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) : Fin d × Fin d × Fin d × Fin d :=
  step12 (step23 (step12 (step34 (step23 (step12 q)))))

omit [OrderedField K] in
theorem step12_count {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) (k : Fin d) :
    let r := step12 q
    countIdx k r.1 r.2.1 r.2.2.1 r.2.2.2 = countIdx k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step12 countIdx; by_cases h : a.val ≤ b.val <;> simp [h] <;> omega

omit [OrderedField K] in
theorem step23_count {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) (k : Fin d) :
    let r := step23 q
    countIdx k r.1 r.2.1 r.2.2.1 r.2.2.2 = countIdx k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step23 countIdx; by_cases h : b.val ≤ c.val <;> simp [h] <;> omega

omit [OrderedField K] in
theorem step34_count {d : Nat} (q : Fin d × Fin d × Fin d × Fin d) (k : Fin d) :
    let r := step34 q
    countIdx k r.1 r.2.1 r.2.2.1 r.2.2.2 = countIdx k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step34 countIdx; by_cases h : c.val ≤ e.val <;> simp [h] <;> omega

omit [OrderedField K] in
theorem step12_sym4 {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T)
    (q : Fin d × Fin d × Fin d × Fin d) :
    let r := step12 q; T r.1 r.2.1 r.2.2.1 r.2.2.2 = T q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step12; by_cases h : a.val ≤ b.val
  · simp [h]
  · simp [h]; exact (hS.1 a b c e).symm

omit [OrderedField K] in
theorem step23_sym4 {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T)
    (q : Fin d × Fin d × Fin d × Fin d) :
    let r := step23 q; T r.1 r.2.1 r.2.2.1 r.2.2.2 = T q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step23; by_cases h : b.val ≤ c.val
  · simp [h]
  · simp [h]; exact (hS.2.1 a b c e).symm

omit [OrderedField K] in
theorem step34_sym4 {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T)
    (q : Fin d × Fin d × Fin d × Fin d) :
    let r := step34 q; T r.1 r.2.1 r.2.2.1 r.2.2.2 = T q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rcases q with ⟨a, b, c, e⟩; unfold step34; by_cases h : c.val ≤ e.val
  · simp [h]
  · simp [h]; exact (hS.2.2 a b c e).symm

omit [OrderedField K] in
theorem sort4_sorted {d : Nat} (a b c e : Fin d) :
    let q := sort4 (a, b, c, e)
    q.1.val ≤ q.2.1.val ∧ q.2.1.val ≤ q.2.2.1.val ∧ q.2.2.1.val ≤ q.2.2.2.val := by
  unfold sort4
  let q1 := step12 (a, b, c, e)
  have hq1 : q1.1.val ≤ q1.2.1.val := by
    dsimp only [q1, step12]; by_cases h : a.val ≤ b.val <;> simp [h] <;> omega
  let q2 := step23 q1
  have hq2 : q2.1.val ≤ q2.2.2.1.val ∧ q2.2.1.val ≤ q2.2.2.1.val := by
    rcases q1 with ⟨a1, b1, c1, e1⟩; simp at hq1; dsimp only [q2, step23]
    by_cases h : b1.val ≤ c1.val <;> simp [h] <;> omega
  let q3 := step34 q2
  have hq3 : q3.1.val ≤ q3.2.2.2.val ∧ q3.2.1.val ≤ q3.2.2.2.val ∧ q3.2.2.1.val ≤ q3.2.2.2.val := by
    rcases q2 with ⟨a2, b2, c2, e2⟩; simp at hq2; dsimp only [q3, step34]
    by_cases h : c2.val ≤ e2.val <;> simp [h] <;> omega
  let q4 := step12 q3
  have hq4 : q4.1.val ≤ q4.2.1.val ∧ q4.1.val ≤ q4.2.2.2.val ∧
             q4.2.1.val ≤ q4.2.2.2.val ∧ q4.2.2.1.val ≤ q4.2.2.2.val := by
    rcases q3 with ⟨a3, b3, c3, e3⟩; simp at hq3; dsimp only [q4, step12]
    by_cases h : a3.val ≤ b3.val <;> simp [h] <;> omega
  let q5 := step23 q4
  have hq5 : q5.1.val ≤ q5.2.2.1.val ∧ q5.2.1.val ≤ q5.2.2.1.val ∧ q5.2.2.1.val ≤ q5.2.2.2.val := by
    rcases q4 with ⟨a4, b4, c4, e4⟩; simp at hq4; dsimp only [q5, step23]
    by_cases h : b4.val ≤ c4.val <;> simp [h] <;> omega
  change let q := step12 q5; q.1.val ≤ q.2.1.val ∧ q.2.1.val ≤ q.2.2.1.val ∧ q.2.2.1.val ≤ q.2.2.2.val
  rcases q5 with ⟨a5, b5, c5, e5⟩; simp at hq5; unfold step12
  by_cases h : a5.val ≤ b5.val <;> simp [h] <;> omega

omit [OrderedField K] in
theorem sort4_count {d : Nat} (a b c e k : Fin d) :
    let q := sort4 (a, b, c, e)
    countIdx k q.1 q.2.1 q.2.2.1 q.2.2.2 = countIdx k a b c e := by
  dsimp only [sort4]
  rw [step12_count, step23_count, step12_count, step34_count, step23_count, step12_count]

omit [OrderedField K] in
theorem isSym4_sort4 {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T)
    (a b c e : Fin d) :
    let q := sort4 (a, b, c, e)
    T q.1 q.2.1 q.2.2.1 q.2.2.2 = T a b c e := by
  dsimp only [sort4]
  rw [step12_sym4 hS, step23_sym4 hS, step12_sym4 hS, step34_sym4 hS, step23_sym4 hS, step12_sym4 hS]

omit [OrderedField K] in
theorem sorted4_eq_of_count {d : Nat} (u v w z u' v' w' z' : Fin d)
    (h1 : u.val ≤ v.val) (h2 : v.val ≤ w.val) (h3 : w.val ≤ z.val)
    (h1' : u'.val ≤ v'.val) (h2' : v'.val ≤ w'.val) (h3' : w'.val ≤ z'.val)
    (hcnt : ∀ k : Fin d, countIdx k u v w z = countIdx k u' v' w' z') :
    u = u' ∧ v = v' ∧ w = w' ∧ z = z' := by
  have hu : u = u' := by
    apply Fin.ext
    by_cases hlt : u.val < u'.val
    · have hc := hcnt u; unfold countIdx at hc
      have hne1 : u' ≠ u := fun h => by have := congrArg Fin.val h; omega
      have hne2 : v' ≠ u := fun h => by have := congrArg Fin.val h; omega
      have hne3 : w' ≠ u := fun h => by have := congrArg Fin.val h; omega
      have hne4 : z' ≠ u := fun h => by have := congrArg Fin.val h; omega
      simp [hne1, hne2, hne3, hne4] at hc
    · by_cases hgt : u'.val < u.val
      · have hc := hcnt u'; unfold countIdx at hc
        have hne1 : u ≠ u' := fun h => by have := congrArg Fin.val h; omega
        have hne2 : v ≠ u' := fun h => by have := congrArg Fin.val h; omega
        have hne3 : w ≠ u' := fun h => by have := congrArg Fin.val h; omega
        have hne4 : z ≠ u' := fun h => by have := congrArg Fin.val h; omega
        simp [hne1, hne2, hne3, hne4] at hc; omega
      · omega
  subst hu
  have hcnt3 : ∀ k : Fin d,
      (if v = k then 1 else 0) + (if w = k then 1 else 0) + (if z = k then 1 else 0) =
      (if v' = k then 1 else 0) + (if w' = k then 1 else 0) + (if z' = k then 1 else 0) := by
    intro k; have hc := hcnt k; unfold countIdx at hc; omega
  have hv : v = v' := by
    apply Fin.ext
    by_cases hlt : v.val < v'.val
    · have hc := hcnt3 v
      have hne2 : v' ≠ v := fun h => by have := congrArg Fin.val h; omega
      have hne3 : w' ≠ v := fun h => by have := congrArg Fin.val h; omega
      have hne4 : z' ≠ v := fun h => by have := congrArg Fin.val h; omega
      simp [hne2, hne3, hne4] at hc
    · by_cases hgt : v'.val < v.val
      · have hc := hcnt3 v'
        have hne2 : v ≠ v' := fun h => by have := congrArg Fin.val h; omega
        have hne3 : w ≠ v' := fun h => by have := congrArg Fin.val h; omega
        have hne4 : z ≠ v' := fun h => by have := congrArg Fin.val h; omega
        simp [hne2, hne3, hne4] at hc; omega
      · omega
  subst hv
  have hcnt2 : ∀ k : Fin d,
      (if w = k then 1 else 0) + (if z = k then 1 else 0) =
      (if w' = k then 1 else 0) + (if z' = k then 1 else 0) := by
    intro k; have hc := hcnt3 k; omega
  have hw : w = w' := by
    apply Fin.ext
    by_cases hlt : w.val < w'.val
    · have hc := hcnt2 w
      have hne3 : w' ≠ w := fun h => by have := congrArg Fin.val h; omega
      have hne4 : z' ≠ w := fun h => by have := congrArg Fin.val h; omega
      simp [hne3, hne4] at hc
    · by_cases hgt : w'.val < w.val
      · have hc := hcnt2 w'
        have hne3 : w ≠ w' := fun h => by have := congrArg Fin.val h; omega
        have hne4 : z ≠ w' := fun h => by have := congrArg Fin.val h; omega
        simp [hne3, hne4] at hc; omega
      · omega
  subst hw
  have hz : z = z' := by
    have hc := hcnt2 z
    by_cases h : z' = z
    · exact h.symm
    · simp [h] at hc
  exact ⟨rfl, rfl, rfl, hz⟩

omit [OrderedField K] in
/-- Universal S_4 permutation invariance of IsSym4 tensors via 6-step bubble sort. -/
theorem isSym4_eq_of_count {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K} (hS : IsSym4 T)
    (a b c e a' b' c' e' : Fin d)
    (hcnt : ∀ k : Fin d, countIdx k a b c e = countIdx k a' b' c' e') :
    T a b c e = T a' b' c' e' := by
  have hs1 := sort4_sorted a b c e
  have hs2 := sort4_sorted a' b' c' e'
  have hc1 := sort4_count a b c e
  have hc2 := sort4_count a' b' c' e'
  have ht1 := isSym4_sort4 hS a b c e
  have ht2 := isSym4_sort4 hS a' b' c' e'
  rcases heq1 : sort4 (a, b, c, e) with ⟨u, v, w, z⟩
  rcases heq2 : sort4 (a', b', c', e') with ⟨u', v', w', z'⟩
  simp only [heq1] at hs1 hc1 ht1
  simp only [heq2] at hs2 hc2 ht2
  have hsame : ∀ k : Fin d, countIdx k u v w z = countIdx k u' v' w' z' := fun k => by
    rw [hc1 k, hc2 k, hcnt k]
  rcases sorted4_eq_of_count u v w z u' v' w' z' hs1.1 hs1.2.1 hs1.2.2 hs2.1 hs2.2.1 hs2.2.2 hsame
    with ⟨rfl, rfl, rfl, rfl⟩
  rw [← ht1, ← ht2]

theorem signFlip_monomial {d : Nat} (k a b c e : Fin d) (p : Fin d → K) :
    signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e =
      paritySign (countIdx k a b c e) * (p a * p b * p c * p e) := by
  unfold signFlip countIdx paritySign
  by_cases ha : a = k <;> by_cases hb : b = k <;> by_cases hc : c = k <;> by_cases he : e = k <;>
    simp [ha, hb, hc, he] <;> grind

theorem quarticForm_basisVec {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K) (k : Fin d) :
    quarticForm T (basisVec k) = T k k k k := by
  unfold quarticForm basisVec
  have h1 : ∀ a : Fin d,
      finSum (fun b => finSum (fun c => finSum (fun e =>
        T a b c e * (if a = k then (1 : K) else 0) * (if b = k then (1 : K) else 0) *
          (if c = k then (1 : K) else 0) * (if e = k then (1 : K) else 0)))) =
      if a = k then T k k k k else 0 := by
    intro a
    by_cases ha : a = k
    · subst ha; simp only [ite_true]
      have h2 : ∀ b : Fin d,
          finSum (fun c => finSum (fun e =>
            T a b c e * 1 * (if b = a then (1 : K) else 0) *
              (if c = a then (1 : K) else 0) * (if e = a then (1 : K) else 0))) =
          if b = a then T a a a a else 0 := by
        intro b
        by_cases hb : b = a
        · subst b; simp only [ite_true]
          have h3 : ∀ c : Fin d,
              finSum (fun e =>
                T a a c e * 1 * 1 * (if c = a then (1 : K) else 0) * (if e = a then (1 : K) else 0)) =
              if c = a then T a a a a else 0 := by
            intro c
            by_cases hc : c = a
            · subst c; simp only [ite_true]
              rw [finSum_congr (g := fun e => if e = a then T a a a a else 0)]
              · exact finSum_single a _
              · intro e; by_cases he : e = a <;> simp [he] <;> grind
            · simp only [hc, ite_false]
              rw [finSum_congr (g := fun _ => (0 : K)) (fun _ => by grind), finSum_zero]
          rw [finSum_congr h3, finSum_single a _]
        · simp only [hb, ite_false]
          rw [finSum_congr (g := fun _ => (0 : K))
                (fun _ => by rw [finSum_congr (g := fun _ => (0 : K)) (fun _ => by grind), finSum_zero]),
              finSum_zero]
      rw [finSum_congr h2, finSum_single a _]
    · simp only [ha, ite_false]
      rw [finSum_congr (g := fun _ => (0 : K))
            (fun _ => by
              rw [finSum_congr (g := fun _ => (0 : K))
                    (fun _ => by rw [finSum_congr (g := fun _ => (0 : K)) (fun _ => by grind), finSum_zero]),
                  finSum_zero]),
          finSum_zero]
  rw [finSum_congr h1, finSum_single k _]

theorem quarticForm_signFlip_odd_zero {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K)
    (hInv : IsBdInvariant (quarticForm T)) (k : Fin d) (p : Fin d → K) :
    finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx k a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0)))) = 0 := by
  have hdiff : quarticForm T p - quarticForm T (signFlip k p) = 0 := by
    rw [hInv.1 k p]; grind
  unfold quarticForm at hdiff
  rw [← finSum_sub] at hdiff
  have hrew : ∀ a : Fin d,
      finSum (fun b => finSum (fun c => finSum (fun e => T a b c e * p a * p b * p c * p e))) -
      finSum (fun b => finSum (fun c => finSum (fun e =>
        T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e))) =
      finSum (fun b => finSum (fun c => finSum (fun e =>
        (2 : K) * (if countIdx k a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0)))) := by
    intro a
    rw [← finSum_sub]; apply finSum_congr; intro b
    rw [← finSum_sub]; apply finSum_congr; intro c
    rw [← finSum_sub]; apply finSum_congr; intro e
    have hmon := signFlip_monomial (K := K) k a b c e p
    have hmon' : T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e =
        paritySign (countIdx k a b c e) * (T a b c e * p a * p b * p c * p e) := by
      have : T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e =
          T a b c e * (signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e) := by grind
      rw [this, hmon]; grind
    rw [hmon']; unfold paritySign
    cases Nat.mod_two_eq_zero_or_one (countIdx k a b c e) with
    | inl h0 => simp [h0]; grind
    | inr h1 => simp [h1]; grind
  rw [finSum_congr hrew] at hdiff
  have hpull : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      (2 : K) * (if countIdx k a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0))))) =
      (2 : K) * finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx k a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0)))) := by
    rw [← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]; apply finSum_congr; intro b
    rw [← finSum_const_mul]; apply finSum_congr; intro c
    rw [← finSum_const_mul]
  rw [hpull] at hdiff; grind

theorem quarticForm_double_signFlip_odd_zero {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K)
    (hInv : IsBdInvariant (quarticForm T)) (j k : Fin d) (p : Fin d → K) :
    finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0)))) = 0 := by
  have h1 := quarticForm_signFlip_odd_zero T hInv j p
  have h2 := quarticForm_signFlip_odd_zero T hInv j (signFlip k p)
  have hdiff : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0)))) -
      finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 then
        T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e else 0)))) = 0 := by
    rw [h1, h2]; grind
  rw [← finSum_sub] at hdiff
  have hrew : ∀ a : Fin d,
      finSum (fun b => finSum (fun c => finSum (fun e =>
        if countIdx j a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0))) -
      finSum (fun b => finSum (fun c => finSum (fun e =>
        if countIdx j a b c e % 2 = 1 then
          T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e else 0))) =
      finSum (fun b => finSum (fun c => finSum (fun e =>
        (2 : K) * (if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
          T a b c e * p a * p b * p c * p e else 0)))) := by
    intro a
    rw [← finSum_sub]; apply finSum_congr; intro b
    rw [← finSum_sub]; apply finSum_congr; intro c
    rw [← finSum_sub]; apply finSum_congr; intro e
    by_cases hj : countIdx j a b c e % 2 = 1
    · simp only [hj, ite_true, true_and]
      have hmon := signFlip_monomial (K := K) k a b c e p
      have hmon' : T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e =
          paritySign (countIdx k a b c e) * (T a b c e * p a * p b * p c * p e) := by
        have : T a b c e * signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e =
            T a b c e * (signFlip k p a * signFlip k p b * signFlip k p c * signFlip k p e) := by grind
        rw [this, hmon]; grind
      rw [hmon']; unfold paritySign
      cases Nat.mod_two_eq_zero_or_one (countIdx k a b c e) with
      | inl h0 => simp [h0]; grind
      | inr h1 => simp [h1]; grind
    · simp [hj]; grind
  rw [finSum_congr hrew] at hdiff
  have hpull : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      (2 : K) * (if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0))))) =
      (2 : K) * finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0)))) := by
    rw [← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]; apply finSum_congr; intro b
    rw [← finSum_const_mul]; apply finSum_congr; intro c
    rw [← finSum_const_mul]
  rw [hpull] at hdiff; grind

theorem quarticForm_triple_signFlip_odd_zero {d : Nat} (T : Fin d → Fin d → Fin d → Fin d → K)
    (hInv : IsBdInvariant (quarticForm T)) (j k l : Fin d) (p : Fin d → K) :
    finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 ∧ countIdx l a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0)))) = 0 := by
  have h1 := quarticForm_double_signFlip_odd_zero T hInv j k p
  have h2 := quarticForm_double_signFlip_odd_zero T hInv j k (signFlip l p)
  have hdiff : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0)))) -
      finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
        T a b c e * signFlip l p a * signFlip l p b * signFlip l p c * signFlip l p e else 0)))) = 0 := by
    rw [h1, h2]; grind
  rw [← finSum_sub] at hdiff
  have hrew : ∀ a : Fin d,
      finSum (fun b => finSum (fun c => finSum (fun e =>
        if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
          T a b c e * p a * p b * p c * p e else 0))) -
      finSum (fun b => finSum (fun c => finSum (fun e =>
        if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 then
          T a b c e * signFlip l p a * signFlip l p b * signFlip l p c * signFlip l p e else 0))) =
      finSum (fun b => finSum (fun c => finSum (fun e =>
        (2 : K) * (if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 ∧ countIdx l a b c e % 2 = 1 then
          T a b c e * p a * p b * p c * p e else 0)))) := by
    intro a
    rw [← finSum_sub]; apply finSum_congr; intro b
    rw [← finSum_sub]; apply finSum_congr; intro c
    rw [← finSum_sub]; apply finSum_congr; intro e
    by_cases hjk : countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1
    · rcases hjk with ⟨hj, hk⟩
      simp only [hj, hk, true_and, ite_true]
      have hmon := signFlip_monomial (K := K) l a b c e p
      have hmon' : T a b c e * signFlip l p a * signFlip l p b * signFlip l p c * signFlip l p e =
          paritySign (countIdx l a b c e) * (T a b c e * p a * p b * p c * p e) := by
        have : T a b c e * signFlip l p a * signFlip l p b * signFlip l p c * signFlip l p e =
            T a b c e * (signFlip l p a * signFlip l p b * signFlip l p c * signFlip l p e) := by grind
        rw [this, hmon]; grind
      rw [hmon']; unfold paritySign
      cases Nat.mod_two_eq_zero_or_one (countIdx l a b c e) with
      | inl h0 => simp [h0]; grind
      | inr h1 => simp [h1]; grind
    · have hfalse : ¬ (countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 ∧ countIdx l a b c e % 2 = 1) := by
        intro ⟨h1, h2, _⟩; exact hjk ⟨h1, h2⟩
      simp [hjk, hfalse]; grind
  rw [finSum_congr hrew] at hdiff
  have hpull : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      (2 : K) * (if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 ∧ countIdx l a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0))))) =
      (2 : K) * finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if countIdx j a b c e % 2 = 1 ∧ countIdx k a b c e % 2 = 1 ∧ countIdx l a b c e % 2 = 1 then
        T a b c e * p a * p b * p c * p e else 0)))) := by
    rw [← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]; apply finSum_congr; intro b
    rw [← finSum_const_mul]; apply finSum_congr; intro c
    rw [← finSum_const_mul]
  rw [hpull] at hdiff; grind

/-- Lemma: 3-1 index components of a B_d-invariant symmetric 4-tensor vanish: T i i i j = 0 (i != j). -/
theorem sym4_bd_31_zero {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K}
    (hS : IsSym4 T) (hInv : IsBdInvariant (quarticForm T)) {i j : Fin d} (hij : i ≠ j) :
    T i i i j = 0 := by
  have eval_odd : ∀ x : K, (4 : K) * (x * x * x) * T i i i j + (4 : K) * x * T i j j j = 0 := by
    intro x
    let p : Fin d → K := fun μ => (if μ = i then x else 0) + (if μ = j then 1 else 0)
    have hpi : p i = x := by simp [p, hij]; grind
    have hpj : p j = 1 := by simp [p, Ne.symm hij]; grind
    have hp0 : ∀ μ, μ ≠ i → μ ≠ j → p μ = 0 := by intro μ h1 h2; simp [p, h1, h2]; grind
    have h0 := quarticForm_signFlip_odd_zero T hInv j p
    have hc4 : ∀ a b c : Fin d,
        finSum (fun e => if countIdx j a b c e % 2 = 1 then T a b c e * p a * p b * p c * p e else 0) =
        (if countIdx j a b c i % 2 = 1 then T a b c i * p a * p b * p c * p i else 0) +
        (if countIdx j a b c j % 2 = 1 then T a b c j * p a * p b * p c * p j else 0) :=
      fun a b c => finSum_two_support hij _ (fun e h1 h2 => by rw [hp0 e h1 h2]; simp; grind)
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => hc4 a b c)))] at h0
    have hc3 : ∀ a b : Fin d,
        finSum (fun c =>
          (if countIdx j a b c i % 2 = 1 then T a b c i * p a * p b * p c * p i else 0) +
          (if countIdx j a b c j % 2 = 1 then T a b c j * p a * p b * p c * p j else 0)) =
        ((if countIdx j a b i i % 2 = 1 then T a b i i * p a * p b * p i * p i else 0) +
         (if countIdx j a b i j % 2 = 1 then T a b i j * p a * p b * p i * p j else 0)) +
        ((if countIdx j a b j i % 2 = 1 then T a b j i * p a * p b * p j * p i else 0) +
         (if countIdx j a b j j % 2 = 1 then T a b j j * p a * p b * p j * p j else 0)) :=
      fun a b => finSum_two_support hij _ (fun c h1 h2 => by rw [hp0 c h1 h2]; grind)
    rw [finSum_congr (fun a => finSum_congr (fun b => hc3 a b))] at h0
    have hc2 : ∀ a : Fin d,
        finSum (fun b =>
          ((if countIdx j a b i i % 2 = 1 then T a b i i * p a * p b * p i * p i else 0) +
           (if countIdx j a b i j % 2 = 1 then T a b i j * p a * p b * p i * p j else 0)) +
          ((if countIdx j a b j i % 2 = 1 then T a b j i * p a * p b * p j * p i else 0) +
           (if countIdx j a b j j % 2 = 1 then T a b j j * p a * p b * p j * p j else 0))) =
        (((if countIdx j a i i i % 2 = 1 then T a i i i * p a * p i * p i * p i else 0) +
          (if countIdx j a i i j % 2 = 1 then T a i i j * p a * p i * p i * p j else 0)) +
         ((if countIdx j a i j i % 2 = 1 then T a i j i * p a * p i * p j * p i else 0) +
          (if countIdx j a i j j % 2 = 1 then T a i j j * p a * p i * p j * p j else 0))) +
        (((if countIdx j a j i i % 2 = 1 then T a j i i * p a * p j * p i * p i else 0) +
          (if countIdx j a j i j % 2 = 1 then T a j i j * p a * p j * p i * p j else 0)) +
         ((if countIdx j a j j i % 2 = 1 then T a j j i * p a * p j * p j * p i else 0) +
          (if countIdx j a j j j % 2 = 1 then T a j j j * p a * p j * p j * p j else 0))) :=
      fun a => finSum_two_support hij _ (fun b h1 h2 => by rw [hp0 b h1 h2]; grind)
    rw [finSum_congr hc2] at h0
    rw [finSum_two_support hij _ (fun a h1 h2 => by rw [hp0 a h1 h2]; grind)] at h0
    simp only [countIdx, hij, ite_true, ite_false, hpi, hpj] at h0
    rcases isSym4_perms hS with ⟨h12, h23, h34, h13, _, h14⟩
    have t1 : T i i j i = T i i i j := h34 i i j i
    have t2 : T i j i i = T i i i j := by rw [h23 i j i i, h34 i i j i]
    have t3 : T j i i i = T i i i j := h14 j i i i
    have u1 : T j i j j = T i j j j := h12 j i j j
    have u2 : T j j i j = T i j j j := h13 j j i j
    have u3 : T j j j i = T i j j j := h14 j j j i
    rw [t1, t2, t3, u1, u2, u3] at h0
    grind
  have h1 := eval_odd 1
  have h2 := eval_odd 2
  grind

/-- Exact combinatorial identity: summing indicator over Fin 3^4 for (2,1,1) equals 12. -/
theorem finSum_fin3_211_count (c : K) :
    finSum (fun a : Fin 3 => finSum (fun b : Fin 3 => finSum (fun g : Fin 3 => finSum (fun e : Fin 3 =>
      if countIdx (0 : Fin 3) a b g e = 2 ∧ countIdx (1 : Fin 3) a b g e = 1 ∧
         countIdx (2 : Fin 3) a b g e = 1 then c else (0 : K))))) = (12 : K) * c := by
  simp only [finSum, Fin.castSucc, Fin.last, countIdx]
  grind

/-- Exact combinatorial identity: summing indicator over Fin 4^4 for (1,1,1,1) equals 24. -/
theorem finSum_fin4_1111_count (c : K) :
    finSum (fun a : Fin 4 => finSum (fun b : Fin 4 => finSum (fun g : Fin 4 => finSum (fun e : Fin 4 =>
      if countIdx (0 : Fin 4) a b g e = 1 ∧ countIdx (1 : Fin 4) a b g e = 1 ∧
         countIdx (2 : Fin 4) a b g e = 1 ∧ countIdx (3 : Fin 4) a b g e = 1 then c else (0 : K))))) =
      (24 : K) * c := by
  simp only [finSum, Fin.castSucc, Fin.last, countIdx]
  grind

/-- Helper: collapse finSum supported on {i, j, k} to a Fin 3 sum. -/
def embed3 {d : Nat} (i j k : Fin d) : Fin 3 → Fin d
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

theorem finSum_eq_embed3 {d : Nat} {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin d → K) (hsupp : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → f μ = 0) :
    finSum f = finSum (fun r : Fin 3 => f (embed3 i j k r)) := by
  rw [finSum_three_support hij hik hjk f hsupp]
  simp only [finSum, Fin.castSucc, Fin.last, embed3]; grind

/-- Helper: collapse finSum supported on {i, j, k, l} to a Fin 4 sum. -/
def embed4 {d : Nat} (i j k l : Fin d) : Fin 4 → Fin d
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k
  | ⟨3, _⟩ => l

theorem finSum_eq_embed4 {d : Nat} {i j k l : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (f : Fin d → K) (hsupp : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → μ ≠ l → f μ = 0) :
    finSum f = finSum (fun r : Fin 4 => f (embed4 i j k l r)) := by
  rw [finSum_four_support hij hik hil hjk hjl hkl f hsupp]
  simp only [finSum, Fin.castSucc, Fin.last, embed4]; grind

omit [OrderedField K] in
theorem embed3_inj {d : Nat} {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {r s : Fin 3} (h : embed3 i j k r = embed3 i j k s) : r = s := by
  match r, s with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd h hij
  | ⟨0, _⟩, ⟨2, _⟩ => exact absurd h hik
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd h (Ne.symm hij)
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd h hjk
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd h (Ne.symm hik)
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd h (Ne.symm hjk)

omit [OrderedField K] in
theorem embed4_inj {d : Nat} {i j k l : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {r s : Fin 4} (h : embed4 i j k l r = embed4 i j k l s) : r = s := by
  match r, s with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl
  | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => exact absurd h hij
  | ⟨0, _⟩, ⟨2, _⟩ => exact absurd h hik
  | ⟨0, _⟩, ⟨3, _⟩ => exact absurd h hil
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd h (Ne.symm hij)
  | ⟨1, _⟩, ⟨2, _⟩ => exact absurd h hjk
  | ⟨1, _⟩, ⟨3, _⟩ => exact absurd h hjl
  | ⟨2, _⟩, ⟨0, _⟩ => exact absurd h (Ne.symm hik)
  | ⟨2, _⟩, ⟨1, _⟩ => exact absurd h (Ne.symm hjk)
  | ⟨2, _⟩, ⟨3, _⟩ => exact absurd h hkl
  | ⟨3, _⟩, ⟨0, _⟩ => exact absurd h (Ne.symm hil)
  | ⟨3, _⟩, ⟨1, _⟩ => exact absurd h (Ne.symm hjl)
  | ⟨3, _⟩, ⟨2, _⟩ => exact absurd h (Ne.symm hkl)

/-- Lemma: 2-1-1 index components of a B_d-invariant symmetric 4-tensor vanish: T i i j k = 0. -/
theorem sym4_bd_211_zero {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K}
    (hS : IsSym4 T) (hInv : IsBdInvariant (quarticForm T)) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T i i j k = 0 := by
  let p : Fin d → K := fun μ =>
    (if μ = i then 1 else 0) + (if μ = j then 1 else 0) + (if μ = k then 1 else 0)
  have hp_emb : ∀ r : Fin 3, p (embed3 i j k r) = 1 := by
    intro r
    match r with
    | ⟨0, _⟩ => simp [p, embed3, hij, hik]; grind
    | ⟨1, _⟩ => simp [p, embed3, Ne.symm hij, hjk]; grind
    | ⟨2, _⟩ => simp [p, embed3, Ne.symm hik, Ne.symm hjk]; grind
  have hp0 : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → p μ = 0 := by
    intro μ h1 h2 h3; simp [p, h1, h2, h3]; grind
  have h0 := quarticForm_double_signFlip_odd_zero T hInv j k p
  -- Collapse all 4 sums from Fin d to Fin 3 via embed3!
  have hcol : ∀ (F : Fin d → Fin d → Fin d → Fin d → K),
      (∀ a b c e, (a ≠ i ∧ a ≠ j ∧ a ≠ k) ∨ (b ≠ i ∧ b ≠ j ∧ b ≠ k) ∨
                  (c ≠ i ∧ c ≠ j ∧ c ≠ k) ∨ (e ≠ i ∧ e ≠ j ∧ e ≠ k) → F a b c e = 0) →
      finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e => F a b c e)))) =
      finSum (fun a : Fin 3 => finSum (fun b : Fin 3 => finSum (fun c : Fin 3 => finSum (fun e : Fin 3 =>
        F (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e))))) := by
    intro F hF
    rw [finSum_eq_embed3 hij hik hjk _ (fun a h1 h2 h3 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun b => by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun c => by
          rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF a b c e (Or.inl ⟨h1, h2, h3⟩)), finSum_zero]),
          finSum_zero]), finSum_zero])]
    apply finSum_congr; intro a
    rw [finSum_eq_embed3 hij hik hjk _ (fun b h1 h2 h3 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun c => by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF _ b c e (Or.inr (Or.inl ⟨h1, h2, h3⟩))), finSum_zero]),
        finSum_zero])]
    apply finSum_congr; intro b
    rw [finSum_eq_embed3 hij hik hjk _ (fun c h1 h2 h3 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF _ _ c e (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))), finSum_zero])]
    apply finSum_congr; intro c
    exact finSum_eq_embed3 hij hik hjk _ (fun e h1 h2 h3 => hF _ _ _ e (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
  rw [hcol] at h0
  · have h31_jk : T j j j k = 0 := sym4_bd_31_zero hS hInv hjk
    have h31_kj : T k k k j = 0 := sym4_bd_31_zero hS hInv (Ne.symm hjk)
    have hcnt_emb : ∀ (r a b c e : Fin 3),
        countIdx (embed3 i j k r) (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) =
        countIdx r a b c e := by
      intro r a b c e
      unfold countIdx
      have hinj : ∀ u v : Fin 3, (embed3 i j k u = embed3 i j k v) ↔ u = v := fun u v =>
        ⟨embed3_inj hij hik hjk, fun h => by rw [h]⟩
      simp only [hinj]
    have hci : ∀ a b c e : Fin 3, countIdx i (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = countIdx 0 a b c e :=
      fun a b c e => hcnt_emb 0 a b c e
    have hcj : ∀ a b c e : Fin 3, countIdx j (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = countIdx 1 a b c e :=
      fun a b c e => hcnt_emb 1 a b c e
    have hck : ∀ a b c e : Fin 3, countIdx k (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = countIdx 2 a b c e :=
      fun a b c e => hcnt_emb 2 a b c e
    have hterm : ∀ a b c e : Fin 3,
        (if countIdx j (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) % 2 = 1 ∧
            countIdx k (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) % 2 = 1 then
          T (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) *
            p (embed3 i j k a) * p (embed3 i j k b) * p (embed3 i j k c) * p (embed3 i j k e) else 0) =
        (if countIdx (0 : Fin 3) a b c e = 2 ∧ countIdx (1 : Fin 3) a b c e = 1 ∧
            countIdx (2 : Fin 3) a b c e = 1 then T i i j k else 0) := by
      intro a b c e
      rw [hp_emb a, hp_emb b, hp_emb c, hp_emb e, hcj a b c e, hck a b c e]
      have htot : countIdx (0 : Fin 3) a b c e + countIdx (1 : Fin 3) a b c e + countIdx (2 : Fin 3) a b c e = 4 := by
        unfold countIdx
        have h3 : ∀ r : Fin 3, (if r = 0 then 1 else 0) + (if r = 1 then 1 else 0) + (if r = 2 then 1 else 0) = 1 := by
          intro r; match r with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp
        have ha := h3 a; have hb := h3 b; have hc := h3 c; have he := h3 e; omega
      by_cases hodd : countIdx (1 : Fin 3) a b c e % 2 = 1 ∧ countIdx (2 : Fin 3) a b c e % 2 = 1
      · simp only [hodd]
        by_cases h211 : countIdx (0 : Fin 3) a b c e = 2 ∧ countIdx (1 : Fin 3) a b c e = 1 ∧ countIdx (2 : Fin 3) a b c e = 1
        · simp only [h211]
          have hTeq : T (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = T i i j k := by
            apply isSym4_eq_of_count hS
            intro x
            by_cases hx0 : x = i
            · rw [hx0, hci a b c e, h211.1]; unfold countIdx; simp [Ne.symm hij, Ne.symm hik]
            · by_cases hx1 : x = j
              · rw [hx1, hcj a b c e, h211.2.1]; unfold countIdx; simp [hij, Ne.symm hjk]
              · by_cases hx2 : x = k
                · rw [hx2, hck a b c e, h211.2.2]; unfold countIdx; simp [hik, hjk]
                · have hne : ∀ r : Fin 3, embed3 i j k r ≠ x := by
                    intro r; match r with
                    | ⟨0, _⟩ => exact Ne.symm hx0
                    | ⟨1, _⟩ => exact Ne.symm hx1
                    | ⟨2, _⟩ => exact Ne.symm hx2
                  unfold countIdx; simp [hne, Ne.symm hx0, Ne.symm hx1, Ne.symm hx2]
          rw [hTeq]; grind
        · simp only [h211, ite_false]
          have hcases : (countIdx (0 : Fin 3) a b c e = 0 ∧ countIdx (1 : Fin 3) a b c e = 3 ∧ countIdx (2 : Fin 3) a b c e = 1) ∨
                        (countIdx (0 : Fin 3) a b c e = 0 ∧ countIdx (1 : Fin 3) a b c e = 1 ∧ countIdx (2 : Fin 3) a b c e = 3) := by
            omega
          rcases hcases with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
          · have hTeq : T (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = T j j j k := by
              apply isSym4_eq_of_count hS; intro x
              by_cases hx0 : x = i
              · rw [hx0, hci a b c e, c0]; unfold countIdx; simp [Ne.symm hij, Ne.symm hik]
              · by_cases hx1 : x = j
                · rw [hx1, hcj a b c e, c1]; unfold countIdx; simp [Ne.symm hjk]
                · by_cases hx2 : x = k
                  · rw [hx2, hck a b c e, c2]; unfold countIdx; simp [hjk]
                  · have hne : ∀ r : Fin 3, embed3 i j k r ≠ x := by
                      intro r; match r with
                      | ⟨0, _⟩ => exact Ne.symm hx0
                      | ⟨1, _⟩ => exact Ne.symm hx1
                      | ⟨2, _⟩ => exact Ne.symm hx2
                    unfold countIdx; simp [hne, Ne.symm hx1, Ne.symm hx2]
            rw [hTeq, h31_jk]; grind
          · have hTeq : T (embed3 i j k a) (embed3 i j k b) (embed3 i j k c) (embed3 i j k e) = T k k k j := by
              apply isSym4_eq_of_count hS; intro x
              by_cases hx0 : x = i
              · rw [hx0, hci a b c e, c0]; unfold countIdx; simp [Ne.symm hij, Ne.symm hik]
              · by_cases hx1 : x = j
                · rw [hx1, hcj a b c e, c1]; unfold countIdx; simp [Ne.symm hjk]
                · by_cases hx2 : x = k
                  · rw [hx2, hck a b c e, c2]; unfold countIdx; simp [hjk]
                  · have hne : ∀ r : Fin 3, embed3 i j k r ≠ x := by
                      intro r; match r with
                      | ⟨0, _⟩ => exact Ne.symm hx0
                      | ⟨1, _⟩ => exact Ne.symm hx1
                      | ⟨2, _⟩ => exact Ne.symm hx2
                    unfold countIdx; simp [hne, Ne.symm hx1, Ne.symm hx2]
            rw [hTeq, h31_kj]; grind
      · have hnot : ¬ (countIdx (0 : Fin 3) a b c e = 2 ∧ countIdx (1 : Fin 3) a b c e = 1 ∧ countIdx (2 : Fin 3) a b c e = 1) := by
          intro ⟨_, h1, h2⟩; exact hodd ⟨by omega, by omega⟩
        simp [hodd, hnot]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hterm a b c e))))] at h0
    rw [finSum_fin3_211_count] at h0
    grind
  · intro a b c e hnot
    rcases hnot with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hp0 a h1 h2 h3]; simp; grind
    · rw [hp0 b h1 h2 h3]; simp; grind
    · rw [hp0 c h1 h2 h3]; simp; grind
    · rw [hp0 e h1 h2 h3]; simp; grind

/-- Lemma: 1-1-1-1 index components of a B_d-invariant symmetric 4-tensor vanish: T i j k l = 0. -/
theorem sym4_bd_1111_zero {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K}
    (hS : IsSym4 T) (hInv : IsBdInvariant (quarticForm T)) {i j k l : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T i j k l = 0 := by
  let p : Fin d → K := fun μ =>
    (if μ = i then 1 else 0) + (if μ = j then 1 else 0) +
    (if μ = k then 1 else 0) + (if μ = l then 1 else 0)
  have hp_emb : ∀ r : Fin 4, p (embed4 i j k l r) = 1 := by
    intro r
    match r with
    | ⟨0, _⟩ => simp [p, embed4, hij, hik, hil]; grind
    | ⟨1, _⟩ => simp [p, embed4, Ne.symm hij, hjk, hjl]; grind
    | ⟨2, _⟩ => simp [p, embed4, Ne.symm hik, Ne.symm hjk, hkl]; grind
    | ⟨3, _⟩ => simp [p, embed4, Ne.symm hil, Ne.symm hjl, Ne.symm hkl]; grind
  have hp0 : ∀ μ, μ ≠ i → μ ≠ j → μ ≠ k → μ ≠ l → p μ = 0 := by
    intro μ h1 h2 h3 h4; simp [p, h1, h2, h3, h4]; grind
  have h0 := quarticForm_triple_signFlip_odd_zero T hInv j k l p
  have hcol : ∀ (F : Fin d → Fin d → Fin d → Fin d → K),
      (∀ a b c e, (a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l) ∨ (b ≠ i ∧ b ≠ j ∧ b ≠ k ∧ b ≠ l) ∨
                  (c ≠ i ∧ c ≠ j ∧ c ≠ k ∧ c ≠ l) ∨ (e ≠ i ∧ e ≠ j ∧ e ≠ k ∧ e ≠ l) → F a b c e = 0) →
      finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e => F a b c e)))) =
      finSum (fun a : Fin 4 => finSum (fun b : Fin 4 => finSum (fun c : Fin 4 => finSum (fun e : Fin 4 =>
        F (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e))))) := by
    intro F hF
    rw [finSum_eq_embed4 hij hik hil hjk hjl hkl _ (fun a h1 h2 h3 h4 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun b => by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun c => by
          rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF a b c e (Or.inl ⟨h1, h2, h3, h4⟩)), finSum_zero]),
          finSum_zero]), finSum_zero])]
    apply finSum_congr; intro a
    rw [finSum_eq_embed4 hij hik hil hjk hjl hkl _ (fun b h1 h2 h3 h4 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun c => by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF _ b c e (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))), finSum_zero]),
        finSum_zero])]
    apply finSum_congr; intro b
    rw [finSum_eq_embed4 hij hik hil hjk hjl hkl _ (fun c h1 h2 h3 h4 => by
      rw [finSum_congr (g := fun _ => (0 : K)) (fun e => hF _ _ c e (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))), finSum_zero])]
    apply finSum_congr; intro c
    exact finSum_eq_embed4 hij hik hil hjk hjl hkl _ (fun e h1 h2 h3 h4 => hF _ _ _ e (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))))
  rw [hcol] at h0
  · have hcnt_emb : ∀ (r a b c e : Fin 4),
        countIdx (embed4 i j k l r) (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) =
        countIdx r a b c e := by
      intro r a b c e; unfold countIdx
      have hinj : ∀ u v : Fin 4, (embed4 i j k l u = embed4 i j k l v) ↔ u = v := fun u v =>
        ⟨embed4_inj hij hik hil hjk hjl hkl, fun h => by rw [h]⟩
      simp only [hinj]
    have hci : ∀ a b c e : Fin 4, countIdx i (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) = countIdx 0 a b c e :=
      fun a b c e => hcnt_emb 0 a b c e
    have hcj : ∀ a b c e : Fin 4, countIdx j (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) = countIdx 1 a b c e :=
      fun a b c e => hcnt_emb 1 a b c e
    have hck : ∀ a b c e : Fin 4, countIdx k (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) = countIdx 2 a b c e :=
      fun a b c e => hcnt_emb 2 a b c e
    have hcl : ∀ a b c e : Fin 4, countIdx l (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) = countIdx 3 a b c e :=
      fun a b c e => hcnt_emb 3 a b c e
    have hterm : ∀ a b c e : Fin 4,
        (if countIdx j (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) % 2 = 1 ∧
            countIdx k (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) % 2 = 1 ∧
            countIdx l (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) % 2 = 1 then
          T (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) *
            p (embed4 i j k l a) * p (embed4 i j k l b) * p (embed4 i j k l c) * p (embed4 i j k l e) else 0) =
        (if countIdx (0 : Fin 4) a b c e = 1 ∧ countIdx (1 : Fin 4) a b c e = 1 ∧
            countIdx (2 : Fin 4) a b c e = 1 ∧ countIdx (3 : Fin 4) a b c e = 1 then T i j k l else 0) := by
      intro a b c e
      rw [hp_emb a, hp_emb b, hp_emb c, hp_emb e, hcj a b c e, hck a b c e, hcl a b c e]
      have htot : countIdx (0 : Fin 4) a b c e + countIdx (1 : Fin 4) a b c e +
                  countIdx (2 : Fin 4) a b c e + countIdx (3 : Fin 4) a b c e = 4 := by
        unfold countIdx
        have h4 : ∀ r : Fin 4, (if r = 0 then 1 else 0) + (if r = 1 then 1 else 0) +
                               (if r = 2 then 1 else 0) + (if r = 3 then 1 else 0) = 1 := by
          intro r; match r with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp | ⟨2, _⟩ => simp | ⟨3, _⟩ => simp
        have ha := h4 a; have hb := h4 b; have hc := h4 c; have he := h4 e; omega
      have hiff : (countIdx (1 : Fin 4) a b c e % 2 = 1 ∧ countIdx (2 : Fin 4) a b c e % 2 = 1 ∧
                   countIdx (3 : Fin 4) a b c e % 2 = 1) ↔
                  (countIdx (0 : Fin 4) a b c e = 1 ∧ countIdx (1 : Fin 4) a b c e = 1 ∧
                   countIdx (2 : Fin 4) a b c e = 1 ∧ countIdx (3 : Fin 4) a b c e = 1) := by
        constructor <;> intro h <;> omega
      by_cases h1111 : countIdx (0 : Fin 4) a b c e = 1 ∧ countIdx (1 : Fin 4) a b c e = 1 ∧
                       countIdx (2 : Fin 4) a b c e = 1 ∧ countIdx (3 : Fin 4) a b c e = 1
      · simp [h1111]
        have hTeq : T (embed4 i j k l a) (embed4 i j k l b) (embed4 i j k l c) (embed4 i j k l e) = T i j k l := by
          apply isSym4_eq_of_count hS; intro x
          by_cases hx0 : x = i
          · rw [hx0, hci a b c e, h1111.1]; unfold countIdx; simp [Ne.symm hij, Ne.symm hik, Ne.symm hil]
          · by_cases hx1 : x = j
            · rw [hx1, hcj a b c e, h1111.2.1]; unfold countIdx; simp [hij, Ne.symm hjk, Ne.symm hjl]
            · by_cases hx2 : x = k
              · rw [hx2, hck a b c e, h1111.2.2.1]; unfold countIdx; simp [hik, hjk, Ne.symm hkl]
              · by_cases hx3 : x = l
                · rw [hx3, hcl a b c e, h1111.2.2.2]; unfold countIdx; simp [hil, hjl, hkl]
                · have hne : ∀ r : Fin 4, embed4 i j k l r ≠ x := by
                    intro r; match r with
                    | ⟨0, _⟩ => exact Ne.symm hx0
                    | ⟨1, _⟩ => exact Ne.symm hx1
                    | ⟨2, _⟩ => exact Ne.symm hx2
                    | ⟨3, _⟩ => exact Ne.symm hx3
                  unfold countIdx; simp [hne, Ne.symm hx0, Ne.symm hx1, Ne.symm hx2, Ne.symm hx3]
        rw [hTeq]; grind
      · have hnot : ¬ (countIdx (1 : Fin 4) a b c e % 2 = 1 ∧ countIdx (2 : Fin 4) a b c e % 2 = 1 ∧
                       countIdx (3 : Fin 4) a b c e % 2 = 1) := fun h => h1111 (hiff.mp h)
        simp [h1111, hnot]
    rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hterm a b c e))))] at h0
    rw [finSum_fin4_1111_count] at h0
    grind
  · intro a b c e hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rw [hp0 a h1 h2 h3 h4]; simp; grind
    · rw [hp0 b h1 h2 h3 h4]; simp; grind
    · rw [hp0 c h1 h2 h3 h4]; simp; grind
    · rw [hp0 e h1 h2 h3 h4]; simp; grind

/-- Lemma: For a B_d-invariant symmetric 4-tensor, T a a a a = T i0 i0 i0 i0 and T a a b b = T i0 i0 j0 j0. -/
theorem sym4_bd_even_orbits {d : Nat} {T : Fin d → Fin d → Fin d → Fin d → K}
    (hS : IsSym4 T) (hInv : IsBdInvariant (quarticForm T))
    {i0 j0 : Fin d} (hi0j0 : i0 ≠ j0) :
    (∀ a : Fin d, T a a a a = T i0 i0 i0 i0) ∧
    (∀ a b : Fin d, a ≠ b → T a a b b = T i0 i0 j0 j0) := by
  have hdiag : ∀ a : Fin d, T a a a a = T i0 i0 i0 i0 := by
    intro a
    have hswap : coordSwap a i0 (basisVec (K := K) i0) = basisVec (K := K) a := by
      funext μ; unfold coordSwap basisVec swapIdx
      by_cases h1 : μ = a
      · subst h1; simp
      · by_cases h2 : μ = i0
        · subst h2; simp [Ne.symm h1]
        · simp [h1, h2]
    have heq := hInv.2 a i0 (basisVec (K := K) i0)
    rw [hswap, quarticForm_basisVec, quarticForm_basisVec] at heq
    exact heq
  have heval2 : ∀ a b : Fin d, a ≠ b →
      quarticForm T (fun μ => (if μ = a then (1 : K) else 0) + (if μ = b then 1 else 0)) =
      T a a a a + T b b b b + (6 : K) * T a a b b := by
    intro a b hab
    let p : Fin d → K := fun μ => (if μ = a then (1 : K) else 0) + (if μ = b then 1 else 0)
    have hpa : p a = 1 := by simp [p, hab]; grind
    have hpb : p b = 1 := by simp [p, Ne.symm hab]; grind
    have hp0 : ∀ μ, μ ≠ a → μ ≠ b → p μ = 0 := by intro μ h1 h2; simp [p, h1, h2]; grind
    unfold quarticForm
    change finSum (fun u => finSum (fun v => finSum (fun w => finSum (fun e => T u v w e * p u * p v * p w * p e)))) = _
    have hc4 : ∀ u v w : Fin d, finSum (fun e => T u v w e * p u * p v * p w * p e) =
        T u v w a * p u * p v * p w * p a + T u v w b * p u * p v * p w * p b :=
      fun u v w => finSum_two_support hab _ (fun e h1 h2 => by rw [hp0 e h1 h2]; grind)
    rw [finSum_congr (fun u => finSum_congr (fun v => finSum_congr (fun w => hc4 u v w)))]
    have hc3 : ∀ u v : Fin d,
        finSum (fun w => T u v w a * p u * p v * p w * p a + T u v w b * p u * p v * p w * p b) =
        (T u v a a * p u * p v * p a * p a + T u v a b * p u * p v * p a * p b) +
        (T u v b a * p u * p v * p b * p a + T u v b b * p u * p v * p b * p b) :=
      fun u v => finSum_two_support hab _ (fun w h1 h2 => by rw [hp0 w h1 h2]; grind)
    rw [finSum_congr (fun u => finSum_congr (fun v => hc3 u v))]
    have hc2 : ∀ u : Fin d,
        finSum (fun v =>
          (T u v a a * p u * p v * p a * p a + T u v a b * p u * p v * p a * p b) +
          (T u v b a * p u * p v * p b * p a + T u v b b * p u * p v * p b * p b)) =
        ((T u a a a * p u * p a * p a * p a + T u a a b * p u * p a * p a * p b) +
         (T u a b a * p u * p a * p b * p a + T u a b b * p u * p a * p b * p b)) +
        ((T u b a a * p u * p b * p a * p a + T u b a b * p u * p b * p a * p b) +
         (T u b b a * p u * p b * p b * p a + T u b b b * p u * p b * p b * p b)) :=
      fun u => finSum_two_support hab _ (fun v h1 h2 => by rw [hp0 v h1 h2]; grind)
    rw [finSum_congr hc2]
    rw [finSum_two_support hab _ (fun u h1 h2 => by rw [hp0 u h1 h2]; grind)]
    rw [hpa, hpb]
    have hz1 : T a a a b = 0 := sym4_bd_31_zero hS hInv hab
    have hz2 : T b b b a = 0 := sym4_bd_31_zero hS hInv (Ne.symm hab)
    rcases isSym4_perms hS with ⟨h12, h23, h34, h13, h24, h14⟩
    have s1 : T a a b a = 0 := by rw [h34, hz1]
    have s2 : T a b a a = 0 := by rw [h23, h34, hz1]
    have s3 : T b a a a = 0 := by rw [h14, hz1]
    have s4 : T b b a b = 0 := by rw [h34, hz2]
    have s5 : T b a b b = 0 := by rw [h23, h34, hz2]
    have s6 : T a b b b = 0 := by rw [h14, hz2]
    have e1 : T a b a b = T a a b b := h23 a b a b
    have e2 : T a b b a = T a a b b := by rw [h34 a b b a, h23 a b a b]
    have e3 : T b a a b = T a a b b := by rw [h12 b a a b, h23 a b a b]
    have e4 : T b a b a = T a a b b := by rw [h12 b a b a, h34 a b b a, h23 a b a b]
    have e5 : T b b a a = T a a b b := by rw [h13 b b a a, h24 a b b a]
    rw [hz1, hz2, s1, s2, s3, s4, s5, s6, e1, e2, e3, e4, e5]; grind
  have hpair_step : ∀ u v w : Fin d, u ≠ v → u ≠ w → T u u v v = T u u w w := by
    intro u v w huv huw
    let puv : Fin d → K := fun μ => (if μ = u then (1 : K) else 0) + (if μ = v then 1 else 0)
    let puw : Fin d → K := fun μ => (if μ = u then (1 : K) else 0) + (if μ = w then 1 else 0)
    have hsw : coordSwap v w puv = puw := by
      funext μ; unfold coordSwap swapIdx; dsimp only [puv, puw]
      by_cases h1 : μ = v
      · subst h1
        by_cases hvw : μ = w
        · subst hvw; simp
        · simp [Ne.symm huv, Ne.symm huw, hvw]; grind
      · by_cases h2 : μ = w
        · subst h2; simp [Ne.symm huv, Ne.symm huw, h1]
        · simp [h1, h2]
    have heq := hInv.2 v w puv
    rw [hsw, heval2 u w huw, heval2 u v huv, hdiag v, hdiag w] at heq
    grind
  refine ⟨hdiag, ?_⟩
  intro a b hab
  rcases isSym4_perms hS with ⟨_, _, _, h13, h24, _⟩
  have hsym_pair : ∀ x y : Fin d, T x x y y = T y y x x := fun x y => by
    rw [h13 x x y y, h24 y x x y]
  by_cases ha0 : a = i0
  · subst ha0; exact hpair_step a b j0 hab hi0j0
  · by_cases hb0 : b = i0
    · subst hb0; rw [hsym_pair a b]; exact hpair_step b a j0 (Ne.symm hab) hi0j0
    · calc T a a b b = T a a i0 i0 := hpair_step a b i0 hab ha0
        _ = T i0 i0 a a := hsym_pair a i0
        _ = T i0 i0 j0 j0 := hpair_step i0 a j0 (Ne.symm ha0) hi0j0

/-- Theorem 1.7: Every B_d-invariant symmetric quartic form lies in the 2D span of {||p||_2^4, I_4(p)}. -/
theorem quartic_bd_invariant_two_dimensional_span {d : Nat}
    (T : Fin d → Fin d → Fin d → Fin d → K) (hS : IsSym4 T)
    (hInv : IsBdInvariant (quarticForm T)) {i0 j0 : Fin d} (hi0j0 : i0 ≠ j0) :
    ∀ p : Fin d → K,
      quarticForm T p =
        (T i0 i0 i0 i0 - (3 : K) * T i0 i0 j0 j0) * invI4 p +
        ((3 : K) * T i0 i0 j0 j0) * norm2Pow4 p := by
  rcases sym4_bd_even_orbits hS hInv hi0j0 with ⟨hc4, hc22⟩
  rcases isSym4_perms hS with ⟨h12, h23, h34, h13, h24, h14⟩
  let c4 := T i0 i0 i0 i0
  let c22 := T i0 i0 j0 j0
  have hentry : ∀ a b c e : Fin d,
      T a b c e =
        (if a = b ∧ b = c ∧ c = e then c4
         else if (a = b ∧ c = e ∧ a ≠ c) ∨ (a = c ∧ b = e ∧ a ≠ b) ∨ (a = e ∧ b = c ∧ a ≠ b) then c22
         else 0) := by
    intro a b c e
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        by_cases hae : a = e
        · subst hae; simp only [and_self, ite_true]; exact hc4 a
        · simp [hae]; exact sym4_bd_31_zero hS hInv hae
      · by_cases hae : a = e
        · subst hae; simp [hac, Ne.symm hac]; rw [h34 a a c a]; exact sym4_bd_31_zero hS hInv hac
        · by_cases hce : c = e
          · subst hce; simp [hac]; exact hc22 a c hac
          · simp [hac, hae, hce]; exact sym4_bd_211_zero hS hInv hac hae hce
    · by_cases hac : a = c
      · subst hac
        by_cases hae : a = e
        · subst hae; simp [hab, Ne.symm hab]; rw [h23 a b a a, h34 a a b a]; exact sym4_bd_31_zero hS hInv hab
        · by_cases hbe : b = e
          · subst hbe; simp [hab]; rw [h23 a b a b]; exact hc22 a b hab
          · simp [hab, hae, hbe]; rw [h23 a b a e]; exact sym4_bd_211_zero hS hInv hab hae hbe
      · by_cases hae : a = e
        · subst hae
          by_cases hbc : b = c
          · subst hbc; simp [hab]; rw [h34 a b b a, h23 a b a b]; exact hc22 a b hab
          · simp [hab, hac, hbc]; rw [h24 a b c a]; exact sym4_bd_211_zero hS hInv hac hab (Ne.symm hbc)
        · by_cases hbc : b = c
          · subst hbc
            by_cases hbe : b = e
            · subst hbe; simp [hab]; rw [h14 a b b b]; exact sym4_bd_31_zero hS hInv (Ne.symm hab)
            · simp [hab, hae, hbe]
              rw [h13 a b b e]; exact sym4_bd_211_zero hS hInv (Ne.symm hab) hbe hae
          · by_cases hbe : b = e
            · subst hbe
              simp [hab, hac, hbc]
              rw [h14 a b c b]; exact sym4_bd_211_zero hS hInv hbc (Ne.symm hab) (Ne.symm hac)
            · by_cases hce : c = e
              · subst hce
                simp [hab, hac, hbc]
                rw [h13 a b c c, h24 c b a c]; exact sym4_bd_211_zero hS hInv (Ne.symm hac) (Ne.symm hbc) hab
              · simp [hab, hac, hae, hbc, hbe, hce]
                exact sym4_bd_1111_zero hS hInv hab hac hae hbc hbe hce
  intro p
  unfold quarticForm
  have hsplit : ∀ a b c e : Fin d,
      T a b c e * p a * p b * p c * p e =
      (if a = b ∧ b = c ∧ c = e then (c4 - (3 : K) * c22) * ((p a * p a) * (p a * p a)) else 0) +
      (if a = b ∧ c = e then c22 * ((p a * p a) * (p c * p c)) else 0) +
      (if a = c ∧ b = e then c22 * ((p a * p a) * (p b * p b)) else 0) +
      (if a = e ∧ b = c then c22 * ((p a * p a) * (p b * p b)) else 0) := by
    intro a b c e
    rw [hentry a b c e]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hae : a = e <;>
    by_cases hbc : b = c <;> by_cases hbe : b = e <;> by_cases hce : c = e <;>
    simp [hab, hac, hae, hbc, hbe, hce]
    all_goals try (subst_vars; grind)
    all_goals grind
  rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c => finSum_congr (fun e => hsplit a b c e))))]
  simp only [finSum_add]
  have hI4 : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if a = b ∧ b = c ∧ c = e then (c4 - (3 : K) * c22) * ((p a * p a) * (p a * p a)) else 0)))) =
      (c4 - (3 : K) * c22) * invI4 p := by
    unfold invI4; rw [← finSum_const_mul]; apply finSum_congr; intro a
    have hb : ∀ b : Fin d,
        finSum (fun c => finSum (fun e =>
          if a = b ∧ b = c ∧ c = e then (c4 - (3 : K) * c22) * ((p a * p a) * (p a * p a)) else 0)) =
        if b = a then (c4 - (3 : K) * c22) * ((p a * p a) * (p a * p a)) else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba
        have hc : ∀ c : Fin d,
            finSum (fun e =>
              if b = b ∧ b = c ∧ c = e then (c4 - (3 : K) * c22) * ((p b * p b) * (p b * p b)) else 0) =
            if c = b then (c4 - (3 : K) * c22) * ((p b * p b) * (p b * p b)) else 0 := by
          intro c
          by_cases hcb : c = b
          · subst hcb
            rw [finSum_congr (g := fun e => if e = c then (c4 - (3 : K) * c22) * ((p c * p c) * (p c * p c)) else 0)]
            · simp; exact finSum_single c _
            · intro e; by_cases he : e = c <;> simp [he, Ne.symm]
          · simp [hcb, Ne.symm hcb, finSum_zero]
        rw [finSum_congr hc, finSum_single b _]; simp
      · simp [hba, Ne.symm hba, finSum_zero]
    rw [finSum_congr hb, finSum_single a _]
  have hP1 : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if a = b ∧ c = e then c22 * ((p a * p a) * (p c * p c)) else 0)))) =
      c22 * norm2Pow4 p := by
    unfold norm2Pow4 norm2Sq
    rw [finSum_mul_finSum, ← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]
    have hb : ∀ b : Fin d,
        finSum (fun c => finSum (fun e => if a = b ∧ c = e then c22 * ((p a * p a) * (p c * p c)) else 0)) =
        if b = a then finSum (fun c => c22 * ((p a * p a) * (p c * p c))) else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba; simp only [ite_true, true_and]
        apply finSum_congr; intro c
        rw [finSum_congr (g := fun e => if e = c then c22 * ((p b * p b) * (p c * p c)) else 0)]
        · exact finSum_single c _
        · intro e; by_cases he : e = c <;> simp [he, Ne.symm]
      · simp [hba, Ne.symm hba, finSum_zero]
    rw [finSum_congr hb, finSum_single a _]
  have hP2 : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if a = c ∧ b = e then c22 * ((p a * p a) * (p b * p b)) else 0)))) =
      c22 * norm2Pow4 p := by
    unfold norm2Pow4 norm2Sq
    rw [finSum_mul_finSum, ← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]; apply finSum_congr; intro b
    have hc : ∀ c : Fin d,
        finSum (fun e => if a = c ∧ b = e then c22 * ((p a * p a) * (p b * p b)) else 0) =
        if c = a then c22 * ((p a * p a) * (p b * p b)) else 0 := by
      intro c
      by_cases hca : c = a
      · subst hca; simp only [ite_true, true_and]
        rw [finSum_congr (g := fun e => if e = b then c22 * ((p c * p c) * (p b * p b)) else 0)]
        · exact finSum_single b _
        · intro e; by_cases he : e = b <;> simp [he, Ne.symm]
      · simp [hca, Ne.symm hca, finSum_zero]
    rw [finSum_congr hc, finSum_single a _]
  have hP3 : finSum (fun a => finSum (fun b => finSum (fun c => finSum (fun e =>
      if a = e ∧ b = c then c22 * ((p a * p a) * (p b * p b)) else 0)))) =
      c22 * norm2Pow4 p := by
    unfold norm2Pow4 norm2Sq
    rw [finSum_mul_finSum, ← finSum_const_mul]; apply finSum_congr; intro a
    rw [← finSum_const_mul]; apply finSum_congr; intro b
    have hc : ∀ c : Fin d,
        finSum (fun e => if a = e ∧ b = c then c22 * ((p a * p a) * (p b * p b)) else 0) =
        if c = b then c22 * ((p a * p a) * (p b * p b)) else 0 := by
      intro c
      by_cases hcb : c = b
      · subst hcb; simp only [ite_true, and_true]
        rw [finSum_congr (g := fun e => if e = a then c22 * ((p a * p a) * (p c * p c)) else 0)]
        · exact finSum_single a _
        · intro e; by_cases he : e = a <;> simp [he, Ne.symm]
      · simp [hcb, Ne.symm hcb, finSum_zero]
    rw [finSum_congr hc, finSum_single b _]
  rw [hI4, hP1, hP2, hP3]; grind

/-- Theorem 1.8: {||p||_2^4, I_4(p)} is strictly linearly independent for every d >= 2 (dim = 2). -/
theorem quartic_bd_basis_linearly_independent {d : Nat} (hd : 2 ≤ d) (α β : K)
    (h : ∀ p : Fin d → K, α * norm2Pow4 p + β * invI4 p = 0) :
    α = 0 ∧ β = 0 := by
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have h01 : e0 ≠ e1 := fun heq => by have := congrArg Fin.val heq; simp [e0, e1] at this
  have hax := h (basisVec e0)
  unfold norm2Pow4 at hax
  rw [norm2Sq_basisVec, invI4_basisVec] at hax
  let p01 : Fin d → K := fun μ => (if μ = e0 then 1 else 0) + (if μ = e1 then 1 else 0)
  have hdiag := h p01
  have hn2 : norm2Sq p01 = 2 := by
    unfold norm2Sq
    rw [finSum_two_support h01 _ (fun μ h1 h2 => by simp [p01, h1, h2]; grind)]
    simp [p01, h01, Ne.symm h01]; grind
  have hi4 : invI4 p01 = 2 := by
    unfold invI4
    rw [finSum_two_support h01 _ (fun μ h1 h2 => by simp [p01, h1, h2]; grind)]
    simp [p01, h01, Ne.symm h01]; grind
  unfold norm2Pow4 at hdiag
  rw [hn2, hi4] at hdiag
  grind

/-- Theorem 1.9: Exact sum-of-squares identity and sharp lower bound ||p||_2^4 <= d * I_4(p). -/
theorem invI4_sharp_lower_bound {d : Nat} (p : Fin d → K) :
    (2 : K) * (natK d * invI4 p - norm2Pow4 p) =
      finSum (fun μ => finSum (fun ν => (p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν))) ∧
    norm2Pow4 p ≤ natK d * invI4 p := by
  have hid : finSum (fun μ => finSum (fun ν => (p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν))) =
      (2 : K) * (natK d * invI4 p - norm2Pow4 p) := by
    have hL := lagrange_identity_fin (K := K) (fun μ => p μ * p μ) (fun _ : Fin d => (1 : K))
    have h1 : finSum (fun μ => finSum (fun ν =>
        ((p μ * p μ) * 1 - (p ν * p ν) * 1) * ((p μ * p μ) * 1 - (p ν * p ν) * 1))) =
        finSum (fun μ => finSum (fun ν => (p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν))) := by
      apply finSum_congr; intro μ; apply finSum_congr; intro ν; grind
    have h2 : finSum (fun ν : Fin d => (1 : K) * 1) = natK d := by
      rw [finSum_congr (g := fun _ => (1 : K)) (fun _ => by grind), finSum_const]; grind
    have h3 : finSum (fun μ : Fin d => (p μ * p μ) * (1 : K)) = norm2Sq p := by
      unfold norm2Sq; apply finSum_congr; intro μ; grind
    rw [h1, h2, h3] at hL
    unfold invI4 norm2Pow4
    rw [hL]; grind
  refine ⟨hid.symm, ?_⟩
  have hnn : (0 : K) ≤ finSum (fun μ => finSum (fun ν =>
      (p μ * p μ - p ν * p ν) * (p μ * p μ - p ν * p ν))) :=
    finSum_nonneg (fun μ => finSum_nonneg (fun ν => sq_nonneg _))
  rw [hid] at hnn
  have h2 : (0 : K) < (2 : K) := by have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have hdiv := div_nonneg_of_pos hnn h2
  grind

/-- Theorem 1.10: Sharp lower bound attainment on the body diagonal (1, ..., 1): ratio = 1/d. -/
theorem invI4_lower_bound_attained_diagonal (d : Nat) (hd : 0 < d) :
    natK d * invI4 (K := K) (diagVec d) = norm2Pow4 (diagVec d) ∧
    invI4 (K := K) (diagVec d) / norm2Pow4 (diagVec d) = (1 : K) / natK d := by
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
  unfold norm2Pow4
  rw [invI4_diagVec, norm2Sq_diagVec]
  constructor
  · grind
  · have hdiv1 : natK (K := K) d / (natK d * natK d) = natK d * (natK d * natK d)⁻¹ :=
      Field.div_eq_mul_inv _ _
    have hdiv2 : (1 : K) / natK d = 1 * (natK d)⁻¹ := Field.div_eq_mul_inv _ _
    grind

/-- Theorem 1.11: Exact off-diagonal identity and sharp upper bound I_4(p) <= ||p||_2^4. -/
theorem invI4_sharp_upper_bound {d : Nat} (p : Fin d → K) :
    norm2Pow4 p - invI4 p =
      finSum (fun μ => finSum (fun ν => if μ = ν then (0 : K) else (p μ * p μ) * (p ν * p ν))) ∧
    invI4 p ≤ norm2Pow4 p := by
  have hid : norm2Pow4 p - invI4 p =
      finSum (fun μ => finSum (fun ν => if μ = ν then (0 : K) else (p μ * p μ) * (p ν * p ν))) := by
    unfold norm2Pow4 norm2Sq invI4
    rw [finSum_mul_finSum, ← finSum_sub]
    apply finSum_congr; intro μ
    have hrow : finSum (fun ν => (p μ * p μ) * (p ν * p ν)) =
        (p μ * p μ) * (p μ * p μ) +
        finSum (fun ν => if μ = ν then (0 : K) else (p μ * p μ) * (p ν * p ν)) := by
      have hsp : ∀ ν : Fin d, (p μ * p μ) * (p ν * p ν) =
          (if ν = μ then (p μ * p μ) * (p μ * p μ) else 0) +
          (if μ = ν then 0 else (p μ * p μ) * (p ν * p ν)) := by
        intro ν
        by_cases h : ν = μ
        · subst h; simp; grind
        · simp [h, Ne.symm h]; grind
      rw [finSum_congr hsp, finSum_add, finSum_single μ _]
    rw [hrow]; grind
  refine ⟨hid, ?_⟩
  have hnn : (0 : K) ≤ finSum (fun μ => finSum (fun ν =>
      if μ = ν then (0 : K) else (p μ * p μ) * (p ν * p ν))) := by
    apply finSum_nonneg; intro μ; apply finSum_nonneg; intro ν
    split
    · exact Std.IsPreorder.le_refl 0
    · exact OrderedRing.mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← hid] at hnn; grind

/-- Theorem 1.12: Sharp upper bound attainment on any coordinate axis e_k: ratio = 1. -/
theorem invI4_upper_bound_attained_axis {d : Nat} (k : Fin d) :
    invI4 (K := K) (basisVec k) = norm2Pow4 (basisVec k) ∧
    invI4 (K := K) (basisVec k) / norm2Pow4 (basisVec k) = 1 := by
  unfold norm2Pow4
  rw [invI4_basisVec, norm2Sq_basisVec]
  constructor <;> grind

/-- Theorem 1.13: Exact directional anisotropy spread = (d - 1)/d (1/2 in 2D, 2/3 in 3D, 3/4 in 4D). -/
theorem invI4_directional_ratio_spread (d : Nat) (hd : 0 < d) :
    invI4 (K := K) (basisVec ⟨0, hd⟩) / norm2Pow4 (basisVec ⟨0, hd⟩) -
      invI4 (K := K) (diagVec d) / norm2Pow4 (diagVec d) =
    (natK d - 1) / natK d := by
  rw [(invI4_upper_bound_attained_axis (K := K) ⟨0, hd⟩).2,
      (invI4_lower_bound_attained_diagonal (K := K) d hd).2]
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
  grind

/-- Theorem 1.14: Exact 4D specialization: 1/4 <= I_4(p)/||p||_2^4 <= 1 and spread = 3/4. -/
theorem invI4_4d_sharp_bounds (p : Fin 4 → K) :
    norm2Pow4 p ≤ (4 : K) * invI4 p ∧ invI4 p ≤ norm2Pow4 p ∧
    invI4 (K := K) (basisVec (0 : Fin 4)) / norm2Pow4 (basisVec (0 : Fin 4)) -
      invI4 (K := K) (diagVec 4) / norm2Pow4 (diagVec 4) = (3 : K) / 4 := by
  have h4 : natK (K := K) 4 = 4 := by simp [natK]; grind
  have hlo := (invI4_sharp_lower_bound p).2
  rw [h4] at hlo
  have hhi := (invI4_sharp_upper_bound p).2
  have hsp := invI4_directional_ratio_spread (K := K) 4 (by decide)
  rw [h4] at hsp
  refine ⟨hlo, hhi, ?_⟩
  have hzero : (0 : Fin 4) = ⟨0, by decide⟩ := rfl
  rw [hzero, hsp]; grind

/-- Theorem 1.15: Sharp sextic bounds I_6(p) <= ||p||_2^6 and ||p||_2^6 <= d^2 * I_6(p). -/
theorem invI6_sharp_bounds {d : Nat} (p : Fin d → K) :
    invI6 p ≤ norm2Pow6 p ∧ norm2Pow6 p ≤ natK d * natK d * invI6 p := by
  constructor
  · have hcoord : ∀ μ : Fin d, p μ * p μ ≤ norm2Sq p := by
      intro μ; unfold norm2Sq
      have hge : finSum (fun ν : Fin d => if ν = μ then p μ * p μ else 0) ≤
          finSum (fun ν : Fin d => p ν * p ν) := by
        apply finSum_le_finSum; intro ν
        by_cases h : ν = μ
        · subst h; simp
        · simp [h]; exact sq_nonneg (p ν)
      rw [finSum_single] at hge; exact hge
    have hstep : invI6 p ≤ norm2Sq p * invI4 p := by
      unfold invI6 invI4; rw [← finSum_const_mul]
      apply finSum_le_finSum; intro μ
      have h1 := mul_nonneg_le_right (sq_nonneg (p μ * p μ)) (hcoord μ)
      have h2 : (p μ * p μ) * (p μ * p μ) * (p μ * p μ) = (p μ * p μ) * ((p μ * p μ) * (p μ * p μ)) := by grind
      rw [h2]; exact h1
    have hstep2 : norm2Sq p * invI4 p ≤ norm2Sq p * norm2Pow4 p :=
      mul_nonneg_le_left (norm2Sq_nonneg p) (invI4_sharp_upper_bound p).2
    exact Std.IsPreorder.le_trans _ _ _ hstep hstep2
  · have hcs := cauchy_schwarz_fin (K := K) (fun μ => p μ) (fun μ => p μ * (p μ * p μ))
    have hlhs : finSum (fun μ => p μ * (p μ * (p μ * p μ))) = invI4 p := by
      unfold invI4; apply finSum_congr; intro μ; grind
    have hrhs : finSum (fun μ => (p μ * (p μ * p μ)) * (p μ * (p μ * p μ))) = invI6 p := by
      unfold invI6; apply finSum_congr; intro μ; grind
    rw [hlhs, hrhs] at hcs
    have hlo := (invI4_sharp_lower_bound p).2
    have hlo_sq : norm2Pow4 p * norm2Pow4 p ≤ (natK d * invI4 p) * (natK d * invI4 p) := by
      have h1 := mul_nonneg_le_right (norm2Pow4_nonneg p) hlo
      have h2 := mul_nonneg_le_left (OrderedRing.mul_nonneg (natK_nonneg d) (invI4_nonneg p)) hlo
      exact Std.IsPreorder.le_trans _ _ _ h1 h2
    have hcomb : norm2Sq p * norm2Pow6 p ≤ norm2Sq p * (natK d * natK d * invI6 p) := by
      have h1 : (natK d * invI4 p) * (natK d * invI4 p) = (natK d * natK d) * (invI4 p * invI4 p) := by grind
      have h2 : (natK d * natK d) * (invI4 p * invI4 p) ≤ (natK d * natK d) * (norm2Sq p * invI6 p) :=
        mul_nonneg_le_left (OrderedRing.mul_nonneg (natK_nonneg d) (natK_nonneg d)) hcs
      have h3 := Std.IsPreorder.le_trans _ _ _ hlo_sq (by rw [h1]; exact h2)
      have h4 : norm2Pow4 p * norm2Pow4 p = norm2Sq p * norm2Pow6 p := by unfold norm2Pow6 norm2Pow4; grind
      have h5 : (natK d * natK d) * (norm2Sq p * invI6 p) = norm2Sq p * (natK d * natK d * invI6 p) := by grind
      rw [h4, h5] at h3; exact h3
    cases Classical.em (norm2Sq p = 0) with
    | inl hz =>
      unfold norm2Pow6; rw [hz]
      have hnn : (0 : K) ≤ natK d * natK d * invI6 p :=
        OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (natK_nonneg d) (natK_nonneg d)) (invI6_nonneg p)
      grind
    | inr hnz =>
      have hpos : (0 : K) < norm2Sq p := by have := norm2Sq_nonneg p; grind
      have hdiv := div_le_div_right_pos hcomb hpos
      grind

/-- Formal algebraic partial derivatives and Laplacian of ||p||_2^2, ||p||_2^4, I_4, H_4. -/
def gradNorm2Sq {d : Nat} (p : Fin d → K) (μ : Fin d) : K := (2 : K) * p μ
def gradNorm2Pow4 {d : Nat} (p : Fin d → K) (μ : Fin d) : K := (4 : K) * p μ * norm2Sq p
def gradInvI4 {d : Nat} (p : Fin d → K) (μ : Fin d) : K := (4 : K) * (p μ * p μ * p μ)
def gradHarmH4 (d : Nat) (p : Fin d → K) (μ : Fin d) : K :=
  gradInvI4 p μ - ((3 : K) / natK (d + 2)) * gradNorm2Pow4 p μ

def laplNorm2Pow4 {d : Nat} (p : Fin d → K) : K :=
  finSum (fun μ => (4 : K) * norm2Sq p + (8 : K) * (p μ * p μ))

def laplInvI4 {d : Nat} (p : Fin d → K) : K :=
  finSum (fun μ => (12 : K) * (p μ * p μ))

def laplHarmH4 (d : Nat) (p : Fin d → K) : K :=
  laplInvI4 p - ((3 : K) / natK (d + 2)) * laplNorm2Pow4 p

/-- Algebraic SO(d) Lie-algebra rotation generator L_{mu nu} acting on a gradient field. -/
def rotGen {d : Nat} (μ ν : Fin d) (grad : (Fin d → K) → Fin d → K) (p : Fin d → K) : K :=
  p μ * grad p ν - p ν * grad p μ

/-- Theorem 1.16: Exact harmonicity Delta_p H_4(p) = 0 in every dimension d >= 1,
    and exact extremal values H_4(e_0)/||e_0||^4 = (d-1)/(d+2) (+1/2 in 4D),
    H_4(1_d)/||1_d||^4 = -2(d-1)/(d(d+2)) (-1/4 in 4D). -/
theorem harmH4_harmonic_and_extremals (d : Nat) (hd : 0 < d) :
    (∀ p : Fin d → K, laplHarmH4 d p = 0) ∧
    harmH4 (K := K) d (basisVec ⟨0, hd⟩) / norm2Pow4 (basisVec ⟨0, hd⟩) =
      (natK d - 1) / natK (d + 2) ∧
    harmH4 (K := K) d (diagVec d) / norm2Pow4 (diagVec d) =
      -((2 : K) * (natK d - 1)) / (natK d * natK (d + 2)) := by
  have hd2_ne : natK (K := K) (d + 2) ≠ 0 := natK_ne_zero (by omega)
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd
  have hd2_eq : natK (K := K) (d + 2) = natK d + 2 := by rw [natK_add]; simp [natK]; grind
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold laplHarmH4 laplInvI4 laplNorm2Pow4
    rw [finSum_const_mul, finSum_add, finSum_const, finSum_const_mul]
    have hns : finSum (fun μ : Fin d => p μ * p μ) = norm2Sq p := rfl
    rw [hns]
    have hfac : natK d * ((4 : K) * norm2Sq p) + (8 : K) * norm2Sq p =
        (4 : K) * natK (d + 2) * norm2Sq p := by rw [hd2_eq]; grind
    rw [hfac]; grind
  · unfold harmH4 norm2Pow4
    rw [invI4_basisVec, norm2Sq_basisVec, hd2_eq]; grind
  · unfold harmH4 norm2Pow4
    rw [invI4_diagVec, norm2Sq_diagVec, hd2_eq]; grind

/-- Theorem 1.17: SO(d) Lie-algebra annihilation of O(d) invariants vs. non-annihilation of H_4
    (mechanizing v1's lambda_{mu nu} != 0 mechanism over any ordered field K). -/
theorem so_rotation_annihilates_iso_not_H4 {d : Nat} (μ ν : Fin d) :
    (∀ p : Fin d → K, rotGen μ ν gradNorm2Sq p = 0) ∧
    (∀ p : Fin d → K, rotGen μ ν gradNorm2Pow4 p = 0) ∧
    (∀ p : Fin d → K, rotGen μ ν gradInvI4 p = (4 : K) * p μ * p ν * (p ν * p ν - p μ * p μ)) ∧
    (∀ p : Fin d → K, rotGen μ ν (gradHarmH4 d) p = (4 : K) * p μ * p ν * (p ν * p ν - p μ * p μ)) ∧
    (μ ≠ ν → ∃ p : Fin d → K, rotGen μ ν (gradHarmH4 d) p = 24 ∧ rotGen μ ν (gradHarmH4 d) p ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p; unfold rotGen gradNorm2Sq; grind
  · intro p; unfold rotGen gradNorm2Pow4; grind
  · intro p; unfold rotGen gradInvI4; grind
  · intro p; unfold rotGen gradHarmH4 gradInvI4 gradNorm2Pow4; grind
  · intro hne
    let w : Fin d → K := fun k => (if k = μ then 1 else 0) + (if k = ν then 2 else 0)
    refine ⟨w, ?_, ?_⟩
    · unfold rotGen gradHarmH4 gradInvI4 gradNorm2Pow4
      have h1 : w μ = 1 := by simp [w, hne]; grind
      have h2 : w ν = 2 := by simp [w, Ne.symm hne]; grind
      rw [h1, h2]; grind
    · unfold rotGen gradHarmH4 gradInvI4 gradNorm2Pow4
      have h1 : w μ = 1 := by simp [w, hne]; grind
      have h2 : w ν = 2 := by simp [w, Ne.symm hne]; grind
      rw [h1, h2]
      have h24 : (24 : K) ≠ 0 := by
        have : natK (K := K) 24 = 24 := by simp [natK]; grind
        rw [← this]; exact natK_ne_zero (by decide)
      grind

end OrderedFieldCore

end HypercubicSymanzik
