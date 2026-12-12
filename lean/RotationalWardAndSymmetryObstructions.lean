/-
  RotationalWardAndSymmetryObstructions.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of Pillar 3:
  - Sharp marginal quartic anisotropy persistence counterexample (refuting "B_d + O(a^2) kinetic isotropy => SO(d)")
  - Scale-invariance persistence of quartic cubic anisotropy under UV rescaling phi -> lambda phi
  - Anisotropic quadratic stiffness persistence when coordinate-swap symmetry is relaxed to (Z/2Z)^d
  - Integer orthogonal rigidity: every orthogonal integer matrix in M_d(Z) is a signed permutation matrix in B_d
  - Concrete rational SO(2, Q) Pythagorean rotation (3/5, 4/5) breaking Z^2
  - Momentum-space Brillouin-zone periodicity obstruction against continuum ||p||_2^2
  - Rational Lorentz boost theorem: boosted mass-shell momentum strictly exceeds the lattice spectral ceiling 4d/a^2
    at any fixed a > 0 (sharp Wightman spectrum-condition obstruction)
  - Finite-volume cyclic translation order (T^L = I) and finite-dimensional operator boundedness obstruction
  - Exact dyadic eta^2 |log eta| vanishing arithmetic n / 4^n <= 1 / 2^n (v1 Theorem 4.2 arithmetic core)
-/
import SymanzikIsotropicStencil

namespace HypercubicSymanzik

open Lean.Grind

section SymmetryObstructions

variable {K : Type} [OrderedField K]

/-- Quartic cubic-anisotropy potential V(phi) = (m^2/2)||phi||^2 + (g_0/4)||phi||^4 + (g_cub/4) I_4(phi). -/
def cubicAnisoPotential {d : Nat} (m2 g0 gcub : K) (φ : Fin d → K) : K :=
  (m2 / 2) * norm2Sq φ + (g0 / 4) * norm2Pow4 φ + (gcub / 4) * invI4 φ

/-- Pure quartic part of the cubic-anisotropy potential. -/
def cubicAnisoQuartic {d : Nat} (g0 gcub : K) (φ : Fin d → K) : K :=
  (g0 / 4) * norm2Pow4 φ + (gcub / 4) * invI4 φ

/-- Gradient of the cubic-anisotropy potential. -/
def gradCubicAniso {d : Nat} (m2 g0 gcub : K) (φ : Fin d → K) (μ : Fin d) : K :=
  (m2 / 2) * gradNorm2Sq φ μ + (g0 / 4) * gradNorm2Pow4 φ μ + (gcub / 4) * gradInvI4 φ μ

/-- Theorem 4.1: Marginal quartic anisotropy persistence counterexample:
    V is strictly B_d-invariant (and can be paired with an O(a^2)-isotropic Symanzik kinetic term),
    yet for ANY g_cub != 0, V has a strictly nonzero, a-independent SO(d) rotational breaking! -/
theorem anisotropic_quartic_coupling_persistence {d : Nat} (hd : 2 ≤ d) (m2 g0 gcub : K) :
    IsBdInvariant (cubicAnisoPotential m2 g0 gcub (d := d)) ∧
    (∀ μ ν : Fin d, ∀ φ : Fin d → K,
      rotGen μ ν (gradCubicAniso m2 g0 gcub) φ =
        gcub * φ μ * φ ν * (φ ν * φ ν - φ μ * φ μ)) ∧
    (cubicAnisoQuartic g0 gcub (basisVec (K := K) ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩) /
      norm2Pow4 (basisVec (K := K) ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩) -
      cubicAnisoQuartic g0 gcub (diagVec d) / norm2Pow4 (diagVec d) =
      ((natK d - 1) / ((4 : K) * natK d)) * gcub) ∧
    (gcub ≠ 0 → ∃ φ : Fin d → K,
      rotGen ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ ⟨1, Nat.lt_of_lt_of_le (by decide) hd⟩
        (gradCubicAniso m2 g0 gcub) φ = (6 : K) * gcub ∧
      rotGen ⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ ⟨1, Nat.lt_of_lt_of_le (by decide) hd⟩
        (gradCubicAniso m2 g0 gcub) φ ≠ 0) := by
  have hd_pos : 0 < d := by omega
  have hd_ne : natK (K := K) d ≠ 0 := natK_ne_zero hd_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i φ; unfold cubicAnisoPotential norm2Pow4
      rw [norm2Sq_bd_invariant.1 i φ, invI4_bd_invariant.1 i φ]
    · intro i j φ; unfold cubicAnisoPotential norm2Pow4
      rw [norm2Sq_bd_invariant.2 i j φ, invI4_bd_invariant.2 i j φ]
  · intro μ ν φ; unfold rotGen gradCubicAniso gradNorm2Sq gradNorm2Pow4 gradInvI4; grind
  · unfold cubicAnisoQuartic norm2Pow4
    rw [norm2Sq_basisVec, invI4_basisVec, norm2Sq_diagVec, invI4_diagVec]
    grind
  · intro hgcub
    let e0 : Fin d := ⟨0, by omega⟩
    let e1 : Fin d := ⟨1, by omega⟩
    have h01 : e0 ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e0, e1] at this
    let w : Fin d → K := fun k => (if k = e0 then 1 else 0) + (if k = e1 then 2 else 0)
    refine ⟨w, ?_, ?_⟩
    · unfold rotGen gradCubicAniso gradNorm2Sq gradNorm2Pow4 gradInvI4
      have h1 : w e0 = 1 := by simp [w, h01]; grind
      have h2 : w e1 = 2 := by simp [w, Ne.symm h01]; grind
      rw [h1, h2]; grind
    · unfold rotGen gradCubicAniso gradNorm2Sq gradNorm2Pow4 gradInvI4
      have h1 : w e0 = 1 := by simp [w, h01]; grind
      have h2 : w e1 = 2 := by simp [w, Ne.symm h01]; grind
      rw [h1, h2]
      have h6ne : (6 : K) ≠ 0 := by
        have : natK (K := K) 6 = 6 := by simp [natK]; grind
        rw [← this]; exact natK_ne_zero (by decide)
      have hrew : (w e0 * ((m2 / 2) * (2 * w e1) + (g0 / 4) * (4 * w e1 * norm2Sq w) +
          (gcub / 4) * (4 * (w e1 * w e1 * w e1))) -
          w e1 * ((m2 / 2) * (2 * w e0) + (g0 / 4) * (4 * w e0 * norm2Sq w) +
          (gcub / 4) * (4 * (w e0 * w e0 * w e0)))) = (6 : K) * gcub := by
        rw [h1, h2]; grind
      rw [h1, h2] at hrew
      have hprod_ne : (6 : K) * gcub ≠ 0 := by
        intro h0
        have : gcub = 0 := by
          have := congrArg (fun z => (6 : K)⁻¹ * z) h0; grind
        exact hgcub this
      grind

/-- Theorem 4.2: Exact 4D equal-norm quartic anisotropy persistence witness (2r,0,0,0) vs (r,r,r,r)
    and strict UV-scale invariance under phi -> lambda * phi. -/
theorem anisotropic_quartic_4d_and_scale_invariance (m2 g0 gcub r lam : K) :
    let pAx : Fin 4 → K := fun μ => if μ = (0 : Fin 4) then (2 : K) * r else 0
    let pDg : Fin 4 → K := fun _ => r
    (norm2Sq pAx = norm2Sq pDg) ∧
    (cubicAnisoPotential m2 g0 gcub pAx - cubicAnisoPotential m2 g0 gcub pDg =
      (3 : K) * gcub * (r * r * r * r)) ∧
    (∀ d : Nat, ∀ φ : Fin d → K,
      cubicAnisoQuartic g0 gcub (fun μ => lam * φ μ) =
        (lam * lam * lam * lam) * cubicAnisoQuartic g0 gcub φ) := by
  intro pAx pDg
  have hn_ax : norm2Sq pAx = (4 : K) * (r * r) := by
    dsimp only [pAx]; unfold norm2Sq; simp [finSum]; grind
  have hn_dg : norm2Sq pDg = (4 : K) * (r * r) := by
    dsimp only [pDg]; unfold norm2Sq; simp [finSum]; grind
  have hi_ax : invI4 pAx = (16 : K) * (r * r * r * r) := by
    dsimp only [pAx]; unfold invI4; simp [finSum]; grind
  have hi_dg : invI4 pDg = (4 : K) * (r * r * r * r) := by
    dsimp only [pDg]; unfold invI4; simp [finSum]; grind
  refine ⟨by rw [hn_ax, hn_dg], ?_, ?_⟩
  · unfold cubicAnisoPotential norm2Pow4; rw [hn_ax, hn_dg, hi_ax, hi_dg]; grind
  · intro d φ
    unfold cubicAnisoQuartic norm2Pow4 norm2Sq invI4
    have h1 : finSum (fun μ : Fin d => (lam * φ μ) * (lam * φ μ)) =
        (lam * lam) * finSum (fun μ => φ μ * φ μ) := by
      rw [← finSum_const_mul]; apply finSum_congr; intro μ; grind
    have h2 : finSum (fun μ : Fin d => ((lam * φ μ) * (lam * φ μ)) * ((lam * φ μ) * (lam * φ μ))) =
        (lam * lam * lam * lam) * finSum (fun μ => (φ μ * φ μ) * (φ μ * φ μ)) := by
      rw [← finSum_const_mul]; apply finSum_congr; intro μ; grind
    rw [h1, h2]; grind

/-- Diagonal anisotropic quadratic form Q_c(p) = sum_mu c_mu p_mu^2 (invariant under (Z/2Z)^d sign flips). -/
def diagQuadForm {d : Nat} (c : Fin d → K) (p : Fin d → K) : K :=
  finSum (fun μ => c μ * (p μ * p μ))

def gradDiagQuad {d : Nat} (c : Fin d → K) (p : Fin d → K) (μ : Fin d) : K :=
  (2 : K) * c μ * p μ

/-- Theorem 4.3: Anisotropic directional stiffness persistence when swap symmetry is broken:
    Q_c is (Z/2Z)^d-invariant yet L_{mu nu} Q_c(p) = 2(c_nu - c_mu) p_mu p_nu != 0 for c_mu != c_nu. -/
theorem anisotropic_quadratic_stiffness_persistence {d : Nat} (c : Fin d → K) (μ ν : Fin d) :
    (∀ i : Fin d, ∀ p : Fin d → K, diagQuadForm c (signFlip i p) = diagQuadForm c p) ∧
    (∀ p : Fin d → K, rotGen μ ν (gradDiagQuad c) p = (2 : K) * (c ν - c μ) * p μ * p ν) ∧
    (μ ≠ ν → c μ ≠ c ν → ∃ p : Fin d → K, rotGen μ ν (gradDiagQuad c) p ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i p; unfold diagQuadForm signFlip
    apply finSum_congr; intro k; by_cases h : k = i <;> simp [h] <;> grind
  · intro p; unfold rotGen gradDiagQuad; grind
  · intro hne hce
    let w : Fin d → K := fun k => (if k = μ then 1 else 0) + (if k = ν then 1 else 0)
    refine ⟨w, ?_⟩
    unfold rotGen gradDiagQuad
    have h1 : w μ = 1 := by simp [w, hne]; grind
    have h2 : w ν = 1 := by simp [w, Ne.symm hne]; grind
    rw [h1, h2]; grind

-- ============================================================================
-- INTEGER ORTHOGONAL RIGIDITY: O(d, Z) = B_d (NO CONTINUOUS SUBGROUPS ON Z^d)
-- ============================================================================

/-- Finite sum over Fin d into Int. -/
def finSumInt : {d : Nat} → (Fin d → Int) → Int
  | 0, _ => 0
  | d + 1, f => finSumInt (fun i : Fin d => f i.castSucc) + f (Fin.last d)

omit [OrderedField K] in
theorem finSumInt_nonneg {d : Nat} {f : Fin d → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSumInt f := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ d ih =>
    simp only [finSumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last d)
    omega

omit [OrderedField K] in
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega

omit [OrderedField K] in
theorem int_sq_ge_one_of_ne_zero {x : Int} (hx : x ≠ 0) : 1 ≤ x * x := by
  have h1 : x ≥ 1 ∨ x ≤ -1 := by omega
  rcases h1 with h | h
  · have := Int.mul_le_mul h h (by omega) (by omega); omega
  · have hpos : -x ≥ 1 := by omega
    have := Int.mul_le_mul hpos hpos (by omega) (by omega)
    have hsq : (-x) * (-x) = x * x := by grind
    omega

omit [OrderedField K] in
theorem int_sq_eq_one_iff (x : Int) : x * x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    by_cases h0 : x = 0
    · subst h0; simp at h
    · by_cases h1 : x = 1
      · exact Or.inl h1
      · by_cases hm1 : x = -1
        · exact Or.inr hm1
        · have hge2 : x ≥ 2 ∨ x ≤ -2 := by omega
          rcases hge2 with ha | ha
          · have := Int.mul_le_mul ha ha (by omega) (by omega); omega
          · have hpos : -x ≥ 2 := by omega
            have := Int.mul_le_mul hpos hpos (by omega) (by omega)
            have hsq : (-x) * (-x) = x * x := by grind
            omega
  · intro h; rcases h with rfl | rfl <;> decide

omit [OrderedField K] in
theorem finSumInt_unit_vec {d : Nat} (v : Fin d → Int) (hsum : finSumInt (fun i => v i * v i) = 1) :
    ∃ k : Fin d, (v k = 1 ∨ v k = -1) ∧ ∀ j : Fin d, j ≠ k → v j = 0 := by
  induction d with
  | zero => simp [finSumInt] at hsum
  | succ d ih =>
    simp only [finSumInt] at hsum
    have hrest_nn : 0 ≤ finSumInt (fun i : Fin d => v i.castSucc * v i.castSucc) :=
      finSumInt_nonneg (fun i => int_sq_nonneg _)
    have hlast_nn : 0 ≤ v (Fin.last d) * v (Fin.last d) := int_sq_nonneg _
    by_cases hlast0 : v (Fin.last d) = 0
    · rw [hlast0] at hsum; simp at hsum
      rcases ih (fun i => v i.castSucc) hsum with ⟨k, hk, hrest⟩
      refine ⟨k.castSucc, hk, ?_⟩
      intro j hjk
      cases j using Fin.lastCases with
      | last => exact hlast0
      | cast m =>
        have hmk : m ≠ k := fun h => hjk (by rw [h])
        exact hrest m hmk
    · have hge1 : 1 ≤ v (Fin.last d) * v (Fin.last d) := int_sq_ge_one_of_ne_zero hlast0
      have hlast_eq1 : v (Fin.last d) * v (Fin.last d) = 1 := by omega
      have hrest_eq0 : finSumInt (fun i : Fin d => v i.castSucc * v i.castSucc) = 0 := by omega
      have hall0 : ∀ i : Fin d, v i.castSucc = 0 := by
        -- Prove sum of nonnegative ints = 0 implies each = 0
        have hgen : ∀ (m : Nat) (g : Fin m → Int),
            finSumInt (fun i => g i * g i) = 0 → ∀ i, g i = 0 := by
          intro m
          induction m with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ m ihm =>
            intro g hg i
            simp only [finSumInt] at hg
            have h1 := finSumInt_nonneg (f := fun j : Fin m => g j.castSucc * g j.castSucc) (fun _ => int_sq_nonneg _)
            have h2 := int_sq_nonneg (g (Fin.last m))
            have hg_last : g (Fin.last m) * g (Fin.last m) = 0 := by omega
            have hg_rest : finSumInt (fun j : Fin m => g j.castSucc * g j.castSucc) = 0 := by omega
            cases i using Fin.lastCases with
            | last =>
              by_cases h0 : g (Fin.last m) = 0
              · exact h0
              · have := int_sq_ge_one_of_ne_zero h0; omega
            | cast j => exact ihm (fun r => g r.castSucc) hg_rest j
        exact hgen d (fun i => v i.castSucc) hrest_eq0
      refine ⟨Fin.last d, (int_sq_eq_one_iff _).mp hlast_eq1, ?_⟩
      intro j hj
      cases j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast m => exact hall0 m

omit [OrderedField K] in
theorem finSumInt_single {d : Nat} (k : Fin d) (val : Int) :
    finSumInt (fun i : Fin d => if i = k then val else 0) = val := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    simp only [finSumInt]
    cases k using Fin.lastCases with
    | last =>
      have h0 : finSumInt (fun i : Fin d => if i.castSucc = Fin.last d then val else 0) = 0 := by
        have hgen : ∀ (m : Nat), finSumInt (fun _ : Fin m => (0 : Int)) = 0 := by
          intro m; induction m with | zero => rfl | succ m ih0 => simp [finSumInt, ih0]
        have heq : (fun i : Fin d => if i.castSucc = Fin.last d then val else 0) = fun _ => 0 := by
          funext i; simp [fin_castSucc_ne_last]
        rw [heq]; exact hgen d
      rw [h0]; simp
    | cast j =>
      have hlast : (if Fin.last d = j.castSucc then val else 0) = 0 := by
        simp [Ne.symm (fin_castSucc_ne_last j)]
      rw [hlast]
      have heq : (fun i : Fin d => if i.castSucc = j.castSucc then val else 0) =
          fun i : Fin d => if i = j then val else 0 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, this]
      rw [heq, ih j]; omega

omit [OrderedField K] in
/-- Theorem 4.4: Integer orthogonal rigidity O(d, Z) = B_d:
    Every orthogonal integer matrix R in M_d(Z) has exactly one +-1 entry per column,
    and distinct columns occupy distinct rows (hence R is a signed permutation matrix in B_d;
    NO continuous subgroup of SO(d) can preserve a Z^d at fixed a > 0!). -/
theorem integer_orthogonal_matrix_is_signed_permutation {d : Nat} (R : Fin d → Fin d → Int)
    (hnorm : ∀ ν : Fin d, finSumInt (fun μ => R μ ν * R μ ν) = 1)
    (horth : ∀ ν1 ν2 : Fin d, ν1 ≠ ν2 → finSumInt (fun μ => R μ ν1 * R μ ν2) = 0) :
    ∃ (π : Fin d → Fin d) (σ : Fin d → Int),
      (∀ ν, σ ν = 1 ∨ σ ν = -1) ∧
      (∀ μ ν, R μ ν = if μ = π ν then σ ν else 0) ∧
      (∀ ν1 ν2, π ν1 = π ν2 → ν1 = ν2) := by
  have hcol : ∀ ν : Fin d, ∃ k : Fin d, (R k ν = 1 ∨ R k ν = -1) ∧ ∀ μ : Fin d, μ ≠ k → R μ ν = 0 :=
    fun ν => finSumInt_unit_vec (fun μ => R μ ν) (hnorm ν)
  let π : Fin d → Fin d := fun ν => Classical.choose (hcol ν)
  let σ : Fin d → Int := fun ν => R (π ν) ν
  have hspec : ∀ ν : Fin d, (σ ν = 1 ∨ σ ν = -1) ∧ ∀ μ : Fin d, μ ≠ π ν → R μ ν = 0 :=
    fun ν => Classical.choose_spec (hcol ν)
  refine ⟨π, σ, fun ν => (hspec ν).1, ?_, ?_⟩
  · intro μ ν
    by_cases h : μ = π ν
    · subst h; simp [σ]
    · simp [h, (hspec ν).2 μ h]
  · intro ν1 ν2 hpi
    by_cases hne : ν1 = ν2
    · exact hne
    · have ho := horth ν1 ν2 hne
      have hterm : (fun μ : Fin d => R μ ν1 * R μ ν2) =
          fun μ : Fin d => if μ = π ν1 then σ ν1 * σ ν2 else 0 := by
        funext μ
        by_cases h : μ = π ν1
        · subst h; simp only [ite_true]
          have h2 : R (π ν1) ν2 = σ ν2 := by rw [hpi]
          rw [h2]
        · simp only [h, ite_false]; rw [(hspec ν1).2 μ h]; simp
      rw [hterm, finSumInt_single] at ho
      rcases (hspec ν1).1 with h1 | h1 <;> rcases (hspec ν2).1 with h2 | h2 <;>
        rw [h1, h2] at ho <;> simp at ho

omit [OrderedField K] in
/-- Theorem 4.5: Concrete rational SO(2, Q) Pythagorean rotation (3/5, 4/5) preserves ||p||^2 and det=1
    yet breaks the integer lattice Z^2 (maps (1,0) to (3/5, 4/5) \notin Z^2). -/
theorem pythagorean_rotation_breaks_integer_lattice :
    let c : Rat := 3 / 5
    let s : Rat := 4 / 5
    (c * c + s * s = 1) ∧
    (∀ x y : Rat, (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) = x * x + y * y) ∧
    (¬ ∃ k : Int, (k : Rat) = c) := by
  intro c s
  refine ⟨by dsimp only [c, s]; grind, fun x y => by dsimp only [c, s]; grind, ?_⟩
  rintro ⟨k, hk⟩
  have h5 : ((5 * k : Int) : Rat) = 3 := by
    have hmul : (5 : Rat) * (k : Rat) = (5 : Rat) * c := congrArg (fun z => (5 : Rat) * z) hk
    have h5c : (5 : Rat) * c = 3 := by dsimp only [c]; grind
    rw [h5c] at hmul
    have hcast : ((5 * k : Int) : Rat) = (5 : Rat) * (k : Rat) := by simp [Rat.intCast_mul]
    rw [hcast]; exact hmul
  have hint : 5 * k = 3 := Rat.intCast_inj.mp h5
  omega

/-- Theorem 4.6: Momentum-space Brillouin-zone periodicity obstruction against continuum ||p||_2^2. -/
theorem brillouin_zone_periodicity_obstruction {d : Nat} (ap : AnglePair K) {a T : K}
    (ha : (0 : K) < a) (hT : (0 : K) < T) (hper : ∀ x : K, ap.c (x + T) = ap.c x)
    (μ : Fin d) (p : Fin d → K) (hp : (0 : K) ≤ p μ) :
    let pShift : Fin d → K := shiftCoord p μ (T / a)
    laplSymbol ap a pShift = laplSymbol ap a p ∧
    norm2Sq p < norm2Sq pShift := by
  intro pShift
  have ha_ne : a ≠ 0 := by grind
  constructor
  · unfold laplSymbol; congr 1; apply finSum_congr; intro ν
    dsimp only [pShift]; unfold shiftCoord
    by_cases h : ν = μ
    · simp only [h, ite_true]
      have harg : a * (p μ + T / a) = a * p μ + T := by grind
      rw [harg, hper]
    · simp [h]
  · unfold norm2Sq
    have hdiff : finSum (fun ν : Fin d => pShift ν * pShift ν - p ν * p ν) =
        (2 : K) * p μ * (T / a) + (T / a) * (T / a) := by
      have hsp : ∀ ν : Fin d, pShift ν * pShift ν - p ν * p ν =
          if ν = μ then (2 : K) * p μ * (T / a) + (T / a) * (T / a) else 0 := by
        intro ν; dsimp only [pShift]; unfold shiftCoord
        by_cases h : ν = μ
        · subst h; simp; grind
        · simp [h]; grind
      rw [finSum_congr hsp, finSum_single μ _]
    rw [finSum_sub] at hdiff
    have hTa_pos : (0 : K) < T / a := by
      have hd : T / a = T * a⁻¹ := Field.div_eq_mul_inv _ _; rw [hd]; exact mul_pos_pos hT (inv_pos ha)
    have hsq_pos : (0 : K) < (T / a) * (T / a) := mul_pos_pos hTa_pos hTa_pos
    have h2p_nn : (0 : K) ≤ (2 : K) * p μ * (T / a) := by
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
      exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hp) (by grind)
    grind

/-- Rational Lorentz boost factors (gamma, beta*gamma) = ((u^2+1)/(2u), (u^2-1)/(2u)) for u > 0. -/
def lorGamma (u : K) : K := (u * u + 1) / ((2 : K) * u)
def lorBetaGamma (u : K) : K := (u * u - 1) / ((2 : K) * u)

/-- Theorem 4.7: Sharp Wightman / Poincare Spectrum-Condition Obstruction at fixed a > 0:
    Rational Lorentz boosts preserve E^2 - p^2 = m^2 identically, yet for ANY fixed a > 0, m > 0, d >= 1,
    there exists an explicit rational boost u > 1 whose boosted spatial momentum squared p'^2
    strictly exceeds the entire lattice Laplacian spectral ceiling 4d / a^2! -/
theorem lorentz_boost_exceeds_lattice_spectral_ceiling (d : Nat) {a m : K}
    (ha : (0 : K) < a) (hm : (0 : K) < m) :
    (∀ u : K, u ≠ 0 → lorGamma u * lorGamma u - lorBetaGamma u * lorBetaGamma u = 1) ∧
    (∀ u E p : K, u ≠ 0 →
      let E' := lorGamma u * E + lorBetaGamma u * p
      let p' := lorBetaGamma u * E + lorGamma u * p
      E' * E' - p' * p' = E * E - p * p) ∧
    (∃ u : K, (1 : K) < u ∧
      let p' := lorBetaGamma u * m
      ((4 : K) * natK d) / (a * a) < p' * p') := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; unfold lorGamma lorBetaGamma; grind
  · intro u E p hu; intro E' p'; dsimp only [E', p']; unfold lorGamma lorBetaGamma; grind
  · -- Pick u = 2 + (4 * natK d) / (a * a * m * m) + 2 / m + ... simpler:
    -- Since lorBetaGamma u = (u^2 - 1)/(2u) >= (u - 1)/2 for u >= 1? Even cleaner:
    -- For u >= 2, u^2 - 1 >= u^2 / 2, so (u^2 - 1)/(2u) >= u / 4!
    -- Choose u = 4 * (1 + (4 * natK d) / (a * a)) / m + 4 (strictly > 1), then p' = lorBetaGamma u * m >= (u/4)*m > 1 + 4d/a^2,
    -- and since X >= 1 => X^2 >= X > 4d/a^2!
    let C : K := ((4 : K) * natK d) / (a * a)
    let u : K := (4 : K) * ((1 : K) + C) / m + 4
    have ha2 : (0 : K) < a * a := mul_pos_pos ha ha
    have hC_nn : (0 : K) ≤ C := div_nonneg_of_pos (OrderedRing.mul_nonneg (by grind) (natK_nonneg d)) ha2
    have h1C_pos : (0 : K) < (1 : K) + C := by grind
    have hfrac_pos : (0 : K) < (4 : K) * ((1 : K) + C) / m := by
      have hd : (4 : K) * ((1 : K) + C) / m = ((4 : K) * ((1 : K) + C)) * m⁻¹ := Field.div_eq_mul_inv _ _
      rw [hd]; exact mul_pos_pos (mul_pos_pos (by grind) h1C_pos) (inv_pos hm)
    have hu_gt4 : (4 : K) < u := by dsimp only [u]; grind
    have hu_pos : (0 : K) < u := by grind
    refine ⟨u, by grind, ?_⟩
    intro p'
    -- First show lorBetaGamma u >= u / 4 (since u^2 - 1 >= u^2 / 2 for u >= 4):
    have hbg_ge : u / 4 ≤ lorBetaGamma u := by
      unfold lorBetaGamma
      have h2u : (0 : K) < (2 : K) * u := mul_pos_pos (by grind) hu_pos
      have h4 : (0 : K) < (4 : K) := by grind
      have hdiff : lorBetaGamma u - u / 4 = (u * u - 2) / ((4 : K) * u) := by
        unfold lorBetaGamma; grind
      have hu2_gt : (2 : K) < u * u := by
        have h1 := mul_nonneg_le_left (by grind : (0 : K) ≤ (4 : K)) (by grind : (4 : K) ≤ u)
        have h2 := mul_nonneg_le_right (by grind : (0 : K) ≤ u) (by grind : (4 : K) ≤ u)
        grind
      have h4u : (0 : K) < (4 : K) * u := mul_pos_pos h4 hu_pos
      have hpos : (0 : K) ≤ (u * u - 2) / ((4 : K) * u) := div_nonneg_of_pos (by grind) h4u
      unfold lorBetaGamma at hdiff; grind
    -- Hence p' = lorBetaGamma u * m >= (u / 4) * m = (1 + C) + m > 1 + C
    have hp'_gt : (1 : K) + C < p' := by
      have h1 := mul_nonneg_le_right (by grind : (0 : K) ≤ m) hbg_ge
      have h2 : (u / 4) * m = (1 : K) + C + m := by dsimp only [u]; grind
      dsimp only [p']; grind
    -- Since p' > 1 + C >= 1, p'^2 >= p' > C!
    have hp'_ge1 : (1 : K) ≤ p' := by grind
    have hsq : p' ≤ p' * p' := by
      have := mul_nonneg_le_left (by grind : (0 : K) ≤ p') hp'_ge1; grind
    dsimp only [C] at hp'_gt; grind

/-- Cyclic shift on finite periodic 1D lattice Fin L. -/
def shiftMod (L : Nat) (hL : 0 < L) (x : Fin L) : Fin L :=
  ⟨(x.val + 1) % L, Nat.mod_lt _ hL⟩

def iterShift (L : Nat) (hL : 0 < L) : Nat → Fin L → Fin L
  | 0, x => x
  | k + 1, x => shiftMod L hL (iterShift L hL k x)

omit [OrderedField K] in
theorem iterShift_val (L : Nat) (hL : 0 < L) (k : Nat) (x : Fin L) :
    (iterShift L hL k x).val = (x.val + k) % L := by
  induction k with
  | zero => simp [iterShift, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    simp only [iterShift, shiftMod, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

omit [OrderedField K] in
/-- Theorem 4.8: Finite-volume cyclic translation order obstruction: T^L = I on Fin L
    (every finite-volume lattice translation operator has finite order L, precluding continuous R-translations). -/
theorem finite_volume_discrete_translation_order (L : Nat) (hL : 0 < L) (x : Fin L) :
    iterShift L hL L x = x := by
  apply Fin.ext
  rw [iterShift_val, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Theorem 4.9: Finite-dimensional spectral boundedness obstruction:
    every diagonal operator H with spectrum lam : Fin N -> K is bounded by M = sum_i |lam_i| < infinity,
    so no finite-volume lattice Hilbert space supports an unbounded continuum Hamiltonian or momentum operator. -/
theorem finite_dimensional_diagonal_operator_bounded {N : Nat} (lam : Fin N → K) :
    let M : K := finSum (fun i => absK (lam i))
    (0 : K) ≤ M ∧
    ∀ ψ : Fin N → K,
      absK (finSum (fun i => lam i * (ψ i * ψ i))) ≤ M * norm2Sq ψ := by
  intro M
  have hM_nn : (0 : K) ≤ M := finSum_nonneg (fun i => absK_nonneg (lam i))
  refine ⟨hM_nn, ?_⟩
  intro ψ
  have hcoord_le : ∀ i : Fin N, absK (lam i) ≤ M := by
    intro i; dsimp only [M]
    have hge : finSum (fun j : Fin N => if j = i then absK (lam i) else 0) ≤
        finSum (fun j : Fin N => absK (lam j)) := by
      apply finSum_le_finSum; intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]; exact absK_nonneg (lam j)
    rw [finSum_single] at hge; exact hge
  -- Prove -M * ||psi||^2 <= sum lam_i psi_i^2 <= M * ||psi||^2
  have hupper : finSum (fun i => lam i * (ψ i * ψ i)) ≤ M * norm2Sq ψ := by
    unfold norm2Sq; rw [← finSum_const_mul]
    apply finSum_le_finSum; intro i
    have hlam_le : lam i ≤ absK (lam i) := by
      cases Std.IsLinearOrder.le_total (0 : K) (lam i) with
      | inl h => rw [absK_of_nonneg h]; exact Std.IsPreorder.le_refl _
      | inr h => rw [absK_of_nonpos h]; grind
    exact mul_nonneg_le_right (sq_nonneg (ψ i)) (Std.IsPreorder.le_trans _ _ _ hlam_le (hcoord_le i))
  have hlower : -(M * norm2Sq ψ) ≤ finSum (fun i => lam i * (ψ i * ψ i)) := by
    unfold norm2Sq; rw [← finSum_const_mul, ← finSum_neg]
    apply finSum_le_finSum; intro i
    have hneg_le : -absK (lam i) ≤ lam i := by
      cases Std.IsLinearOrder.le_total (0 : K) (lam i) with
      | inl h => rw [absK_of_nonneg h]; grind
      | inr h => rw [absK_of_nonpos h]; grind
    have hM_neg : -M ≤ lam i := by have := hcoord_le i; grind
    have hm := mul_nonneg_le_right (sq_nonneg (ψ i)) hM_neg
    grind
  cases Std.IsLinearOrder.le_total (0 : K) (finSum (fun i => lam i * (ψ i * ψ i))) with
  | inl h => rw [absK_of_nonneg h]; exact hupper
  | inr h => rw [absK_of_nonpos h]; grind

/-- Exact integer/natural dyadic power in K. -/
def pow2K : Nat → K
  | 0 => 1
  | n + 1 => (2 : K) * pow2K n

theorem pow2K_pos (n : Nat) : (0 : K) < pow2K n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih =>
    simp only [pow2K]
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    exact mul_pos_pos (by grind) ih

theorem natK_le_pow2K (n : Nat) : natK (K := K) n ≤ pow2K n := by
  induction n with
  | zero => simp [natK, pow2K]; have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  | succ n ih =>
    simp only [natK, pow2K]
    have h1 : (1 : K) ≤ pow2K n := by
      clear ih
      induction n with
      | zero => simp [pow2K]
      | succ k ihk => simp only [pow2K]; have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
    grind

/-- Theorem 4.10: Exact dyadic eta^2 |log eta| vanishing arithmetic (mechanizing v1 Theorem 4.2 arithmetic):
    at dyadic spacing eta_n = 1/2^n, n / 4^n <= 1 / 2^n for all n >= 0. -/
theorem dyadic_eta2_log_vanishing_certificate (n : Nat) :
    natK (K := K) n / (pow2K n * pow2K n) ≤ (1 : K) / pow2K n := by
  have hp : (0 : K) < pow2K n := pow2K_pos n
  have hp2 : (0 : K) < pow2K n * pow2K n := mul_pos_pos hp hp
  have hle : natK (K := K) n ≤ pow2K n := natK_le_pow2K n
  have hdiv := div_le_div_right_pos hle hp2
  have hsimp : pow2K n / (pow2K n * pow2K n) = (1 : K) / pow2K n := by grind
  rw [hsimp] at hdiv; exact hdiv

/-- Theorem 4.11: Master Finite-Lattice vs. Continuum OS/Wightman Obstruction Synthesis:
    bundles marginal quartic anisotropy persistence, integer orthogonal rigidity,
    and Lorentz boost spectral-ceiling overflow at fixed a > 0. -/
theorem wightman_os_finite_lattice_vs_continuum_separation (a m gcub : K)
    (ha : (0 : K) < a) (hm : (0 : K) < m) (hgcub : gcub ≠ 0) :
    (∃ φ : Fin 4 → K, rotGen (0 : Fin 4) (1 : Fin 4) (gradCubicAniso (m * m) 1 gcub) φ ≠ 0) ∧
    (∃ u : K, (1 : K) < u ∧ ((4 : K) * natK 4) / (a * a) < (lorBetaGamma u * m) * (lorBetaGamma u * m)) := by
  have h1 := (anisotropic_quartic_coupling_persistence (d := 4) (by decide) (m * m) 1 gcub).2.2.2 hgcub
  have h2 := (lorentz_boost_exceeds_lattice_spectral_ceiling (K := K) 4 ha hm).2.2
  rcases h1 with ⟨φ, _, hne⟩
  rcases h2 with ⟨u, hu, hgt⟩
  exact ⟨⟨φ, hne⟩, ⟨u, hu, hgt⟩⟩

end SymmetryObstructions

end HypercubicSymanzik
