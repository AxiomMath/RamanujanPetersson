module

public import Mathlib

/-!
# A model with good reduction

Let `K` be algebraically closed and `B ⊆ K` a valuation subring whose residue field has
characteristic `≠ 2, 3`. An elliptic curve `E / K` with `j(E) ∈ B` is isomorphic over `K` to a
curve `E₁` with coefficients in `B` whose reduction modulo the maximal ideal of `B` has nonzero
discriminant.

## Main results

* `CM.mem_of_pow_mem`: `xⁿ ∈ B` with `n ≠ 0` implies `x ∈ B`.
* `CM.exists_goodModel`: an elliptic curve with `j ∈ B` has a model over `B` with good reduction.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

section Aux

variable {K : Type*} [Field K] (B : ValuationSubring K)

/-- If `n ≠ 0` in the residue field of `B`, then `n ≠ 0` in `K`. -/
theorem natCast_ne_zero_of_residue {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    (n : K) ≠ 0 := by
  intro hn
  apply h
  have : (n : B) = 0 := Subtype.ext (by simpa using hn)
  rw [← map_natCast (IsLocalRing.residue B), this]; simp

/-- If `n ≠ 0` in the residue field of `B`, then `n` is a unit of `B`. -/
theorem isUnit_natCast_of_residue {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    IsUnit (n : B) := by
  by_contra hu
  exact h (by
    rw [← map_natCast (IsLocalRing.residue B)]; exact (IsLocalRing.residue_eq_zero_iff _).2 hu)

/-- For `n ≠ 0`, `xⁿ ∈ B` implies `x ∈ B`. -/
theorem mem_of_pow_mem {x : K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ B) : x ∈ B := by
  rw [← B.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact le_of_pow_le_pow_left₀ hn zero_le (by simpa using h)

/-- If `n ≠ 0` in the residue field of `B`, then `1/n ∈ B`. -/
theorem inv_natCast_mem {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    ((n : ℕ) : K)⁻¹ ∈ B := by
  obtain ⟨v, hv⟩ := isUnit_natCast_of_residue B h
  have hv' : ((v : B) : K) = (n : K) := by
    have := congrArg Subtype.val hv; simpa using this
  have hmul : (((v⁻¹ : Bˣ) : B) : K) * (n : K) = 1 := by
    have := congrArg (fun x : B => (x : K)) (Units.inv_mul v)
    change ((((v⁻¹ : Bˣ) : B) * (v : B) : B) : K) = ((1 : B) : K) at this
    rw [show ((1 : B) : K) = 1 from rfl, show ((((v⁻¹ : Bˣ) : B) * (v : B) : B) : K) =
      (((v⁻¹ : Bˣ) : B) : K) * ((v : B) : K) from rfl, hv'] at this
    exact this
  have h1 : (((v⁻¹ : Bˣ) : B) : K) = ((n : ℕ) : K)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [← h1]; exact ((v⁻¹ : Bˣ) : B).2

end Aux

/-- Let `K` be algebraically closed, `B ⊆ K` a valuation subring whose residue field has
characteristic `≠ 2, 3`, and `E / K` elliptic with `j(E) ∈ B`. Then a change of variables `C` takes
`E` to a curve `E₁` with coefficients in `B` whose reduction has nonzero discriminant. -/
theorem exists_goodModel {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h2 : (2 : IsLocalRing.ResidueField B) ≠ 0) (h3 : (3 : IsLocalRing.ResidueField B) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have hK2 : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_residue B (n := 2) (by simpa using h2)
  have hK3 : (3 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_residue B (n := 3) (by simpa using h3)
  let : Invertible (2 : K) := invertibleOfNonzero hK2
  let : Invertible (3 : K) := invertibleOfNonzero hK3
  open WeierstrassCurve in
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_pow_nat_eq (E.toShortNF • E).Δ (n := 12) (by norm_num)
  have hΔ0 : (E.toShortNF • E).Δ ≠ 0 := (E.toShortNF • E).Δ'.ne_zero
  have hu0ne : u0 ≠ 0 := by rintro rfl; exact hΔ0 (by rw [← hu0]; norm_num)
  set Es := E.toShortNF • E with hEs
  have : Es.IsShortNF := E.toShortNF_spec
  let C₁ : WeierstrassCurve.VariableChange K := ⟨Units.mk0 u0 hu0ne, 0, 0, 0⟩
  set E' := C₁ • Es with hE'
  have hΔ : E'.Δ = 1 := by
    rw [hE', WeierstrassCurve.variableChange_Δ]
    rw [← hu0]
    simp [C₁, hu0ne]
  have ha1 : E'.a₁ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₁]
  have ha2 : E'.a₂ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₂]
  have ha3 : E'.a₃ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₃]
  have hjE : E'.j = E.j := by
    exact (WeierstrassCurve.variableChange_j Es C₁).trans
      (WeierstrassCurve.variableChange_j E E.toShortNF)
  have hc4 : E'.c₄ = -48 * E'.a₄ := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha1, ha2, ha3]; ring
  have hΔeq : E'.Δ = -(64 * E'.a₄ ^ 3) - 432 * E'.a₆ ^ 2 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1, ha2, ha3]; ring
  have hj3 : (-48 * E'.a₄) ^ 3 ∈ B := by
    have : E'.j = E'.c₄ ^ 3 := by
      simp [WeierstrassCurve.j, WeierstrassCurve.Δ', hΔ]
    rw [← hc4, ← this, hjE]; exact hj
  have n48 : ((48 : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := by
    have : ((48 : ℕ) : IsLocalRing.ResidueField B) = 2 ^ 4 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  have n432 : ((432 : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := by
    have : ((432 : ℕ) : IsLocalRing.ResidueField B) = 2 ^ 4 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have k48 : (48 : K) ≠ 0 := by simpa using natCast_ne_zero_of_residue B n48
  have k432 : (432 : K) ≠ 0 := by simpa using natCast_ne_zero_of_residue B n432
  have i48 := inv_natCast_mem B n48
  have i432 := inv_natCast_mem B n432
  have h4 : E'.a₄ ∈ B := by
    have := mem_of_pow_mem B (by norm_num) hj3
    have h := mul_mem this (neg_mem i48)
    convert h using 1
    push_cast
    field_simp
  have h6 : E'.a₆ ∈ B := by
    refine mem_of_pow_mem B (n := 2) (by norm_num) ?_
    have h :=
      mul_mem (sub_mem (neg_mem (one_mem B)) (mul_mem (natCast_mem B 64) (pow_mem h4 3))) i432
    convert h using 1
    push_cast
    have := hΔeq
    rw [hΔ] at this
    field_simp
    linear_combination this
  let E₁ : WeierstrassCurve B := ⟨0, 0, 0, ⟨E'.a₄, h4⟩, ⟨E'.a₆, h6⟩⟩
  have hmap : E₁.map B.subtype = E' := by
    ext <;> simp [E₁, ha1, ha2, ha3]
  refine ⟨E₁, C₁ * E.toShortNF, ?_, ?_⟩
  · rw [mul_smul, hmap]
  · have h1 : E₁.Δ = 1 := by
      apply (Subtype.val_injective : Function.Injective B.subtype)
      have := WeierstrassCurve.map_Δ E₁ B.subtype
      rw [hmap, hΔ] at this
      exact this.symm.trans rfl
    rw [WeierstrassCurve.map_Δ, h1]; simp





end RamanujanPetersson.CM
