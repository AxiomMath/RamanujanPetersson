module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# `ℚ[M₂(ℤ)]` modulo `±1`

The span `pmSpan` of the `[M] - [-M]` is a two-sided ideal of `ℚ[M₂(ℤ)]`, so equality modulo `±1`
(`PMEq`) is a ring congruence, and the quotient `PMQ` is a ring.

## Main definitions

* `pmCon`: `PMEq` as a ring congruence on `ℚ[M₂(ℤ)]`.
* `PMQ`: the quotient ring.
* `pmπ`: the quotient map `ℚ[M₂(ℤ)] →+* PMQ`.

## Main results

* `pmSpan_mul_left`, `pmSpan_mul_right`: `pmSpan` is a two-sided ideal.
* `pmπ_eq_iff`: `pmπ a = pmπ b ↔ PMEq a b`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- `[A] [B] = [AB]`. -/
theorem hk_mul' (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm

/-- `single g c = c • [g]` in `ℚ[M₂(ℤ)]`. -/
theorem single_eq_smul_hk (g : Mat2) (c : ℚ) : (MonoidAlgebra.single g c : HeckeAlg) = c • hk g := by
  simp [MonoidAlgebra.of_apply]

/-- `pmSpan` is closed under left multiplication. -/
theorem pmSpan_mul_left (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : x * a ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => x * (hk M - hk (-M)) ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [mul_sub, hk_mul', hk_mul', Matrix.mul_neg]
      exact Submodule.subset_span ⟨g * M, rfl⟩
    · intro f g hf hg; rw [add_mul]; exact add_mem hf hg
    · intro r f hf; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- `pmSpan` is closed under right multiplication. -/
theorem pmSpan_mul_right (x : HeckeAlg) {a : HeckeAlg} (h : a ∈ pmSpan) : a * x ∈ pmSpan := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M, rfl⟩ := hy
    refine MonoidAlgebra.induction_on (motive := fun x => (hk M - hk (-M)) * x ∈ pmSpan) x ?_ ?_ ?_
    · intro g
      rw [sub_mul, hk_mul', hk_mul', Matrix.neg_mul]
      exact Submodule.subset_span ⟨M * g, rfl⟩
    · intro f g hf hg; rw [mul_add]; exact add_mem hf hg
    · intro r f hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-- `PMEq` (equality modulo `pmSpan`) as a ring congruence on `ℚ[M₂(ℤ)]`. -/
def pmCon : RingCon HeckeAlg where
  r := PMEq
  iseqv := ⟨fun a => by unfold PMEq; simp, fun {a b} h => by
      unfold PMEq at *; rw [← neg_sub]; exact neg_mem h,
    fun {a b c} h1 h2 => by
      unfold PMEq at *; rw [← sub_add_sub_cancel a b c]; exact add_mem h1 h2⟩
  mul' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a * c - b * d = (a - b) * c + b * (c - d) := by noncomm_ring
    rw [this]; exact add_mem (pmSpan_mul_right _ h1) (pmSpan_mul_left _ h2)
  add' {a b c d} h1 h2 := by
    unfold PMEq at *
    have : a + c - (b + d) = (a - b) + (c - d) := by abel
    rw [this]; exact add_mem h1 h2

/-- `ℚ[M₂(ℤ)]` modulo `±1`: the quotient ring by `pmCon`. -/
abbrev PMQ := pmCon.Quotient

/-- The quotient map `ℚ[M₂(ℤ)] →+* PMQ`. -/
def pmπ : HeckeAlg →+* PMQ := pmCon.mk'

/-- `pmπ a = pmπ b ↔ PMEq a b`. -/
theorem pmπ_eq_iff {a b : HeckeAlg} : pmπ a = pmπ b ↔ PMEq a b := Quotient.eq (r := pmCon.toSetoid)

end RamanujanPeterssonGeneral
