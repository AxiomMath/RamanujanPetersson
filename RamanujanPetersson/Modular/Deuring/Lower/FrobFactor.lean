module

public import RamanujanPetersson.Modular.Deuring.SS.Factor
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import Mathlib.Algebra.CharP.Defs

/-!
# Purely inseparable endomorphisms of degree `#F` factor through Frobenius

Let `W` be an elliptic curve over a finite field `F`. An endomorphism `φ` of `W` that is purely
inseparable of degree `#F` is `ι ∘ π`, where `π` is the `#F`-power Frobenius endomorphism and `ι`
is an isogeny of degree one.

## Main results

* `SS.exists_comp_frobenius_eq_of_purelyInseparable`: the factorization `φ = ι ∘ π`, `deg ι = 1`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]

include p in
omit [W.IsElliptic] in
/-- If an endomorphism `φ` of the elliptic curve `W` over the finite field `F` is purely
inseparable (the function field of `W` is purely inseparable over the image of `φ.fieldPullback`)
and has degree `#F`, then `φ = ι.comp (frobeniusIsogeny W.toAffine)` for an isogeny `ι : W → W` of
degree `1`. -/
theorem exists_comp_frobenius_eq_of_purelyInseparable
    (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hpi : IsPurelyInseparable φ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hdeg : φ.degree = Nat.card F) :
    ∃ ι : TauCeti.Isogeny W.toAffine W.toAffine, ι.degree = 1 ∧
      ι.comp (frobeniusIsogeny W.toAffine) = φ := by
  classical
  obtain ⟨hp, f, hq⟩ : p.Prime ∧ ∃ f : ℕ, Nat.card F = p ^ f := by
    rcases expChar_is_prime_or_one F p with hp | rfl
    · have := (expChar_prime_iff (R := F) hp).1 ‹ExpChar F p›
      let _ := Fintype.ofFinite F
      obtain ⟨f, -, hq⟩ := FiniteField.card F p
      exact ⟨hp, f, by rw [Nat.card_eq_fintype_card]; exact hq⟩
    · have := charZero_of_expChar_one' F
      have : Infinite F := .of_injective _ (Nat.cast_injective (R := F))
      exact (not_finite F).elim
  set π := frobeniusIsogeny W.toAffine
  have hdK : Module.finrank φ.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, hdeg, hq]
  have hdR : Module.finrank π.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_frobeniusIsogeny, hq]
  have : FiniteDimensional φ.fieldPullback.fieldRange W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdK]; exact pow_pos hp.pos _)
  have hle : π.fieldPullback.fieldRange ≤ φ.fieldPullback.fieldRange := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow
      φ.fieldPullback.fieldRange W.toAffine.FunctionField p hdK.le w
    have hw : π.fieldPullback w = w ^ p ^ f := by
      rw [fieldPullback_frobeniusIsogeny_apply, hq]
    change π.fieldPullback w ∈ _
    rw [hw, ← hy]
    exact y.2
  have heq : π.fieldPullback.fieldRange = φ.fieldPullback.fieldRange :=
    IntermediateField.eq_of_le_of_finrank_eq' hle (by rw [hdK, hdR])
  obtain ⟨ι, hι, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le π φ).2 heq.ge
  refine ⟨ι, ?_, hι⟩
  have h := congrArg TauCeti.Isogeny.degree hι
  rw [degree_comp, hdeg, degree_frobeniusIsogeny] at h
  exact (Nat.mul_right_cancel Nat.card_pos (h.trans (one_mul _).symm))

end RamanujanPetersson.SS
