module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Degree
public import TauCeti.FieldTheory.PurelyInseparable.Exponent
import Mathlib.Algebra.CharP.Defs

/-!
# On a supersingular curve over `F_q`, `π̂ = ι ∘ π` with `ι` of degree one

The dual Frobenius `π̂` is purely inseparable of degree `q`, so its pulled-back function field is
the field of `q`-th powers, which is that of `π`; hence `π̂` factors through `π`.

## Main results

* `exists_dualFrobenius_eq_comp`: for a supersingular elliptic curve `W` over a finite field,
  `π̂ = ι ∘ π` for an isogeny `ι : W → W` of degree `1`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]

/-- If `W` is a supersingular elliptic curve over a finite field `F`, the dual `π̂` of the
`#F`-power Frobenius isogeny `π` of `W` factors as `π̂ = ι ∘ π` for an isogeny `ι : W → W` of
degree `1`. -/
theorem exists_dualFrobenius_eq_comp (hss : W.IsSupersingular p) :
    ∃ ι : TauCeti.Isogeny W.toAffine W.toAffine, ι.degree = 1 ∧
      ι.comp (frobeniusIsogeny W.toAffine) = dualFrobeniusIsogeny W.toAffine := by
  classical
  have hpi := (WeierstrassCurve.isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny p
    W.toAffine).1 hss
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
  set π' := dualFrobeniusIsogeny W.toAffine
  have hdK : Module.finrank π'.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_dualFrobeniusIsogeny, hq]
  have hdR : Module.finrank π.fieldPullback.fieldRange W.toAffine.FunctionField = p ^ f := by
    rw [← degree_def, degree_frobeniusIsogeny, hq]
  have : FiniteDimensional π'.fieldPullback.fieldRange W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdK]; exact pow_pos hp.pos _)
  have hle : π.fieldPullback.fieldRange ≤ π'.fieldPullback.fieldRange := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨y, hy⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow
      π'.fieldPullback.fieldRange W.toAffine.FunctionField p hdK.le w
    have hw : π.fieldPullback w = w ^ p ^ f := by
      rw [fieldPullback_frobeniusIsogeny_apply, hq]
    change π.fieldPullback w ∈ _
    rw [hw, ← hy]
    exact y.2
  have heq : π.fieldPullback.fieldRange = π'.fieldPullback.fieldRange :=
    IntermediateField.eq_of_le_of_finrank_eq' hle (by rw [hdK, hdR])
  obtain ⟨ι, hι, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le π π').2 heq.ge
  refine ⟨ι, ?_, hι⟩
  have h := congrArg TauCeti.Isogeny.degree hι
  rw [degree_comp, degree_dualFrobeniusIsogeny, degree_frobeniusIsogeny] at h
  exact (Nat.mul_right_cancel Nat.card_pos (h.trans (one_mul _).symm))

end RamanujanPetersson.SS
