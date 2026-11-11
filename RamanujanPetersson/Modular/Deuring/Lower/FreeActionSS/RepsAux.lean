module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.RepsAux

/-!
# The endomorphism ring of a curve with `a_E² < 4q` as an imaginary quadratic order

For an elliptic curve over a finite field with `a_E² < 4q`, the endomorphism ring `SSEnd` is an
imaginary quadratic order `ℤ[ω]` (a `QOrd`).

## Main results

* `FSS.qord_ssEnd`: `SSEnd` carries a `QOrd` structure.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- For the curve `shortW x.1 x.2` with `a² < 4 #F` (`SSHyp x`), the endomorphism ring `SSEnd x hW`
is an imaginary quadratic order: it carries a `QOrd` structure. -/
theorem qord_ssEnd (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : SSHyp x) :
    Nonempty (QOrd (SSEnd x hW)) := by
  have hπ := SS.frobenius_notMem_range_of_sq_lt (shortW x.1 x.2) hW
  set e := SSEnd.ringEquiv x hW with he
  let eℤ : SSEnd x hW ≃ₗ[ℤ] Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    e.toAddEquiv.toIntLinearEquiv
  have : Module.Finite ℤ (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) :=
    SS.module_finite_hom (shortW x.1 x.2) hπ
  have : Module.Finite ℤ (SSEnd x hW) := Module.Finite.equiv eℤ.symm
  have hrange : ∀ r : SSEnd x hW,
      e r ∈ Set.range (Int.cast : ℤ → Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) ↔
        r ∈ Set.range (Int.cast : ℤ → SSEnd x hW) := by
    intro r
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective (by rw [map_intCast, hk])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (map_intCast e k).symm⟩
  refine exists_qord (SSEnd x hW) (by
    rw [eℤ.finrank_eq]; exact SS.finrank_hom (shortW x.1 x.2) hπ) ?_ ?_
  · intro n r hn h
    have : n • e r ∈
        Set.range (Int.cast : ℤ → Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := by
      have := (hrange (n • r)).2 h
      rwa [map_zsmul] at this
    exact (hrange r).1 (Hom.mem_range_of_zsmul_mem_range
      (ι := Int.castRingHom (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
      Int.cast_injective hn this)
  · intro s m u hu hnot
    refine disc_neg_of_not_int (shortW x.1 x.2).toAffine s m (e u) ?_
      (fun h => hnot ((hrange u).1 h))
    have h1 := congrArg e hu
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    simpa [sq, zsmul_eq_mul] using h1

end FSS

end RamanujanPetersson
