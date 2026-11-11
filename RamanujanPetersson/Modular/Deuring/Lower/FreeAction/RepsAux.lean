module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
public import RamanujanPetersson.Modular.Deuring.ClassGroup.CoprimeRep
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Bridge
public import RamanujanPetersson.Modular.Deuring.Tate.SSEnd

/-!
# The endomorphism ring of an ordinary curve as an imaginary quadratic order

An endomorphism `u` of an elliptic curve with `u² = s u - m` that is not an integer has
`s² - 4m < 0`. Hence the endomorphism ring `TauCeti.OrdinaryEnd` of an ordinary elliptic curve over
a finite field is an imaginary quadratic order `ℤ[ω]` (a `QOrd`).

## Main results

* `disc_neg_of_not_int`: `s² - 4m < 0` for a non-integral endomorphism `u` with `u² = s u - m`.
* `qord_ordinaryEnd`: the endomorphism ring of an ordinary curve is a `QOrd`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- If an endomorphism `u` of the elliptic curve `W` is not in the image of `ℤ` and
`u * u = s • u - m • 1`, then `s ^ 2 - 4 * m < 0`. -/
theorem disc_neg_of_not_int {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (s m : ℤ) (u : Hom W W) (hu : u * u = s • u - m • (1 : Hom W W))
    (hnot : u ∉ Set.range (Int.cast : ℤ → Hom W W)) : s ^ 2 - 4 * m < 0 := by
  have hsat : ∀ (N : ℤ) (z : ℤ), N ≠ 0 → N • u = (z : Hom W W) → False := by
    intro N z hN h
    exact hnot (Hom.mem_range_of_zsmul_mem_range (ι := Int.castRingHom (Hom W W))
      Int.cast_injective hN ⟨z, by simpa using h.symm⟩)
  set t := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) u 1 with ht
  set d : ℤ := (u.degree : ℤ) with hd
  have h1 := Hom.mul_self_eq_polar_smul_sub_degree u
  have h2 : s • u - m • (1 : Hom W W) = t • u - d • 1 := hu.symm.trans h1
  have hst : s = t := by
    by_contra hne
    have h3 := sub_eq_sub_iff_sub_eq_sub.1 h2
    rw [← sub_smul, ← sub_smul, zsmul_one] at h3
    exact hsat (s - t) (m - d) (sub_ne_zero.2 hne) (by simpa using h3)
  rw [hst] at h2
  have hmd : m = d := by
    have h3 : m • (1 : Hom W W) = d • 1 := sub_right_inj.1 h2
    exact (smul_left_injective ℤ (one_ne_zero : (1 : Hom W W) ≠ 0)) h3
  rw [hst, hmd]
  set U : Hom W W := 2 • u - t • 1 with hU
  have hdual : U.dual = -U := Hom.dual_two_nsmul_sub_polar_smul_one u
  have hUU := Hom.mul_self_eq_neg_degree_of_dual_eq_neg hdual
  have hUU' : U * U = (t ^ 2 - 4 * d) • (1 : Hom W W) := by
    have e : U * U = 4 • (u * u) - (4 * t) • u + (t * t) • (1 : Hom W W) := by
      simp only [hU, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e, h1]
    module
  have hU0 : U ≠ 0 := by
    intro h0
    refine hsat 2 t two_ne_zero ?_
    have h5 : (2 • u : Hom W W) = t • 1 := sub_eq_zero.1 h0
    simpa using h5
  have hdeg : 0 < (U.degree : ℤ) := by
    have := (Hom.degree_eq_zero_iff U).not.2 hU0
    omega
  have h6 : (t ^ 2 - 4 * d) • (1 : Hom W W) = (-(U.degree : ℤ)) • (1 : Hom W W) := by
    rw [← hUU', hUU]; simp
  have := (smul_left_injective ℤ (one_ne_zero : (1 : Hom W W) ≠ 0)) h6
  omega

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [ExpChar F p]

/-- For an ordinary elliptic curve `W` over a finite field of characteristic `p`, the endomorphism
ring `TauCeti.OrdinaryEnd hW` is an imaginary quadratic order: it carries a `QOrd` structure. -/
theorem qord_ordinaryEnd (W : WeierstrassCurve F) [W.IsElliptic] (hW : W.IsOrdinary p) :
    Nonempty (QOrd (TauCeti.OrdinaryEnd hW)) := by
  set e := TauCeti.OrdinaryEnd.ringEquiv hW with he
  let eℤ : TauCeti.OrdinaryEnd hW ≃ₗ[ℤ] Hom W.toAffine W.toAffine := e.toAddEquiv.toIntLinearEquiv
  have : Module.Finite ℤ (Hom W.toAffine W.toAffine) :=
    WeierstrassCurve.module_finite_hom_of_isOrdinary hW
  have : Module.Finite ℤ (TauCeti.OrdinaryEnd hW) := Module.Finite.equiv eℤ.symm
  have hrange : ∀ r : TauCeti.OrdinaryEnd hW,
      e r ∈ Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) ↔
        r ∈ Set.range (Int.cast : ℤ → TauCeti.OrdinaryEnd hW) := by
    intro r
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective (by rw [map_intCast, hk])⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (map_intCast e k).symm⟩
  refine exists_qord (TauCeti.OrdinaryEnd hW) (by
    rw [eℤ.finrank_eq]; exact WeierstrassCurve.finrank_hom_of_isOrdinary hW) ?_ ?_
  · intro n r hn h
    have : n • e r ∈ Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := by
      have := (hrange (n • r)).2 h
      rwa [map_zsmul] at this
    exact (hrange r).1 (Hom.mem_range_of_zsmul_mem_range
      (ι := Int.castRingHom (Hom W.toAffine W.toAffine)) Int.cast_injective hn this)
  · intro s m u hu hnot
    refine disc_neg_of_not_int W.toAffine s m (e u) ?_ (fun h => hnot ((hrange u).1 h))
    have h1 := congrArg e hu
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    simpa [sq, zsmul_eq_mul] using h1

end RamanujanPetersson
