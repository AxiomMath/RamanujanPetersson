module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.InvariantDifferential

/-!
# Endomorphisms with `α² - 2tα + 4q = 0`

Let `α` be an endomorphism of an elliptic curve with `α² - 2tα + 4q = 0`. If `t² < 4q`, then
`deg α = 4q`. In characteristic `2`, `α` kills the invariant differential, hence is inseparable,
and it kills the `2`-torsion.

## Main results

* `pullbackDifferential_invariant_eq_zero_ex2`: in characteristic `2`, `α` kills the invariant
  differential.
* `degree_eq_ex2`: `deg α = 4q` when `t² < 4q`.
* `pointMap_eq_zero_of_two_nsmul_eq_zero_ex2`: in characteristic `2`, `α` kills `E[2]`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral.ExistsTwo

open TauCeti.Isogeny WeierstrassCurve.Affine

variable {κ : Type*} [Field κ] (W : WeierstrassCurve.Affine κ) [W.IsElliptic]

/-- If an endomorphism kills the invariant differential it pulls every differential back to `0`. -/
theorem pullbackDifferential_eq_zero_of_invariant_ex2 (f : Hom W W)
    (h : f.pullbackDifferential (invariantDifferential W) = 0) : f.pullbackDifferential = 0 := by
  refine LinearMap.ext fun η ↦ ?_
  obtain ⟨c, rfl⟩ := (existsUnique_smul_invariantDifferential W η).exists
  rcases Hom.eq_zero_or_exists_ofIsogeny f with rfl | ⟨a, rfl⟩
  · simp
  · rw [Hom.pullbackDifferential_ofIsogeny] at h ⊢
    simp [h]


section Relation

variable [CharP κ 2]

/-- In characteristic `2`, `(2 : ℤ) • v = 0` in every `κ`-module. -/
theorem two_zsmul_eq_zero_ex2 {M : Type*} [AddCommGroup M] [Module κ M] (v : M) :
    (2 : ℤ) • v = 0 := by
  have h2 : (2 : κ) = 0 := CharP.ofNat_eq_zero κ 2
  have : ((2 : ℤ) : κ) • v = 0 := by
    rw [Int.cast_ofNat, h2, zero_smul]
  rwa [Int.cast_smul_eq_zsmul] at this

/-- An endomorphism with `α² - 2tα + 4q = 0`, in characteristic `2`, kills the invariant
differential. -/
theorem pullbackDifferential_invariant_eq_zero_ex2 (α : Hom W W) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom W W)) :
    α.pullbackDifferential (invariantDifferential W) = 0 := by
  have h1 : (α * α).pullbackDifferential (invariantDifferential W) = 0 := by
    rw [h, Hom.pullbackDifferential_sub_invariantDifferential,
      Hom.pullbackDifferential_zsmul_invariantDifferential, mul_smul, two_zsmul_eq_zero_ex2 (κ := κ)]
    have : (4 * q : ℤ) = 2 * (2 * q) := by ring
    rw [this, Hom.pullbackDifferential_zsmul_invariantDifferential, mul_smul,
      two_zsmul_eq_zero_ex2 (κ := κ)]
    simp
  rcases Hom.eq_zero_or_exists_ofIsogeny α with rfl | ⟨a, rfl⟩
  · simp
  obtain ⟨x, hx⟩ := (existsUnique_smul_invariantDifferential W
    ((Hom.ofIsogeny a).pullbackDifferential (invariantDifferential W))).exists
  have e : (Hom.ofIsogeny a).pullbackDifferential (x • invariantDifferential W) =
      a.fieldPullback x • (Hom.ofIsogeny a).pullbackDifferential (invariantDifferential W) := by
    rw [Hom.pullbackDifferential_ofIsogeny, TauCeti.Isogeny.pullbackDifferential_smul,
      ← Hom.pullbackDifferential_ofIsogeny]
  rw [Hom.mul_def, Hom.pullbackDifferential_comp, LinearMap.comp_apply, ← hx, e, ← hx,
    smul_smul] at h1
  have hx0 : x = 0 := by
    rcases smul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact (map_eq_zero_iff _ a.fieldPullback.injective).mp h3
      · exact h3
    · exact absurd h2 (invariantDifferential_ne_zero W)
  rw [hx0, zero_smul] at hx
  exact hx.symm

end Relation


/-- If `n • 1 = 0` in the endomorphism ring of `W`, then `n = 0`. -/
theorem int_smul_one_eq_zero_ex2 (n : ℤ) (h : n • (1 : Hom W W) = 0) : n = 0 := by
  rw [zsmul_eq_mul] at h
  rw [mul_one] at h
  exact Int.cast_eq_zero.mp h

/-- The degree of an endomorphism with `α² - 2tα + 4q = 0`, `t² < 4q`, is `4q`. -/
theorem degree_eq_ex2 (α : Hom W W) (t q : ℤ) (ht : t ^ 2 < 4 * q)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom W W)) : (α.degree : ℤ) = 4 * q := by
  set T := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) α 1 with hT
  set d : ℤ := (α.degree : ℤ) with hd
  have h' := Hom.mul_self_eq_polar_smul_sub_degree α
  rw [← hT, ← hd] at h'
  have e : (T - 2 * t) • α = (d - 4 * q) • (1 : Hom W W) := by
    have := h'.symm.trans h
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) this
  by_cases hm : T - 2 * t = 0
  · rw [hm, zero_smul] at e
    have := int_smul_one_eq_zero_ex2 W (d - 4 * q) e.symm
    omega
  · exfalso
    set m := T - 2 * t
    set c := d - 4 * q
    have e2 : (m • α) * (m • α) = (c • (1 : Hom W W)) * (c • (1 : Hom W W)) := by rw [e]
    have e3 : (c * c - 2 * t * m * c + 4 * q * m * m) • (1 : Hom W W) = 0 := by
      have : (m • α) * (m • α) = (m * m) • (α * α) := by
        rw [smul_mul_smul_comm]
      rw [this, h] at e2
      simp only [smul_mul_smul_comm, mul_one, smul_sub, smul_smul] at e2
      have e4 : (m * m * (2 * t)) • α = (2 * t * m) • (m • α) := by
        rw [smul_smul]; ring_nf
      rw [e4, e] at e2
      simp only [smul_smul] at e2
      linear_combination (norm := module) -e2
    have := int_smul_one_eq_zero_ex2 W _ e3
    nlinarith [sq_nonneg (c - t * m), sq_pos_of_ne_zero hm]


section Torsion

variable {κ' : Type*} [Field κ'] [ExpChar κ' 2] (E : WeierstrassCurve κ') [E.IsElliptic]

open scoped Classical in

/-- In characteristic `2` an endomorphism with `α² = (2t)α - 4q` kills `E[2]`. -/
theorem pointMap_eq_zero_of_two_nsmul_eq_zero_ex2 (α : Hom E.toAffine E.toAffine) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom E.toAffine E.toAffine))
    (P : E.toAffine.Point) (hP : 2 • P = 0) : α.pointMap P = 0 := by
  have hP' : (2 : ℤ) • P = 0 := by rw [← natCast_zsmul] at hP; simpa using hP
  have h2Q : (2 : ℤ) • α.pointMap P = 0 := by
    exact (Hom.pointMap_zsmul α 2 P).symm.trans (by rw [hP', Hom.pointMap_zero])
  have hQQ : α.pointMap (α.pointMap P) = 0 := by
    have e : (α * α).pointMap P = α.pointMap (α.pointMap P) := by
      rw [Hom.mul_def, Hom.comp_pointMap]
    rw [← e, h, Hom.sub_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap, Hom.one_def,
      Hom.id_pointMap, mul_comm (2 : ℤ) t, mul_smul, h2Q, smul_zero,
      show (4 * q : ℤ) = q * 2 * 2 by ring, mul_smul, mul_smul, hP', smul_zero, smul_zero,
      sub_zero]
  by_contra hQ0
  have h2Qn : (2 : ℕ) • α.pointMap P = 0 := by
    have := h2Q
    rwa [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] at this
  have hcyc := WeierstrassCurve.torsionBy_eq_zmultiples 2 E (Q := α.pointMap P) h2Qn hQ0
  have hPm : P ∈ AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) := by
    refine (Submodule.mem_torsionBy_iff _ _).2 ?_
    simpa using hP'
  have hPm' : P ∈ AddSubgroup.zmultiples (α.pointMap P) := hcyc ▸ hPm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hPm'
  have : α.pointMap P = 0 := by
    calc α.pointMap P = α.pointMap (k • α.pointMap P) := by rw [hk]
      _ = 0 := by rw [Hom.pointMap_zsmul, hQQ, smul_zero]
  exact hQ0 this

/-- In characteristic `2` an endomorphism with `α² = (2t)α - 4q` kills `E[2]`, for any decidable
equality on the field. -/
theorem pointMap_eq_zero_of_two_nsmul_eq_zero_ex2' [DecidableEq κ']
    (α : Hom E.toAffine E.toAffine) (t q : ℤ)
    (h : α * α = (2 * t) • α - (4 * q) • (1 : Hom E.toAffine E.toAffine))
    (P : E.toAffine.Point) (hP : 2 • P = 0) : α.pointMap P = 0 := by
  obtain rfl : ‹DecidableEq κ'› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  exact pointMap_eq_zero_of_two_nsmul_eq_zero_ex2 E α t q h P hP

end Torsion

end RamanujanPeterssonGeneral.ExistsTwo
