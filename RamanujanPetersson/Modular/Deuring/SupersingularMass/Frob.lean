module

public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# Frobenius is multiplication by `r` when `a_E = 2r` and `q = r²`

If `q = r²` and the trace of Frobenius is `2r`, then `π² - 2rπ + r² = (π - r)²` vanishes in the
domain `End(E)`, so `π = [r]`: on points over any extension of `F_q`, the `q`-power map is
multiplication by `r`.

## Main results

* `frob_pt_eq`: if `#F = r²` and `traceFrob W = 2r`, the `#F`-power Frobenius acts on `W(K)` as
  multiplication by `r`, for every field extension `K` of `F`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

/-- If `#F = r²` and `traceFrob W = 2r`, then for every field extension `K` of `F` the `#F`-power
Frobenius map on `W(K)` is multiplication by `r`. -/
theorem frob_pt_eq {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] (r : ℤ) (hq : (Fintype.card F : ℤ) = r ^ 2) (ht : traceFrob W = 2 * r)
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (P : (W.toAffine⁄K).toAffine.Point) :
    Point.map (FiniteField.frobeniusAlgHom F K) P = r • P := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  have hT : W.toAffine.frobeniusTrace = 2 * r := by
    rw [← traceFrob_eq_frobeniusTrace W]; exact ht
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine) with hπ
  have hcard : (Nat.card F : ℤ) = r ^ 2 := by rw [Nat.card_eq_fintype_card]; exact hq
  have h' : π * π = ((2 * r : ℤ) : Hom W.toAffine W.toAffine) * π -
      ((Nat.card F : ℕ) : Hom W.toAffine W.toAffine) := by
    rw [Hom.mul_def, h, hT, zsmul_eq_mul, nsmul_eq_mul, show Hom.id W.toAffine = 1 from rfl,
      mul_one]
  have hn :
      ((Nat.card F : ℕ) : Hom W.toAffine W.toAffine) = ((r : Hom W.toAffine W.toAffine)) ^ 2 := by
    have : ((Nat.card F : ℤ) : Hom W.toAffine W.toAffine) =
        ((r ^ 2 : ℤ) : Hom W.toAffine W.toAffine) := by
      rw [hcard]
    simpa using this
  have h0 : (π - (r : Hom W.toAffine W.toAffine)) * (π - (r : Hom W.toAffine W.toAffine)) = 0 := by
    have hc : π * (r : Hom W.toAffine W.toAffine) = (r : Hom W.toAffine W.toAffine) * π :=
      ((Int.cast_commute r π)).symm
    rw [hn] at h'
    push_cast at h'
    simp only [sub_mul, mul_sub, hc, h']
    noncomm_ring
  have hπr : π = (r : Hom W.toAffine W.toAffine) := sub_eq_zero.1 (mul_self_eq_zero.1 h0)
  have hm := congrArg (fun f => Hom.map f (algebraMap F K)) hπr
  have hrr : (r : Hom W.toAffine W.toAffine) = r • Hom.id W.toAffine := by
    rw [zsmul_eq_mul, show Hom.id W.toAffine = 1 from rfl, mul_one]
  rw [hrr] at hm
  simp only [hπ, Hom.ofIsogeny_map, Hom.map_zsmul, Hom.id_map] at hm
  rw [← baseChangeFrobenius_def (K := K)] at hm
  have hP := congrArg (fun f => Hom.pointMap f P) hm
  have e1 := Hom.pointMap_ofIsogeny_baseChangeFrobenius (K := K) W.toAffine P
  have e2 := Hom.zsmul_pointMap r (Hom.id (W.toAffine.map (algebraMap F K))) P
  have e3 := Hom.id_pointMap P
  refine e1.symm.trans (hP.trans (e2.trans ?_))
  exact congrArg (r • ·) e3

end RamanujanPetersson.SS3
