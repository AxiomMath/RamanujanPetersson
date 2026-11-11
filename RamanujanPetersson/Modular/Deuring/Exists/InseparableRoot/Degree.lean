module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# Degree of a root of an irreducible quadratic in `End(W)`

An endomorphism `f` of an elliptic curve with `f² - tf + q = 0` and `t² < 4q` has degree `q`.

## Main results

* `degree_eq_of_quadratic`: `deg f = q`.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- An endomorphism satisfying `f² - t f + q = 0` with `t² < 4 q` has degree `q`. -/
theorem degree_eq_of_quadratic (t q : ℤ) (ht : t ^ 2 < 4 * q) (f : Hom W W)
    (hf : f * f - t • f + q • (1 : Hom W W) = 0) : ((f.degree : ℕ) : ℤ) = q := by
  have h1 := Hom.mul_self_eq_polar_smul_sub_degree f
  set a := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  have h2 : f * f = t • f - q • (1 : Hom W W) := by
    rw [← sub_eq_zero, ← hf]; abel
  have e := h1.symm.trans h2
  have key : (a - t) • f = (d - q) • (1 : Hom W W) := by
    rw [sub_smul, sub_smul]
    calc _ = (a • f - d • (1 : Hom W W)) - (t • f - q • (1 : Hom W W)) +
          (d • (1 : Hom W W) - q • (1 : Hom W W)) := by abel
      _ = _ := by rw [e, sub_self, zero_add]
  by_cases hm : a - t = 0
  · rw [hm, zero_smul] at key
    have := (smul_eq_zero.1 key.symm).resolve_right one_ne_zero
    change d = q
    omega
  · exfalso
    have h3 : ((d - q) * (d - q)) • (1 : Hom W W) =
        ((a - t) * (a - t) * t) • f - ((a - t) * (a - t) * q) • (1 : Hom W W) := by
      calc ((d - q) * (d - q)) • (1 : Hom W W)
          = ((d - q) • (1 : Hom W W)) * ((d - q) • (1 : Hom W W)) := by
            rw [smul_mul_smul_comm, mul_one]
        _ = ((a - t) • f) * ((a - t) • f) := by rw [key]
        _ = ((a - t) * (a - t)) • (f * f) := by rw [smul_mul_smul_comm]
        _ = _ := by rw [h2, smul_sub, smul_smul, smul_smul]
    have h4 : ((a - t) * (a - t) * t) • f = ((a - t) * t * (d - q)) • (1 : Hom W W) := by
      rw [show (a - t) * (a - t) * t = ((a - t) * t) * (a - t) by ring, mul_smul, key, smul_smul]
    rw [h4, ← sub_smul] at h3
    have h5 : ((d - q) * (d - q) - ((a - t) * t * (d - q) - (a - t) * (a - t) * q)) •
        (1 : Hom W W) = 0 := by
      rw [sub_smul, h3, sub_self]
    have h6 := (smul_eq_zero.1 h5).resolve_right one_ne_zero
    have hm2 : 0 < (a - t) ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * (d - q) - t * (a - t))]

end RamanujanPetersson
