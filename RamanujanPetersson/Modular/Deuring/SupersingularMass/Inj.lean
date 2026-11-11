module

public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Frob
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Isomorphic curves with the same Frobenius multiplier differ by an `F`-rational scaling

If multiplication by `n` acts as the `q`-power map `(x, y) ↦ (x^q, y^q)` on the points of a
Weierstrass curve `W` and on those of its rescaling `C • W` by `C = (u, 0, 0, 0)`, and `C • W` has
a point with both coordinates nonzero, then `u ^ (q - 1) = 1`; over an extension of `F_q` this says
that `u` lies in `F_q`.

## Main results

* `unit_pow_sub_one_eq_one`: `u ^ (q - 1) = 1` under these hypotheses.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open WeierstrassCurve WeierstrassCurve.Affine

/-- Let `C = (u, 0, 0, 0)` be the change of variables scaling by `u`. If on both `W` and `C • W`
multiplication by `n` sends every affine point `(x, y)` to `(x ^ q, y ^ q)`, and `(x, y)` is an
affine point of `C • W` with `x ≠ 0` and `y ≠ 0`, then `u ^ (q - 1) = 1`. -/
theorem unit_pow_sub_one_eq_one {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (u : Kˣ) (n : ℤ) (q : ℕ) (hq : 0 < q)
    (hW : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', n • (Point.some x y h : W.toAffine.Point) = Point.some (x ^ q) (y ^ q) h')
    (hV : ∀ x y (h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Nonsingular x y),
      ∃ h', n • (Point.some x y h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Point) =
        Point.some (x ^ q) (y ^ q) h')
    (x y : K) (h : ((⟨u, 0, 0, 0⟩ : VariableChange K) • W).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hy : y ≠ 0) : (u : K) ^ (q - 1) = 1 := by
  set C : VariableChange K := ⟨u, 0, 0, 0⟩ with hC
  obtain ⟨h1, e1⟩ := hV x y h
  have e2 : n • (Point.addEquivVariableChange W C (Point.some x y h)) =
      Point.addEquivVariableChange W C (Point.some (x ^ q) (y ^ q) h1) := by
    rw [← e1, map_zsmul]
  rw [Point.coe_addEquivVariableChange] at e2
  simp only [Point.equivVariableChange_some] at e2
  obtain ⟨h3, e4⟩ := hW _ _ ((variableChange_nonsingular W C x y).mpr h)
  have e5 := e4.symm.trans e2
  injection e5 with e6 e7
  have hu : (u : K) ≠ 0 := u.ne_zero
  simp only [hC, mul_zero, add_zero, zero_mul] at e6 e7
  have a2 : (u : K) ^ q = u := by
    have hxq : x ^ q ≠ 0 := pow_ne_zero _ hx
    have hyq : y ^ q ≠ 0 := pow_ne_zero _ hy
    have b2 : ((u : K) ^ q) ^ 2 = (u : K) ^ 2 := by
      apply mul_right_cancel₀ hxq
      calc ((u : K) ^ q) ^ 2 * x ^ q = ((u : K) ^ 2 * x) ^ q := by ring
        _ = _ := e6
    have b3 : ((u : K) ^ q) ^ 3 = (u : K) ^ 3 := by
      apply mul_right_cancel₀ hyq
      calc ((u : K) ^ q) ^ 3 * y ^ q = ((u : K) ^ 3 * y) ^ q := by ring
        _ = _ := e7
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    calc (u : K) ^ q * (u : K) ^ 2 = (u : K) ^ q * ((u : K) ^ q) ^ 2 := by rw [b2]
      _ = ((u : K) ^ q) ^ 3 := by ring
      _ = (u : K) ^ 3 := b3
      _ = (u : K) * (u : K) ^ 2 := by ring
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at a2
  have := mul_right_cancel₀ hu (a2.trans (one_mul _).symm)
  exact this

end RamanujanPetersson.SS3
