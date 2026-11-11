module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.SumCoeff

/-!
# The sum of the coefficients of a Popa–Zagier element

For `ξ` supported on matrices of determinant `m ≥ 1` and satisfying property (C) of Popa–Zagier,
the sum of the coefficients of `ξ` is `epsN m = -∑_{|t| ≤ 2m} H_ext(4m - t²)`: the class sum
`sum_coeff_traceFun` with the constant class function `1`.

## Main results

* `sum_coeff_eq_epsN`: `∑_M ξ(M) = epsN m`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `ξ` supported on determinant `m ≥ 1` with property (C), the sum of the coefficients of `ξ`
is `epsN m`. -/
theorem sum_coeff_eq_epsN (m : ℕ) (hm1 : 1 ≤ m) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (hC : PropC m ξ) : ∑ M ∈ ξ.coeff.support, ξ.coeff M = epsN m := by
  have h := sum_coeff_traceFun m hm1 ξ hS hC (fun _ => 1) (fun _ => rfl)
  simp only [mul_one, one_mul] at h
  rw [h, epsN]

end RamanujanPeterssonGeneral
