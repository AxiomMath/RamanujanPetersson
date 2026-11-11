module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Lang's theorem for the group of Weierstrass changes of variables

Over an algebraically closed field `κ`, for the `m`-th power ring endomorphism `σ` (`m > 1`) and
every change of variables `C` there is `β` with `β^σ = β * C`. The equations are solved one
coordinate at a time: `u^(m-1) = u₀`, and three equations `x^m = a x + b`.

## Main results

* `exists_pow_eq_mul_add`: `x^m = ax + b` has a solution (`m > 1`).
* `exists_unit_pow_eq`: `u^m = u u₀` has a unit solution (`m > 1`).
* `exists_map_eq_mul`: Lang's theorem, `β^σ = β * C`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open WeierstrassCurve Polynomial

variable {κ : Type*} [Field κ] [IsAlgClosed κ]

/-- Over an algebraically closed field, `x^m = a x + b` has a solution for `m > 1`. -/
theorem exists_pow_eq_mul_add (m : ℕ) (hm : 1 < m) (a b : κ) : ∃ x : κ, x ^ m = a * x + b := by
  have hdeg : (X ^ m - C a * X - C b : κ[X]).degree = m := by
    have h1 : (C a * X + C b : κ[X]).degree < (X ^ m : κ[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by exact_mod_cast hm)
      · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < m))
    have : (X ^ m - C a * X - C b : κ[X]) = X ^ m - (C a * X + C b) := by ring
    rw [this, degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ m - C a * X - C b : κ[X])
    (by rw [hdeg]; exact_mod_cast (by omega : m ≠ 0))
  refine ⟨x, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hx
  linear_combination hx

/-- Over an algebraically closed field, for `m > 1` and a unit `u₀`, some unit `u` has
`u^m = u u₀`. -/
theorem exists_unit_pow_eq (m : ℕ) (hm : 1 < m) (u₀ : κˣ) : ∃ u : κˣ, u ^ m = u * u₀ := by
  have hdeg : (X ^ (m - 1) - C (u₀ : κ) : κ[X]).degree = (m - 1 : ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < m - 1))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ (m - 1) - C (u₀ : κ) : κ[X])
    (by rw [hdeg]; exact_mod_cast (by omega : m - 1 ≠ 0))
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hx
  have hx' : x ^ (m - 1) = u₀ := sub_eq_zero.1 hx
  have hne : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hx'; exact u₀.ne_zero hx'.symm
  refine ⟨Units.mk0 x hne, Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0]
  rw [← hx', ← pow_succ']
  congr 1; omega

/-- **Lang's theorem for changes of variables.** Over an algebraically closed field, if
`σ(x) = x^m` with `m > 1`, then for every change of variables `C` there is `β` with `β^σ = β * C`.
-/
theorem exists_map_eq_mul (σ : κ →+* κ) (m : ℕ) (hm : 1 < m) (hσ : ∀ x, σ x = x ^ m)
    (C : VariableChange κ) : ∃ β : VariableChange κ, β.map σ = β * C := by
  obtain ⟨u, hu⟩ := exists_unit_pow_eq m hm C.u
  obtain ⟨r, hr⟩ := exists_pow_eq_mul_add m hm ((C.u : κ) ^ 2) C.r
  obtain ⟨s, hs⟩ := exists_pow_eq_mul_add m hm (C.u : κ) C.s
  obtain ⟨t, ht⟩ := exists_pow_eq_mul_add m hm ((C.u : κ) ^ 3) (r * C.s * (C.u : κ) ^ 2 + C.t)
  refine ⟨⟨u, r, s, t⟩, ?_⟩
  rw [VariableChange.mul_def]
  ext
  · simp only [VariableChange.map_u, Units.coe_map, MonoidHom.coe_coe, hσ, Units.val_mul]
    exact congrArg Units.val hu
  · simp only [VariableChange.map_r, hσ]; linear_combination hr
  · simp only [VariableChange.map_s, hσ]; linear_combination hs
  · simp only [VariableChange.map_t, hσ]; linear_combination ht

end RamanujanPetersson.PB
