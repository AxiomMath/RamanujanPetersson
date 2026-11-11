module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.Modular.ShortWeierstrassCoeffs
public import RamanujanPetersson.Modular.ShortWeierstrassPoints

/-!
# From all Weierstrass equations to short ones

`traceFrob` is invariant under variable changes (the point sets are in bijection). In
characteristic `≠ 2, 3` every Weierstrass curve `W` is `C • shortW a b` for exactly one pair
`(a, b)` and exactly one variable change `C` with `u = 1` (`q³` of them), so the sum over all
Weierstrass curves is `q³` times the sum over short ones.

## Main results

* `traceFrob_variableChange'`: `traceFrob (C • W) = traceFrob W`.
* `ellSum_eq_shortSum`: the sum over all elliptic Weierstrass curves is `q³` times the sum over the
  nonsingular short ones.
-/

@[expose] public section

namespace RamanujanPetersson

/-- The trace of Frobenius is invariant under variable changes: `traceFrob (C • W) = traceFrob W`.
-/
theorem traceFrob_variableChange' {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    (C : WeierstrassCurve.VariableChange F) : traceFrob (C • W) = traceFrob W := by
  unfold traceFrob
  rw [natCard_point_varChange]

/-- In characteristic `≠ 2, 3`, the sum of `g (traceFrob W)` over all elliptic Weierstrass curves
`W` over `F` is `q³` times its sum over the nonsingular short curves `y² = x³ + ax + b`, where
`q = #F`. -/
theorem ellSum_eq_shortSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (g : ℤ → ℤ) :
    ellSum F (fun W => g (traceFrob W)) = (Fintype.card F : ℤ) ^ 3 *
      ∑ x : F × F with 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0, g (traceFrob (shortW x.1 x.2)) := by
  unfold ellSum
  rw [Finset.sum_filter, ← Fintype.sum_bijective _ (coeffsOf_bijective h2 h3)
    (fun p => if (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 then
      g (traceFrob (weierstrassOfCoeffs (coeffsOf p))) else 0) _ (fun p => rfl)]
  have key : ∀ p : (F × F) × (F × F × F),
      (if (weierstrassOfCoeffs (coeffsOf p)).Δ ≠ 0 then
        g (traceFrob (weierstrassOfCoeffs (coeffsOf p))) else 0) =
      if 4 * p.1.1 ^ 3 + 27 * p.1.2 ^ 2 ≠ 0 then g (traceFrob (shortW p.1.1 p.1.2)) else 0 := by
    intro p
    rw [weierstrassOfCoeffs_coeffsOf, traceFrob_variableChange']
    have := Δ_coeffsOf_ne_zero_iff h2 p
    rw [weierstrassOfCoeffs_coeffsOf] at this
    simp only [this]
  simp_rw [key]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  simp [Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod, pow_succ, mul_comm, mul_assoc]

end RamanujanPetersson
