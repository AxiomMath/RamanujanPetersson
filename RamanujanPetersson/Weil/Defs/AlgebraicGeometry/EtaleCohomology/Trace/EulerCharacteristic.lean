module

public import RamanujanPetersson.Weil.Defs.AlgebraicGeometry.EtaleCohomology.Trace.RationalCohomologyFrobenius
public import Mathlib.Topology.KrullDimension
public import RamanujanPetersson.Weil.Definitions

/-!
# The ℓ-adic Euler characteristic of a proper scheme over a finite field

Let `k` be a finite field, `ℓ` a prime and `X` a scheme proper over `k` of dimension `n`. With
`b_ν = dim_{ℚ_ℓ} H^ν(X_k̄, ℚ_ℓ)` the ℓ-adic Betti numbers (`Weil.bettiNumber`), the *Euler
characteristic* of `X` (`Weil.eulerCharacteristic`) is

`χ(X) = ∑_{ν = 0}^{2n} (-1)^ν b_ν`.

Here `n` is `Weil.schemeDimension`, the topological Krull dimension of `X` as a natural number,
which is `0` for the empty scheme; then every cohomology group vanishes and `χ(X) = 0`. These three
definitions are in `RamanujanPetersson.Weil.Definitions`.

## Main results

* `Weil.schemeDimension_eq_of_topologicalKrullDim_eq`: if `X` has topological Krull dimension `n`,
  then `Weil.schemeDimension` is `n`.
* `Weil.eulerCharacteristic_eq_sum_range`: if `X` has dimension `n`, then
  `χ(X) = ∑_{ν = 0}^{2n} (-1)^ν b_ν`.

## References

* [FK] E. Freitag, R. Kiehl, *Étale Cohomology and the Weil Conjecture*, IV.1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace Weil

variable (B : BigEtaleSite.{u}) (X : B.Scheme) {k : Type u} [Field k]
  (f : X.1 ⟶ Spec (.of k)) [IsProper f] (ℓ : ℕ) [Fact ℓ.Prime]

/-- If the topological Krull dimension of `X` is `n`, then `schemeDimension B X = n`. -/
theorem schemeDimension_eq_of_topologicalKrullDim_eq {n : ℕ}
    (h : topologicalKrullDim X.1 = n) : schemeDimension B X = n := by
  simp [schemeDimension, h]

/-- If `X` has dimension `n`, then `χ(X) = ∑_{ν = 0}^{2n} (-1)^ν b_ν`. -/
theorem eulerCharacteristic_eq_sum_range {n : ℕ} (h : topologicalKrullDim X.1 = n) :
    eulerCharacteristic B X f ℓ =
      ∑ ν ∈ Finset.range (2 * n + 1), (-1) ^ ν * (bettiNumber B X f ℓ ν : ℤ) := by
  rw [eulerCharacteristic, schemeDimension_eq_of_topologicalKrullDim_eq B X h]

end Weil
