module

public import RamanujanPetersson.Modular.ES.Action

/-!
# Small lemmas on `algAct`

`algAct` commutes with negation and with finite sums.

## Main results

* `algAct_neg`: `algAct (-ξ) = -algAct ξ`.
* `algAct_sum`: `algAct (∑ i ∈ s, f i) = ∑ i ∈ s, algAct (f i)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- `algAct (-ξ) = -algAct ξ`. -/
theorem algAct_neg (ξ : HeckeAlg) : algAct (-ξ) = -algAct ξ := by
  unfold algAct
  simp [MonoidAlgebra.coeff_neg, Finsupp.support_neg, Finset.sum_neg_distrib]

/-- `algAct (∑ i ∈ s, f i) = ∑ i ∈ s, algAct (f i)`. -/
theorem algAct_sum {ι : Type*} (s : Finset ι) (f : ι → HeckeAlg) :
    algAct (∑ i ∈ s, f i) = ∑ i ∈ s, algAct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algAct_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algAct_add, ih]

end RamanujanPetersson
