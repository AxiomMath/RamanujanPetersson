module

public import RamanujanPetersson.Modular.ES.PZ.PropA
public import RamanujanPetersson.Modular.ES.PZ.PropC

/-!
# The Popa–Zagier Hecke element

Popa–Zagier (arXiv:1711.00327), Theorem 1 and §4: for every `n ≥ 1` there is `T̃_n ∈ ℚ[M₂(ℤ)]`,
supported on matrices of determinant `n`, satisfying properties (A), (B) and (C).

## Main results

* `exists_pzElement`: such an element exists for every `n ≥ 1`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Popa–Zagier, Theorem 1.** For every `n ≥ 1` there is `ξ ∈ ℚ[M₂(ℤ)]` supported on matrices of
determinant `n` that satisfies properties (A), (B) and (C). -/
theorem exists_pzElement (n : ℕ) (hn : 1 ≤ n) :
    ∃ ξ : HeckeAlg, SupportedDet n ξ ∧ PropA n ξ ∧ PropB ξ ∧ PropC n ξ := by
  exact ⟨pzElem n hn, pzElem_supported n hn, pzElem_propA n hn, pzElem_propB n hn,
    pzElem_propC n hn⟩

end RamanujanPetersson
