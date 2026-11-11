module

public import RamanujanPetersson.Nebentypus.AllLevels

/-!
# The Ramanujan–Petersson bound for cusp forms with nebentypus

Let `k ≥ 2`, `N ≥ 1`, and let `χ` be a Dirichlet character mod `N`. If `f` is a cusp form of weight
`k` for `Γ₁(N)` with nebentypus `χ`, normalized by `a₁(f) = 1`, and an eigenform of `T_p` for every
prime `p ∤ N` (`HolomorphicNewform N k χ`), then `|a_p(f)| ≤ 2 p^((k-1)/2)` for every prime
`p ∤ N`.

## Main results

* `ramanujan_petersson`: the bound above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup
open RamanujanPeterssonGeneral

/-- **The Ramanujan–Petersson bound.** For `k ≥ 2` and `f : HolomorphicNewform N k χ`, that is, a
cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`, `a₁(f) = 1`, and an eigenform of `T_p` for
every prime `p ∤ N`, `‖a_p(f)‖ ≤ 2 p ^ ((k - 1) / 2)` for every prime `p ∤ N`. -/
theorem ramanujan_petersson
    (N : ℕ) [NeZero N] (k : ℤ) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ N)
    (f : HolomorphicNewform N k χ) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ‖coeff f.toCuspForm p‖ ≤
        2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨h1, he⟩ := f.to_branch_data
  have h :=
    norm_coeffχ_le N k hk χ
      f.toNebentypusCuspForm h1 he
  simpa [coeffχ_toNebentypusCuspForm,
    RamanujanPeterssonGeneral.ramanujanRadius] using h

end RamanujanPeterssonNebentypus
