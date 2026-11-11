module

public import RamanujanPetersson.Gamma0.Assembly.Main

/-!
# The Ramanujan–Petersson conjecture for cusp forms on `Γ₀(N)` (Deligne)

Let `f` be a cusp form of weight `k ≥ 2` on `Γ₀(N)` with `a_1 = 1` that is a `T_p`-eigenform for
every prime `p ∤ N`. Then `|a_p| ≤ 2 p^((k-1)/2)` for every prime `p ∤ N` (Deligne 1974).

## Main results

* `ramanujan_petersson`: the bound `‖coeff f p‖ ≤ 2 p^((k-1)/2)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open ModularForm UpperHalfPlane CongruenceSubgroup

/-- **The Ramanujan–Petersson conjecture** (Deligne 1974) for normalized Hecke eigenforms of
weight `k ≥ 2` and level `Γ₀(N)`: `|a_p| ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`. -/
theorem ramanujan_petersson (N : ℕ) [NeZero N] (k : ℤ) (hk : 2 ≤ k)
    (f : CuspForm (Gamma0 N) k) (h₁ : coeff f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c : ℂ, IsHeckeEigenformAt f p c) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖coeff f p‖ ≤ 2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  norm_coeff_le N k hk f h₁ heigen

end RamanujanPeterssonGeneral
