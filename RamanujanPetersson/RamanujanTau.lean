module

public import RamanujanPetersson.Assembly.Main

/-!
# The Ramanujan–Petersson conjecture for the τ-function (Deligne's theorem)

The statement of `LeanEval/NumberTheory/RamanujanTau.lean` of `leanprover/lean-eval`, verbatim
(same namespace, names and binders; the `@[eval_problem]` marker of `EvalTools.Markers` is omitted,
it carries no mathematical content).

The Ramanujan τ-function is defined by the Fourier expansion `Δ = ∑_{n ≥ 1} τ(n) qⁿ` of the modular
discriminant `Δ(z) = η(z)²⁴ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴`, the normalised cusp form of weight `12` and
level `1`. Ramanujan (1916) conjectured that `|τ(p)| ≤ 2 p^(11/2)` for every prime `p`; Petersson
generalised the conjecture to all cusp forms, and Deligne proved it in 1974 as a consequence of the
Weil conjectures.

Here `τ n` is the `n`-th `q`-expansion coefficient of mathlib's `ModularForm.discriminant`. The
coefficients are a priori complex, so the bound is on the complex norm `‖τ p‖`.

## Main definitions

* `τ`: the Ramanujan τ-function, `τ n` the `n`-th `q`-expansion coefficient of `Δ`.

## Main results

* `ramanujan_petersson`: `‖τ p‖ ≤ 2 p^(11/2)` for every prime `p`.
-/

@[expose] public section

namespace LeanEval

namespace NumberTheory

namespace RamanujanTauProblem

open ModularForm UpperHalfPlane

/-- The Ramanujan τ-function: the `n`-th `q`-expansion coefficient of the modular discriminant
`Δ = η²⁴`. -/
noncomputable def τ (n : ℕ) : ℂ := (qExpansion 1 discriminant).coeff n

/-- `τ 1 = 1`: the modular discriminant `Δ` is normalised. -/
theorem τ_one : τ 1 = 1 := discriminant_qExpansion_coeff_one

/-- **The Ramanujan–Petersson conjecture for `τ`** (Ramanujan 1916; proved by Deligne in 1974). For
every prime `p`, `|τ(p)| ≤ 2 p^(11/2)`. -/
theorem ramanujan_petersson :
    ∀ p : ℕ, Prime p → ‖τ p‖ ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  intro p hp
  exact RamanujanPetersson.norm_tau_le p hp

end RamanujanTauProblem

end NumberTheory

end LeanEval
