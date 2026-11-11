module

public import RamanujanPetersson.Modular.ES.Action
public import RamanujanPetersson.Modular.ES.TraceVHelper
public import RamanujanPetersson.Modular.ES.TraceVAux

/-!
# `tr(T̃ | V10)` via conjugacy classes and class numbers

`tr(M | V10) = p₁₀(tr M, det M)` (`= symTrace 10`), so (C) gives
`tr(ξ | V10) = ∑_X w(X) p₁₀(t_X, n)`; with the bijection `[[a, b], [c, d]] ↔ cx² + (d - a)xy - by²`
between matrices of determinant `n`, trace `t` and quadratic forms of discriminant `t² - 4n`,
`∑_{X : tr X = ±t} w(X) = -2 H(4n - t²)` (`t ≠ 0`), `-H(4n)` (`t = 0`), with the extended `H`
(`hurwitzExt`; Popa–Zagier (HD)).

## Main results

* `trace_polyAct`: `tr(M | V10) = p₁₀(tr M, det M)`.
* `trace_V10_eq_classSum`: under (C), `tr(ξ | V10) = -∑_t p₁₀(t, n) H_ext(4n - t²)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset Polynomial

/-- `tr(M | V10) = p₁₀(tr M, det M)`, where `p₁₀ = symTrace 10`. -/
theorem trace_polyAct (M : Mat2) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P)) =
      (symTrace 10 M.trace M.det : ℂ) := by
  exact trace_polyAct_eq M _

/-- If `ξ` is supported on determinant `n ≥ 1` and satisfies property (C), then
`tr(ξ | V10) = -∑_{|t| ≤ 2n} p₁₀(t, n) H_ext(4n - t²)`. -/
theorem trace_V10_eq_classSum (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℂ) * (hurwitzExt (4 * n - t ^ 2) : ℂ) := by
  rw [trace_algAct]
  have h1 : ∀ M ∈ ξ.coeff.support,
      (ξ.coeff M : ℂ) *
          LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P))
        = ((ξ.coeff M * (symTrace 10 M.trace n : ℚ) : ℚ) : ℂ) := by
    intro M hM
    rw [trace_polyAct_eq, hS M hM]
    push_cast; rfl
  rw [Finset.sum_congr rfl h1, ← Rat.cast_sum, class_sum_trace n hn ξ hS hC]
  push_cast
  rfl

end RamanujanPetersson
