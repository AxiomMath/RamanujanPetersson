module

public import RamanujanPetersson.Modular.ES.PZElement
public import RamanujanPetersson.Modular.ES.TraceW
public import RamanujanPetersson.Modular.ES.TraceV
public import RamanujanPetersson.Modular.ES.EichlerShimura
public import RamanujanPetersson.Modular.ES.Hyperbolic

/-!
# The Eichler–Selberg trace formula for `S₁₂(SL₂(ℤ))`

`S₁₂ = ℂ Δ` and `T_m Δ = τ(m) Δ`, so `Tr(T_m | S₁₂) = τ(m)`, and the trace formula reads
`τ(m) = -½ ∑_{t² ≤ 4m} h₁₀(t, m) H(4m - t²) - ½ ∑_{d ∣ m} min(d, m/d)¹¹` (Zagier's appendix to
Lang, *Introduction to modular forms*; Popa–Zagier arXiv:1408.4998; Cohen–Strömberg, Thm 12.4.11).
Terms with `t² > 4m` vanish (`hurwitz` of a negative number is `0`), so the sum runs over
`|t| ≤ 2m`.

## Main results

* `tau_eq_eichlerSelberg`: the trace formula for `τ(m)`, `m ≥ 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- **Eichler–Selberg trace formula, weight 12, level 1.** For `m ≥ 1`,
`τ(m) = -½ ∑_{|t| ≤ 2m} p₁₀(t, m) H(4m - t²) - ½ ∑_{d ∣ m} min(d, m/d)¹¹`, where
`p₁₀ = symTrace 10` and `H = hurwitz`. -/
theorem tau_eq_eichlerSelberg (m : ℕ) (hm : 1 ≤ m) :
    tau m = -(1 / 2) * ∑ t ∈ Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace 10 t m : ℂ) * (hurwitz (4 * m - t ^ 2) : ℂ) -
      (1 / 2) * (minDivSum 11 m : ℂ) := by
  obtain ⟨ξ, hS, hA, hB, hC⟩ := exists_pzElement m hm
  have h1 := trace_W10_eq_sigma_add_tau m hm ξ hS hA (algAct_mem_W10 ξ hB)
  rw [trace_W10_eq_trace_V10 ξ hB, trace_V10_eq_classSum m hm ξ hS hC] at h1
  have h2 := congrArg (fun x : ℚ => (x : ℂ)) (sum_symTrace_hurwitzExt_sub m hm)
  push_cast at h2
  simp only [mul_sub, Finset.sum_sub_distrib] at h2
  linear_combination (-(1 : ℂ) / 2) * h1 - (1 / 2 : ℂ) * h2

end RamanujanPetersson
