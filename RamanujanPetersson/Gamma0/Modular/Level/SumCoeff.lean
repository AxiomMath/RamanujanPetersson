module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Modular.ES.TraceVAux

/-!
# Class sums of an even function of the trace

For `ξ` supported on matrices of determinant `n ≥ 1` and satisfying property (C) of Popa–Zagier,
and an even function `g : ℤ → ℚ`, the coefficients of `ξ` weighted by `g` of the trace sum to
`-∑_{|t| ≤ 2n} g(t) H_ext(4n - t²)`.

## Main results

* `sum_coeff_traceFun`: `∑_M ξ(M) g(tr M) = -∑_{|t| ≤ 2n} g(t) H_ext(4n - t²)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `ξ` supported on determinant `n ≥ 1` with property (C) and `g : ℤ → ℚ` even:
`∑_M ξ(M) g(tr M) = -∑_{|t| ≤ 2n} g(t) hurwitzExt(4n - t²)`. -/
lemma sum_coeff_traceFun (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) (g : ℤ → ℚ) (hg : ∀ t, g (-t) = g t) :
    ∑ M ∈ ξ.coeff.support, ξ.coeff M * g M.trace =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), g t * (hurwitzExt (4 * n - t ^ 2) : ℚ) := by
  classical
  set q : ℤ → ℚ := g with hq
  have hqe : ∀ t, q (-t) = q t := hg
  set N : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * n with hN
  set F : ℕ → ℚ := fun t => if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2)
    with hF
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ range (N + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, ξ.coeff M * q M.trace =
      ∑ t ∈ range (N + 1), q t * F t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfib : ∀ M ∈ ξ.coeff.support.filter (fun M => M.trace.natAbs = t),
        ξ.coeff M * q M.trace = q t * ξ.coeff M := by
      intro M hM
      have h := (Finset.mem_filter.1 hM).2
      have : q M.trace = q t := by
        rcases Int.natAbs_eq M.trace with h' | h'
        · rw [h', h]
        · rw [h', hqe, h]
      rw [this]; ring
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    exact classSum_hurwitzExt n hn ξ.coeff.support ξ.coeff hS hC t
  have step2 : ∑ t ∈ range (N + 1), q t * F t = ∑ t ∈ range (2 * n + 1), q t * F t := by
    symm
    refine Finset.sum_subset (by intro x; simp only [mem_range]; omega) ?_
    intro t ht ht2
    simp only [mem_range, not_lt] at ht ht2
    have : F t = 0 := by
      simp only [hF]
      rw [ite_eq_right (by omega), hurwitzExt_eq_zero_of_gt n hn t (by omega)]; ring
    rw [this]; ring
  rw [step1, step2]
  have := sum_Icc_even (fun t => q t * hurwitzExt (4 * n - t ^ 2)) (fun t => by
    simp [hqe]) (2 * n)
  push_cast at this
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; simp [hF]
  · simp [hF, ht]; ring

end RamanujanPeterssonGeneral
