module

public import RamanujanPetersson.Modular.ES.TraceVHelper
public import RamanujanPetersson.Modular.ES.Action
public import RamanujanPetersson.Modular.ES.ClassNumberHD
public import RamanujanPetersson.EllipticCurve.SymTrace

/-!
# The trace of `T̃` on `V10` as a sum over traces

The trace of `algAct ξ` on `V10` is the sum of the traces of `polyAct M`, weighted by the
coefficients of `ξ`. Under property (C), these coefficients summed against `p₁₀(tr M, n)` give
`-∑_{|t| ≤ 2n} p₁₀(t, n) H_ext(4n - t²)`, where `p₁₀ = symTrace 10` and `H_ext = hurwitzExt`.

## Main results

* `trace_algAct`: `tr(algAct ξ | V10) = ∑_M ξ(M) tr(polyAct M | V10)`.
* `class_sum_trace`: under (C), `∑_M ξ(M) p₁₀(tr M, n) = -∑_{|t| ≤ 2n} p₁₀(t, n) H_ext(4n - t²)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset Polynomial

/-- `tr(algAct ξ | V10) = ∑_M ξ(M) tr(polyAct M | V10)`, the sum over the support of `ξ`. -/
lemma trace_algAct (ξ : HeckeAlg) :
    LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) *
        LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P)) := by
  have : (algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P) =
      (∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) •
        (polyAct M).restrict (fun P _ => polyAct_mem_V10 M P) : V10 →ₗ[ℂ] V10) := by
    refine LinearMap.ext fun P => Subtype.ext ?_
    simp [algAct, LinearMap.sum_apply]
  rw [this, map_sum]
  simp

/-- For `g : ℤ → ℚ` with `g (-t) = g t`, `∑_{t = -m}^{m} g t = g 0 + ∑_{t = 1}^{m} 2 g t`. -/
lemma sum_Icc_even (g : ℤ → ℚ) (hg : ∀ t, g (-t) = g t) (m : ℕ) :
    ∑ t ∈ Icc (-(m : ℤ)) m, g t = ∑ t ∈ range (m + 1), (if t = 0 then g 0 else 2 * g t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Icc (-(m : ℤ)) m)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ _ (m + 1), hg]
    simp
    ring

/-- For `n ≥ 1` and `t > 2n`, `hurwitzExt (4n - t²) = 0`. -/
lemma hurwitzExt_eq_zero_of_gt (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : 2 * n < t) :
    hurwitzExt (4 * n - (t : ℤ) ^ 2) = 0 := by
  have hneg : ¬ (0 : ℤ) ≤ 4 * n - (t : ℤ) ^ 2 := by
    have : (2 * n : ℤ) < t := by exact_mod_cast ht
    nlinarith
  have hsq : ¬ IsSquare (-(4 * (n : ℤ) - (t : ℤ) ^ 2)) := by
    rintro ⟨r, hr⟩
    set s := r.natAbs with hs
    have h1 : (s : ℤ) ^ 2 = r * r := by rw [hs]; simp [sq]
    have h2 : (t : ℤ) ^ 2 = (s : ℤ) ^ 2 + 4 * n := by linarith
    have h3 : s < t := by
      by_contra h
      have : (t : ℤ) ≤ s := by exact_mod_cast not_lt.1 h
      nlinarith
    have ht' : (2 * n : ℤ) < t := by exact_mod_cast ht
    rcases Nat.lt_or_ge (s + 1) t with h4 | h4
    · have : (s : ℤ) + 2 ≤ t := by exact_mod_cast h4
      nlinarith
    · have : t = s + 1 := by omega
      subst this
      push_cast at h2
      have : 2 * (s : ℤ) + 1 = 4 * n := by nlinarith
      omega
  unfold hurwitzExt
  rw [ite_eq_right hneg, ite_eq_right hsq]

/-- If `ξ` is supported on determinant `n ≥ 1` and satisfies property (C), then
`∑_M ξ(M) p₁₀(tr M, n) = -∑_{|t| ≤ 2n} p₁₀(t, n) H_ext(4n - t²)`, where `p₁₀ = symTrace 10` and
`H_ext = hurwitzExt`. -/
lemma class_sum_trace (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    ∑ M ∈ ξ.coeff.support, ξ.coeff M * (symTrace 10 M.trace n : ℚ) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) : ℚ) := by
  classical
  set q : ℤ → ℚ := fun t => (symTrace 10 t n : ℚ) with hq
  have hqe : ∀ t, q (-t) = q t := fun t => by
    simp only [hq]; rw [symTrace_neg_of_even 10 (by decide)]
  set N : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * n with hN
  set F : ℕ → ℚ :=
    fun t => if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2) with hF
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

end RamanujanPetersson
