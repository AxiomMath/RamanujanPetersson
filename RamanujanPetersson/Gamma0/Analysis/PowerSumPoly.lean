module

public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.Gamma0.Analysis.PowerSumPolyAux

/-!
# Power sums with positive multiplicities, polynomially bounded error

Let `L` and `M` be multisets of complex numbers and `0 ≤ r`. If `∑_{γ ∈ L} γⁿ = ∑_{γ ∈ M} γⁿ + R n`
for all `n ≥ 1`, every element of `M` has norm `≤ r`, and `‖R n‖ ≤ C (n + 1)^d rⁿ` for all `n ≥ 1`,
then every element of `L` has norm `≤ r`.

## Main results

* `norm_le_of_powerSum_poly`: under these hypotheses every element of `L` has norm `≤ r`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

/-- Let `L` and `M` be multisets of complex numbers and `0 ≤ r`. If every element of `M` has norm
at most `r`, `‖R n‖ ≤ C (n + 1)^d rⁿ` and `∑_{γ ∈ L} γⁿ = ∑_{γ ∈ M} γⁿ + R n` for all `n ≥ 1`, then
every element of `L` has norm at most `r`. -/
theorem norm_le_of_powerSum_poly (L M : Multiset ℂ) (R : ℕ → ℂ) (C r : ℝ) (d : ℕ) (hr : 0 ≤ r)
    (hM : ∀ γ ∈ M, ‖γ‖ ≤ r) (hR : ∀ n, 1 ≤ n → ‖R n‖ ≤ C * (n + 1) ^ d * r ^ n)
    (h : ∀ n, 1 ≤ n → (L.map (· ^ n)).sum = (M.map (· ^ n)).sum + R n) :
    ∀ γ ∈ L, ‖γ‖ ≤ r := by
  intro γ0 hγ0
  by_contra hlt
  push Not at hlt
  set C' := max C 0 with hC'
  have hC : 0 ≤ C' := le_max_right _ _
  obtain ⟨γ1, hγ1, hmax⟩ := Finset.exists_max_image L.toFinset (fun γ => ‖γ‖)
    ⟨γ0, Multiset.mem_toFinset.2 hγ0⟩
  rw [Multiset.mem_toFinset] at hγ1
  have hmax' : ∀ γ ∈ L, ‖γ‖ ≤ ‖γ1‖ := fun γ hγ => hmax γ (Multiset.mem_toFinset.2 hγ)
  set s := ‖γ1‖ with hs
  have hsr : r < s := hlt.trans_le (hmax' γ0 hγ0)
  have hs0 : 0 < s := hr.trans_lt hsr
  set Ls := L.filter (fun γ => ‖γ‖ = s) with hLs
  set T := L.filter (fun γ => ¬ ‖γ‖ = s) with hT
  have hLT : Ls + T = L := Multiset.filter_add_not _ _
  obtain ⟨ρ, hρ, hρT⟩ := exists_lt_bound s T (fun γ hγ => by
    rw [hT, Multiset.mem_filter] at hγ
    exact lt_of_le_of_ne (hmax' γ hγ.1) hγ.2)
  set ρ' := max ρ r with hρ'
  have hρ's : ρ' < s := max_lt hρ hsr
  have hrρ : r ≤ ρ' := le_max_right _ _
  have hρ'0 : 0 ≤ ρ' := hr.trans hrρ
  set W := Ls.map (fun γ => γ / (s : ℂ)) with hW
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  refine false_of_unimodular_powerSum_poly W ?_ (γ1 / s) ?_
    (Multiset.card M + C' + Multiset.card T) (ρ' / s) d (by positivity) ((div_lt_one hs0).2 hρ's)
    (by positivity) ?_
  · intro w hw
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hw
    rw [hLs, Multiset.mem_filter] at hγ
    rw [norm_div, hγ.2, Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact div_self hs0.ne'
  · exact Multiset.mem_map.2 ⟨γ1, by rw [hLs, Multiset.mem_filter]; exact ⟨hγ1, rfl⟩, rfl⟩
  · intro n hn
    have e1 : (W.map (· ^ n)).sum = (Ls.map (· ^ n)).sum / (s : ℂ) ^ n := by
      rw [hW, Multiset.map_map]
      have e : ∀ a : ℂ, (a / (s : ℂ)) ^ n = a ^ n * ((s : ℂ) ^ n)⁻¹ := by
        intro a; rw [div_pow, div_eq_mul_inv]
      simp only [Function.comp_apply, e]
      rw [Multiset.sum_map_mul_right, div_eq_mul_inv]
    have e2 : (Ls.map (· ^ n)).sum = (M.map (· ^ n)).sum + R n - (T.map (· ^ n)).sum := by
      have := h n hn
      rw [← hLT, Multiset.map_add, Multiset.sum_add] at this
      linear_combination this
    have b1 := norm_sum_pow_le M ρ' (fun γ hγ => (hM γ hγ).trans hrρ) n
    have b2 := norm_sum_pow_le T ρ' (fun γ hγ => (hρT γ hγ).trans (le_max_left _ _)) n
    have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    have hρn : 0 ≤ ρ' ^ n := by positivity
    have b1' : ‖(M.map (· ^ n)).sum‖ ≤ Multiset.card M * (((n : ℝ) + 1) ^ d * ρ' ^ n) :=
      b1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have b2' : ‖(T.map (· ^ n)).sum‖ ≤ Multiset.card T * (((n : ℝ) + 1) ^ d * ρ' ^ n) :=
      b2.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have b3 : ‖R n‖ ≤ C' * (((n : ℝ) + 1) ^ d * ρ' ^ n) := by
      calc ‖R n‖ ≤ C * ((n + 1) ^ d * r ^ n) := by simpa [mul_assoc] using hR n hn
        _ ≤ C' * ((n + 1) ^ d * r ^ n) := by gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    have b4 : ‖(Ls.map (· ^ n)).sum‖ ≤
        (Multiset.card M + C' + Multiset.card T) * (((n : ℝ) + 1) ^ d * ρ' ^ n) := by
      rw [e2]
      calc _ ≤ ‖(M.map (· ^ n)).sum‖ + ‖R n‖ + ‖(T.map (· ^ n)).sum‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ _ := by linarith
    rw [e1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_pow,
      ← mul_div_assoc, mul_assoc]
    gcongr


end RamanujanPeterssonGeneral
