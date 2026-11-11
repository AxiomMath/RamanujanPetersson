module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Power sums of unimodular complex numbers

The power sums `∑_{w ∈ W} w ^ n` of a nonempty multiset `W` of complex numbers of norm `1` cannot
be bounded by `K * q ^ n` for all `n ≥ 1` with `0 ≤ q < 1`.

## Main results

* `false_of_unimodular_powerSum`: a multiset of complex numbers of norm `1` containing some `w0`
  has no power sums bounded by `K * q ^ n` for all `n ≥ 1`, where `0 ≤ K` and `0 ≤ q < 1`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- If every element of the multiset `A` has norm at most `ρ`, then the power sum `∑_{γ ∈ A} γ ^ n`
has norm at most `card A * ρ ^ n`. -/
theorem norm_sum_pow_le (A : Multiset ℂ) (ρ : ℝ) (hA : ∀ γ ∈ A, ‖γ‖ ≤ ρ) (n : ℕ) :
    ‖(A.map (· ^ n)).sum‖ ≤ Multiset.card A * ρ ^ n := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    have h1 := ih (fun γ hγ => hA γ (Multiset.mem_cons_of_mem hγ))
    have h2 : ‖a ^ n‖ ≤ ρ ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hA a (Multiset.mem_cons_self _ _)) n
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    calc _ ≤ ‖a ^ n‖ + ‖(A.map (· ^ n)).sum‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith

/-- If every element of the multiset `T` has norm `< s`, then some `ρ < s` bounds the norms of all
elements of `T`. -/
theorem exists_lt_bound (s : ℝ) (T : Multiset ℂ) (hT : ∀ γ ∈ T, ‖γ‖ < s) :
    ∃ ρ < s, ∀ γ ∈ T, ‖γ‖ ≤ ρ := by
  induction T using Multiset.induction with
  | empty => exact ⟨s - 1, by linarith, by simp⟩
  | cons a T ih =>
    obtain ⟨ρ, hρ, h⟩ := ih (fun γ hγ => hT γ (Multiset.mem_cons_of_mem hγ))
    refine ⟨max ρ ‖a‖, max_lt hρ (hT a (Multiset.mem_cons_self _ _)), ?_⟩
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | hγ
    · exact le_max_right _ _
    · exact (h γ hγ).trans (le_max_left _ _)

/-- For a multiset `W` of complex numbers,
`∑_{n < N} (∑_{w ∈ W} w ^ (n + 1)) * c ^ (n + 1) = ∑_{w ∈ W} ∑_{n < N} (w * c) ^ (n + 1)`. -/
theorem sum_pow_mul_geom (W : Multiset ℂ) (c : ℂ) (N : ℕ) :
    ∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)
      = (W.map fun w => ∑ n ∈ range N, (w * c) ^ (n + 1)).sum := by
  induction W using Multiset.induction with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      mul_pow]

/-- Summing `N` over the occurrences of `w0` in the multiset `W` (and `0` over the other elements)
gives `count w0 W * N`. -/
theorem sum_ite_eq (W : Multiset ℂ) (w0 : ℂ) (N : ℕ) :
    (W.map fun w => if w = w0 then (N : ℂ) else 0).sum = (Multiset.count w0 W : ℂ) * N := by
  induction W using Multiset.induction with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = w0
    · subst h; simp; ring
    · simp [h, Ne.symm h]

/-- For `‖z‖ = 1` and `z ≠ 1`, `‖∑_{n < N} z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖`. -/
theorem norm_geom_le (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖1 - z‖ := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  have : ∑ n ∈ range N, z ^ (n + 1) = z * ((z ^ N - 1) / (z - 1)) := by
    simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hz1]
  have hb : ‖z ^ N - 1‖ ≤ 2 := by
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [hz]; norm_num
  rw [this, norm_mul, hz, one_mul, norm_div, norm_sub_rev z 1]
  gcongr

/-- If `W` is a multiset of complex numbers of norm `1` containing `w0`, then its power sums cannot
satisfy `‖∑_{w ∈ W} w ^ n‖ ≤ K * q ^ n` for all `n ≥ 1`, where `0 ≤ K` and `0 ≤ q < 1`. -/
theorem false_of_unimodular_powerSum (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ = 1) (w0 : ℂ)
    (hw0 : w0 ∈ W) (K q : ℝ) (hK0 : 0 ≤ K) (hq : q < 1) (hq0 : 0 ≤ q)
    (h : ∀ n, 1 ≤ n → ‖(W.map (· ^ n)).sum‖ ≤ K * q ^ n) : False := by
  have hw0n : ‖w0‖ = 1 := hW w0 hw0
  have hw00 : w0 ≠ 0 := by intro h; simp [h] at hw0n
  set c := w0⁻¹ with hc
  set B : ℝ := (W.map fun w => 2 / ‖1 - w * c‖).sum with hB
  have hcnt : 1 ≤ Multiset.count w0 W := Multiset.one_le_count_iff_mem.2 hw0
  have hK : ∀ N : ℕ,
      ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖ ≤ K * (q / (1 - q)) := by
    intro N
    calc _ ≤ ∑ n ∈ range N, ‖(W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range N, K * q ^ (n + 1) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_pow, hc, norm_inv, hw0n]
        simpa using h (n + 1) (by omega)
      _ = K * (q * ∑ n ∈ range N, q ^ n) := by
        rw [Finset.mul_sum, Finset.mul_sum]; simp [pow_succ']
      _ ≤ K * (q / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq0 hq
        rw [← Finset.range_eq_Ico] at this
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa using this) hq0
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (q / (1 - q)) + B)
  have hdiff : ‖(W.map fun w => ∑ n ∈ range N, (w * c) ^ (n + 1)).sum
      - (W.map fun w => if w = w0 then (N : ℂ) else 0).sum‖ ≤ B := by
    rw [← Multiset.sum_map_sub]
    refine (norm_multiset_sum_le _).trans ?_
    rw [hB, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun w hw => ?_
    simp only [Function.comp_apply]
    by_cases hww : w = w0
    · subst hww
      have : w * c = 1 := by rw [hc]; field_simp
      simp [this]
    · simp only [hww, ite_false, sub_zero]
      apply norm_geom_le
      · rw [norm_mul, hc, norm_inv, hW w hw, hw0n]; simp
      · intro h1
        apply hww
        have : w = w0 := by
          calc w = w * c * w0 := by rw [hc]; field_simp
            _ = w0 := by rw [h1, one_mul]
        exact this
  rw [← sum_pow_mul_geom, sum_ite_eq] at hdiff
  have h3 : ‖((Multiset.count w0 W : ℂ) * N)‖ ≤
      ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1)‖ +
        ‖∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1) -
          (Multiset.count w0 W : ℂ) * N‖ := by
    have := norm_sub_le (∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1))
      (∑ n ∈ range N, (W.map (· ^ (n + 1))).sum * c ^ (n + 1) - (Multiset.count w0 W : ℂ) * N)
    simpa using this
  have h4 : ‖((Multiset.count w0 W : ℂ) * N)‖ = Multiset.count w0 W * N := by
    rw [norm_mul]; simp
  have h5 : (1 : ℝ) ≤ Multiset.count w0 W := by exact_mod_cast hcnt
  have := hK N
  have h6 : (0 : ℝ) ≤ N := N.cast_nonneg
  nlinarith

end RamanujanPetersson
