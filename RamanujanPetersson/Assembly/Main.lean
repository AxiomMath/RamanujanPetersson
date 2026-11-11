module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import RamanujanPetersson.Analysis.PowerSumBound
public import RamanujanPetersson.EllipticCurve.SymTrace
public import RamanujanPetersson.EllipticCurve.Hasse
public import RamanujanPetersson.EllipticCurve.JLine
public import RamanujanPetersson.EllipticCurve.EllSumBound
public import RamanujanPetersson.Modular.ModularSide
public import RamanujanPetersson.Modular.SmallPrimes
public import RamanujanPetersson.Geometric.GeometricSide

/-!
# The Ramanujan–Petersson bound for `τ`

For every prime `p`, the Ramanujan `τ`-function satisfies `‖τ(p)‖ ≤ 2 p^(11/2)`.

For `p ≥ 5`, write `τ(p) = α + β` with `α β = p¹¹` and let `q = pⁿ`. Over `F = GaloisField p n` the
sum of `symTrace 10 (traceFrob W) q` over the Weierstrass curves `W` over `F` with `Δ ≠ 0` equals
`-(q - 1) q³ (αⁿ + βⁿ + 1)` (`ellSum_symTrace_ten`). Grouping the curves by `j`-invariant, the
curves with `j ≠ 0, 1728` give `(q - 1) q³` times the sum over `j` of
`symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) q`, which `exists_multisets_sum_symTrace_ten`
writes as `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ` with every element of `M` of norm at most `p^(11/2)`; the
curves with `j = 0` or `j = 1728` contribute at most `22 q⁹` in absolute value. Hence
`∑_{γ ∈ L + {α, β}} γⁿ = ∑_{γ ∈ M} γⁿ + R n` with `‖R n‖ ≤ 45 p^(11n/2)`, and
`norm_le_of_powerSum_eq_of_nonneg` gives `‖α‖, ‖β‖ ≤ p^(11/2)`. For `p = 2, 3` the bound follows
from `τ(2) = -24` and `τ(3) = 252`.

## Main results

* `norm_tau_le_of_five_le`: `‖τ(p)‖ ≤ 2 p^(11/2)` for primes `p ≥ 5`.
* `norm_tau_le`: `‖τ(p)‖ ≤ 2 p^(11/2)` for every prime `p`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a Weierstrass curve `W` with `Δ ≠ 0`, `jOf W = 0` if and only if `c₄ = 0`. -/
lemma jOf_eq_zero_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jOf W = 0 ↔ W.c₄ = 0 := by
  unfold jOf; rw [div_eq_zero_iff]; simp [hΔ]

/-- For a Weierstrass curve `W` with `Δ ≠ 0`, `jOf W = 1728` if and only if `c₆ = 0`. -/
lemma jOf_eq_1728_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jOf W = 1728 ↔ W.c₆ = 0 := by
  unfold jOf; rw [div_eq_iff hΔ]
  have rel := W.c_relation
  constructor
  · intro h
    have : W.c₆ ^ 2 = 0 := by linear_combination h + rel
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · intro h
    linear_combination (-1) * rel + W.c₆ * h

/-- `ellSum F g` is the sum over `j ≠ 0, 1728` of the sums of `g` over the curves with `jOf W = j`,
plus the sum of `g` over the curves with `c₄ = 0` or `c₆ = 0`. -/
lemma ellSum_split {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : WeierstrassCurve F → ℤ) :
    ellSum F g =
      (∑ j ∈ Finset.univ.filter (fun j : F => j ≠ 0 ∧ j ≠ 1728),
        ellSum F (fun W => if jOf W = j then g W else 0)) +
      ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then g W else 0) := by
  unfold ellSum
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hΔ := (Finset.mem_filter.mp ha).2
  rw [Finset.sum_ite_eq]
  by_cases h : (weierstrassOfCoeffs a).c₄ = 0 ∨ (weierstrassOfCoeffs a).c₆ = 0
  · have : ¬ (jOf (weierstrassOfCoeffs a) ≠ 0 ∧ jOf (weierstrassOfCoeffs a) ≠ 1728) := by
      simp only [ne_eq, jOf_eq_zero_iff _ hΔ, jOf_eq_1728_iff _ hΔ]; tauto
    simp [this, h]
  · have : (jOf (weierstrassOfCoeffs a) ≠ 0 ∧ jOf (weierstrassOfCoeffs a) ≠ 1728) := by
      simp only [ne_eq, jOf_eq_zero_iff _ hΔ, jOf_eq_1728_iff _ hΔ]; tauto
    simp [this, h]

/-- In characteristic `≠ 2, 3`, if `|g W| ≤ B` for every curve with `Δ ≠ 0`, then the sum of `g`
over the curves with `c₄ = 0` or `c₆ = 0` has absolute value at most `B * (2 * #F ^ 4)`. -/
lemma abs_rest_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (g : WeierstrassCurve F → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ W : WeierstrassCurve F, W.Δ ≠ 0 → |(g W : ℝ)| ≤ B) :
    |((ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then g W else 0) : ℤ) : ℝ)| ≤
      B * (2 * (Fintype.card F : ℝ) ^ 4) := by
  have hc := card_j_eq_zero_or_1728_le (F := F) h2 h3
  have hc' : ((ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℕ) else 0) : ℕ) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ 4 := by exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc' hB)
  unfold ellSum
  push_cast
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have hΔ := (Finset.mem_filter.mp ha).2
  by_cases h : (weierstrassOfCoeffs a).c₄ = 0 ∨ (weierstrassOfCoeffs a).c₆ = 0
  · simpa [h] using hg _ hΔ
  · simp [h]

/-- For a prime `p ≥ 5`, `2` and `3` are nonzero in `GaloisField p n`. -/
lemma two_three_ne_zero (p n : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : GaloisField p n) ≠ 0 ∧ (3 : GaloisField p n) ≠ 0 := by
  have key : ∀ m : ℕ, 0 < m → m < p → (m : GaloisField p n) ≠ 0 := by
    intro m hm hmp h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p m).mp h
    exact absurd (Nat.le_of_dvd hm this) (by omega)
  exact ⟨by exact_mod_cast key 2 (by omega) (by omega), by exact_mod_cast key 3 (by omega) (by omega)⟩

/-- The Ramanujan–Petersson bound `‖τ(p)‖ ≤ 2 p^(11/2)` for primes `p ≥ 5`. -/
theorem norm_tau_le_of_five_le (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ‖tau p‖ ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, M, hM, hG⟩ := exists_multisets_sum_symTrace_ten p hp5
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((tau p) ^ 2 - 4 * (p : ℂ) ^ 11)
    (by norm_num : 0 < 2)
  set α : ℂ := (tau p + s) / 2 with hα
  set β : ℂ := (tau p - s) / 2 with hβ
  have hαβ : α + β = tau p := by rw [hα, hβ]; ring
  have hprod : α * β = (p : ℂ) ^ 11 := by
    rw [hα, hβ]; linear_combination (-1 / 4 : ℂ) * hs
  set r : ℝ := (p : ℝ) ^ ((11 : ℝ) / 2) with hr
  let T : ℕ → ℤ := fun n => ellSum (GaloisField p n)
    (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then symTrace 10 (traceFrob W) (p ^ n) else 0)
  let R : ℕ → ℂ := fun n =>
    if 1 ≤ n then -1 - (T n : ℂ) / (variableChangeCard (p ^ n) : ℂ) else 0
  have hvcc : ∀ n, 1 ≤ n → (variableChangeCard (p ^ n) : ℝ) = ((p : ℝ) ^ n - 1) * ((p : ℝ) ^ n) ^ 3 := by
    intro n hn
    unfold variableChangeCard
    have : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
    push_cast [Nat.cast_sub this]
    ring
  have hp1 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hQ : ∀ n, 1 ≤ n → (5 : ℝ) ≤ (p : ℝ) ^ n := fun n hn =>
    hp1.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p) hn)
  have key : ∀ n, 1 ≤ n →
      (((L + {α, β}).map (· ^ n)).sum) = (M.map (· ^ n)).sum + R n := by
    intro n hn
    have hcard : Fintype.card (GaloisField p n) = p ^ n := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
    have hsplit := ellSum_split (F := GaloisField p n)
      (fun W => symTrace 10 (traceFrob W) (p ^ n))
    have hj : ∀ j ∈ Finset.univ.filter (fun j : GaloisField p n => j ≠ 0 ∧ j ≠ 1728),
        ellSum (GaloisField p n) (fun W => if jOf W = j
          then symTrace 10 (traceFrob W) (p ^ n) else 0) =
        (variableChangeCard (p ^ n) : ℤ) *
          symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) (p ^ n) := by
      intro j hjm
      have hjm := (Finset.mem_filter.mp hjm).2
      have := ellSum_j_eq (two_three_ne_zero p n hp5).1 (two_three_ne_zero p n hp5).2 j hjm.1 hjm.2 (fun a => symTrace 10 a (p ^ n))
        (fun a => symTrace_neg_of_even 10 ⟨5, rfl⟩ a _)
      simpa [hcard] using this
    rw [Finset.sum_congr rfl hj, ← Finset.mul_sum] at hsplit
    have hMn := ellSum_symTrace_ten p hp5 n hn α β hαβ hprod
    have hGn := hG n hn
    have hcast : (ellSum (GaloisField p n) (fun W => (symTrace 10 (traceFrob W) (p ^ n) : ℂ))) =
        ((ellSum (GaloisField p n) (fun W => symTrace 10 (traceFrob W) (p ^ n)) : ℤ) : ℂ) := by
      unfold ellSum; push_cast; rfl
    rw [hcast, hsplit] at hMn
    push_cast at hMn
    have hv : (variableChangeCard (p ^ n) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < variableChangeCard (p ^ n) := by
        rw [hvcc n hn]
        have h5 := hQ n hn
        have h6 : 0 < (p : ℝ) ^ n - 1 := by linarith
        positivity
      exact_mod_cast this.ne'
    have hSn : ((∑ j ∈ Finset.univ.filter (fun j : GaloisField p n => j ≠ 0 ∧ j ≠ 1728),
        symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) (p ^ n) : ℤ) : ℂ) =
        (L.map (· ^ n)).sum - (M.map (· ^ n)).sum := by
      rw [← hGn]
    simp only [R, ite_eq_left hn, Multiset.map_add, Multiset.sum_add]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    push_cast at hSn
    rw [hSn] at hMn
    have hT : (T n : ℂ) = ((ellSum (GaloisField p n) fun W =>
        if W.c₄ = 0 ∨ W.c₆ = 0 then symTrace 10 (traceFrob W) (p ^ n) else 0 : ℤ) : ℂ) := rfl
    rw [hT]
    field_simp
    linear_combination hMn
  have hR : ∀ n, ‖R n‖ ≤ 45 * r ^ n := by
    intro n
    by_cases hn : 1 ≤ n
    · have h23 := two_three_ne_zero p n hp5
      have hcard : Fintype.card (GaloisField p n) = p ^ n := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
      have h5 := hQ n hn
      set Q : ℝ := (p : ℝ) ^ n with hQdef
      have hTb : |(T n : ℝ)| ≤ (11 * Q ^ 5) * (2 * Q ^ 4) := by
        have := abs_rest_le (F := GaloisField p n) h23.1 h23.2
          (fun W => symTrace 10 (traceFrob W) (p ^ n)) (11 * Q ^ 5) (by positivity) (by
            intro W hΔ
            haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
            have hh := traceFrob_sq_le h23.1 h23.2 W
            rw [hcard] at hh
            have e3 := abs_symTrace_le 10 (traceFrob W) ((p : ℤ) ^ n) (by positivity)
              (by exact_mod_cast hh)
            have e5 : (((10 : ℕ) : ℝ) / 2) = ((5 : ℕ) : ℝ) := by norm_num
            rw [e5, Real.rpow_natCast] at e3
            push_cast at e3 ⊢
            norm_num at e3
            simpa [hQdef] using e3)
        rw [hcard] at this
        simpa [T, hQdef] using this
      have hvQ : (variableChangeCard (p ^ n) : ℝ) = (Q - 1) * Q ^ 3 := hvcc n hn
      have hpos : (0 : ℝ) < (Q - 1) * Q ^ 3 := by
        have h6 : 0 < Q - 1 := by linarith
        positivity
      have hdiv : ‖(T n : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ ≤ 44 * Q ^ 5 := by
        rw [norm_div, Complex.norm_intCast, show ‖(variableChangeCard (p ^ n) : ℂ)‖ =
          (variableChangeCard (p ^ n) : ℝ) by simp, hvQ, div_le_iff₀ hpos]
        refine hTb.trans ?_
        have : 0 ≤ Q ^ 8 * (Q - 2) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      have hQr : Q ^ 5 ≤ r ^ n := by
        have h1 : Q ^ 5 = (p : ℝ) ^ ((n * 5 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, hQdef, ← pow_mul]
        have h2 : r ^ n = (p : ℝ) ^ (((11 : ℝ) / 2) * (n : ℝ)) := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [h1, h2]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      simp only [R, ite_eq_left hn]
      calc ‖-1 - (T n : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖
          ≤ ‖(-1 : ℂ)‖ + ‖(T n : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 44 * Q ^ 5 := by simpa using hdiv
        _ ≤ 45 * Q ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ Q) 5]
        _ ≤ 45 * r ^ n := by linarith
    · have : n = 0 := by omega
      subst this
      simp [R]
  have hall := norm_le_of_powerSum_eq_of_nonneg (L + {α, β}) M R 45 r (by positivity) hM hR key
  have hα' := hall α (by simp)
  have hβ' := hall β (by simp)
  calc ‖tau p‖ = ‖α + β‖ := by rw [hαβ]
    _ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ ≤ 2 * r := by linarith

/-- The Ramanujan–Petersson bound: `‖τ(p)‖ ≤ 2 p^(11/2)` for every prime `p`. -/
theorem norm_tau_le (p : ℕ) (hp : Prime p) : ‖tau p‖ ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  by_cases h5 : 5 ≤ p
  · exact norm_tau_le_of_five_le p hp' h5
  · have h2 := hp'.two_le
    have hc : p = 2 ∨ p = 3 := by interval_cases p <;> simp_all <;> exact absurd hp' (by decide)
    have hs : (11 : ℝ) / 2 = 5 + 1 / 2 := by norm_num
    rcases hc with rfl | rfl
    · rw [tau_two]
      have : (2 : ℝ) ^ ((11 : ℝ) / 2) = 32 * Real.sqrt 2 := by
        rw [hs, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num
      have hsq : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      simp only [Nat.cast_ofNat, this]
      norm_num
      nlinarith
    · rw [tau_three]
      have : (3 : ℝ) ^ ((11 : ℝ) / 2) = 243 * Real.sqrt 3 := by
        rw [hs, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num
      have hsq : (1.7 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      simp only [Nat.cast_ofNat, this]
      norm_num
      nlinarith

end RamanujanPetersson
