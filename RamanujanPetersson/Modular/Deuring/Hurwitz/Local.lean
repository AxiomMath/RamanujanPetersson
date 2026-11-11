module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.LocalAux
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Local analysis at `p`: which index-`p` sublattices carry an integral form

`good p Q j`: `Q ∘ V_j` has all coefficients divisible by `p²`, so that `(Q ∘ V_j)/p²` is again an
integral form. For `Q` of discriminant `p² N`:
* if `p ∤ Q`, exactly one `j` is good;
* if `Q = p Q''`, `j` is good iff `Q''` vanishes mod `p` on the line `j`, so the number of good `j`
  is `1 + (-N/p)` if `p ∤ N`, `1` if `p ∣ N` and `p ∤ Q''`, `p + 1` if `p ∣ Q''`.

## Main definitions

* `good`: `p²` divides all coefficients of `Q ∘ V_j`.

## Main results

* `good_unique`: if `p ∤ Q` and `p² ∣ disc Q`, exactly one `j` is good.
* `card_good_smul`: the number of good `j` for `Q = p • Q''`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- `p²` divides all coefficients of `Q ∘ V_j`. -/
def good (p : ℕ) (Q : QForm) (j : Fin (p + 1)) : Prop :=
  QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p j))

/-- A prime `p ≠ 2` does not divide `2`. -/
theorem not_dvd_two_int {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have : p ∣ 2 := by exact_mod_cast h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

/-- A prime `p ≠ 2` does not divide `4`. -/
theorem not_dvd_four_int {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show (4 : ℤ) = 2 * 2 by norm_num] at h
  exact (hpr.dvd_or_dvd h).elim (not_dvd_two_int hp hp2) (not_dvd_two_int hp hp2)

/-- For a prime `p ≠ 2` and a form `Q` whose coefficients are not all divisible by `p`, with
`p² ∣ disc Q`, exactly one `j` is good. -/
theorem good_unique (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Q : QForm) (hQ : ¬ QForm.Dvd p Q)
    (hd : (p : ℤ) ^ 2 ∣ Q.disc) : ∃! j, good p Q j := by
  have := Fact.mk hp
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp4 := not_dvd_four_int hp hp2
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.Dvd, QForm.disc] at hQ hd
  have hpd : (p : ℤ) ∣ 4 * a * c - b ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hd
  by_cases ha : (p : ℤ) ∣ a
  · have hb : (p : ℤ) ∣ b := by
      refine hpr.dvd_of_dvd_pow (n := 2) ?_
      have := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 4) c) hpd
      simpa using this
    have hc : ¬ (p : ℤ) ∣ c := fun hc => hQ ⟨ha, hb, hc⟩
    refine ⟨Fin.last p, (dvd_comp_cosetRep_last_iff _ hp0).2 ⟨?_, hb⟩, ?_⟩
    · have h4c : ¬ (p : ℤ) ∣ 4 * c := fun h => (hpr.dvd_or_dvd h).elim hp4 hc
      have h1 : (p : ℤ) ^ 2 ∣ a * (4 * c) := by
        have := dvd_add hd (pow_dvd_pow_of_dvd hb 2)
        rwa [show 4 * a * c - b ^ 2 + b ^ 2 = a * (4 * c) by ring] at this
      exact (IsCoprime.pow_left ((hpr.coprime_iff_not_dvd).2 h4c)).dvd_of_dvd_mul_right h1
    · intro j hj
      rcases fin_lt_or_last j with h | h
      · exfalso
        obtain ⟨-, h2⟩ := (dvd_comp_cosetRep_of_lt_iff _ hp0 h).1 hj
        apply hc
        have := dvd_sub (dvd_trans (dvd_pow_self _ two_ne_zero) h2)
          (dvd_add (dvd_mul_of_dvd_left ha (((j : ℕ) : ℤ) ^ 2)) (dvd_mul_of_dvd_left hb (j : ℕ)))
        simp only [QForm.eval] at this
        simpa using this
      · exact h
  · have h2a : ¬ (p : ℤ) ∣ 2 * a := fun h => (hpr.dvd_or_dvd h).elim (not_dvd_two_int hp hp2) ha
    have h4a : ¬ (p : ℤ) ∣ 4 * a := fun h => (hpr.dvd_or_dvd h).elim hp4 ha
    have h2a' : (2 * (a : ZMod p)) ≠ 0 := by
      intro h; apply h2a; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h
    set t : ZMod p := -(b : ZMod p) / (2 * a) with ht
    have key : ∀ k : ℕ, (p : ℤ) ∣ 2 * a * k + b ↔ (k : ZMod p) = t := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ht, eq_div_iff h2a']
      push_cast
      constructor <;> intro h <;> linear_combination h
    have hlt : t.val < p := ZMod.val_lt t
    refine ⟨⟨t.val, by omega⟩, ?_, ?_⟩
    · have hl : ((⟨t.val, by omega⟩ : Fin (p + 1)) : ℕ) < p := hlt
      change QForm.Dvd _ _
      rw [dvd_comp_cosetRep_of_lt_iff _ hp0 hl]
      have h1 : (p : ℤ) ∣ 2 * a * (t.val : ℕ) + b := (key _).2 (by simp)
      refine ⟨h1, ?_⟩
      simp only at h1 ⊢
      have h3 : (p : ℤ) ^ 2 ∣ QForm.eval (a, b, c) (t.val : ℕ) 1 * (4 * a) := by
        have := dvd_add (pow_dvd_pow_of_dvd h1 2) hd
        rw [show QForm.eval (a, b, c) (t.val : ℕ) 1 * (4 * a) =
          (2 * a * (t.val : ℕ) + b) ^ 2 + (4 * a * c - b ^ 2) by unfold QForm.eval; ring]
        exact this
      exact (IsCoprime.pow_left ((hpr.coprime_iff_not_dvd).2 h4a)).dvd_of_dvd_mul_right h3
    · intro j hj
      rcases fin_lt_or_last j with h | h
      · obtain ⟨h1, -⟩ := (dvd_comp_cosetRep_of_lt_iff _ hp0 h).1 hj
        have := (key _).1 h1
        ext
        simp only
        rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt h]
      · subst h
        obtain ⟨h1, -⟩ := (dvd_comp_cosetRep_last_iff _ hp0).1 hj
        exact absurd (dvd_trans (dvd_pow_self _ two_ne_zero) h1) ha

/-- For `j < p`, `j` is good for `p • Q''` iff `p ∣ Q''(j, 1)`. -/
theorem good_smul_of_lt_iff {p : ℕ} (hp : p ≠ 0) (Q'' : QForm) {j : Fin (p + 1)}
    (h : (j : ℕ) < p) : good p (Q''.smul p) j ↔ (p : ℤ) ∣ Q''.eval (j : ℕ) 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  unfold good
  rw [QForm.comp_smul, comp_cosetRep_of_lt _ h]
  simp only [QForm.Dvd, QForm.smul, pow_two, mul_dvd_mul_iff_left hp0]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨⟨Q''.1 * p, by ring⟩, ⟨2 * Q''.1 * (j : ℕ) + Q''.2.1, by ring⟩, h⟩

/-- `j = p` is good for `p • Q''` iff `p` divides the first coefficient of `Q''`. -/
theorem good_smul_last_iff {p : ℕ} (hp : p ≠ 0) (Q'' : QForm) :
    good p (Q''.smul p) (Fin.last p) ↔ (p : ℤ) ∣ Q''.1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  unfold good
  rw [QForm.comp_smul, comp_cosetRep_last]
  simp only [QForm.Dvd, QForm.smul, pow_two, mul_dvd_mul_iff_left hp0]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, ⟨Q''.2.1, by ring⟩, ⟨Q''.2.2 * p, by ring⟩⟩

/-- The good `j < p` for `p • Q''` correspond to the roots of `Q''(x, 1)` mod `p`: their number is
the number of roots in `ZMod p` of `a x² + b x + c`, `Q'' = [a, b, c]`. -/
theorem card_good_smul_aux (p : ℕ) [Fact p.Prime] (Q'' : QForm)
    [DecidablePred (good p (Q''.smul p))] :
    (∑ i : Fin p, if good p (Q''.smul p) i.castSucc then 1 else 0) =
      #{x : ZMod p |
        (Q''.1 : ZMod p) * x ^ 2 + (Q''.2.1 : ZMod p) * x + (Q''.2.2 : ZMod p) = 0} := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hg : ∀ i : Fin p, good p (Q''.smul p) i.castSucc ↔
      (Q''.1 : ZMod p) * ((i : ℕ) : ZMod p) ^ 2 + (Q''.2.1 : ZMod p) * ((i : ℕ) : ZMod p)
        + (Q''.2.2 : ZMod p) = 0 := by
    intro i
    rw [good_smul_of_lt_iff hp0 _ (by simp), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [QForm.eval]
  rw [← Finset.card_filter]
  refine Finset.card_nbij' (fun i => ((i : ℕ) : ZMod p)) (fun x => ⟨x.val, ZMod.val_lt x⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact (hg i).1 hi
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [hg]; simpa using hx
  · intro i _
    ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  · intro x _
    simp

/-- Number of good `j` for `Q = p • Q''`, `Q''` of discriminant `N > 0`, `p ≠ 2` prime: it is
`1 + (-N/p)` if `p ∤ N`; if `p ∣ N`, it is `p + 1` when `p` divides all coefficients of `Q''` and
`1` otherwise. -/
theorem card_good_smul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Q'' : QForm) (hD : 0 < Q''.disc) :
    (Nat.card {j : Fin (p + 1) // good p (Q''.smul p) j} : ℤ) =
      if (p : ℤ) ∣ Q''.disc then (if QForm.Dvd p Q'' then (p : ℤ) + 1 else 1)
      else 1 + jacobiSym (-Q''.disc) p := by
  have := Fact.mk hp
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_castSucc,
    card_good_smul_aux, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp only [good_smul_last_iff hp0]
  obtain ⟨a, b, c⟩ := Q''
  simp only [QForm.Dvd, QForm.disc, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set A : ZMod p := (a : ZMod p)
  set B : ZMod p := (b : ZMod p)
  set C : ZMod p := (c : ZMod p)
  have hneg : -(4 * A * C - B ^ 2) = B ^ 2 - 4 * A * C := by ring
  rw [hneg]
  by_cases hA : A = 0
  · simp only [hA, zero_mul, zero_add, ite_true, mul_zero, zero_sub]
    by_cases hB : B = 0
    · simp only [hB, zero_mul, zero_add, neg_zero, pow_two, mul_zero, ite_true, true_and]
      by_cases hC : C = 0
      · simp [hC, ZMod.card]
      · simp [hC]
    · have h1 : #{x : ZMod p | B * x + C = 0} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨-C / B, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; field_simp; linear_combination h
        · intro h; rw [h]; field_simp; ring
      have h2 : -B ^ 2 ≠ 0 := by simpa using hB
      simp [h1, h2, quadraticChar_sq_one' hB]
  · rw [card_quad_roots hF A B C hA]
    simp only [hA, ite_false, false_and, add_zero]
    split_ifs with hd
    · rw [show B ^ 2 - 4 * A * C = 0 by linear_combination -hd]; simp
    · ring

end RamanujanPetersson
