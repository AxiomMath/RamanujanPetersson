module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.BaseChange
public import RamanujanPetersson.Modular.Deuring.Exists.SS.Explicit
public import RamanujanPetersson.Modular.Deuring.Exists.SS.Twist
public import RamanujanPetersson.Modular.Deuring.Exists.SS.HurwitzVal

/-!
# The lower bound for `n = 2m` even: `t = 0` and `t² = q`

For `q = p^{2m}`, `(q - 1)/2 · hurwitzP p (4q - t²) ≤ traceCount F_q t` when `t = 0` and when
`t² = q`.

For `t = 0`: if `p ≡ 1 mod 4` the left side is `0`. If `p ≡ 3 mod 4`, `y² = x³ + x` has trace `0`
over `F_p`, so over `F_q` its trace is `2(-p)^m`, of square `4q`; `-1` is a square in `F_q`
(`q ≡ 1 mod 4`), so there are at least `(q - 1)/2` values `a ≠ 0` with
`traceFrob (shortW a 0) = 0`, and `a ↦ (a, 0)` injects them into the set counted by
`traceCount F_q 0`. The left side is `(q - 1)/2`.

For `t² = q`: if `p ≡ 1 mod 3` the left side is `0` (`4q - t² = 3 p^{2m}`). If `p ≡ 2 mod 3`, the
curve `y² = x³ + 1` and `q ≡ 1 mod 3` give at least `(q - 1)/3` values `b ≠ 0` with
`traceFrob (shortW 0 b) = t`, and the left side is `(q - 1)/3`.

## Main results

* `traceCount_zero_ge_even`: the lower bound for `t = 0`.
* `traceCount_ge_of_sq_eq_even`: the lower bound for `t² = q`.
-/

@[expose] public section

namespace RamanujanPetersson

private lemma card_gf (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn

private lemma ringChar_gf (p : ℕ) [Fact p.Prime] (n : ℕ) : ringChar (GaloisField p n) = p :=
  ringChar.eq (GaloisField p n) p

private lemma trace_sq_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (a b : ZMod p)
    (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h0 : traceFrob (shortW a b) = 0) (m : ℕ) (hm : 1 ≤ m) :
    traceFrob (shortW (algebraMap (ZMod p) (GaloisField p (2 * m)) a)
        (algebraMap (ZMod p) (GaloisField p (2 * m)) b)) ^ 2 = 4 * ((p : ℤ) ^ (2 * m)) := by
  rw [traceFrob_baseChange_of_traceFrob_eq_zero p hp5 a b hab h0 (2 * m) (by omega)]
  rw [ite_eq_right (by simp)]
  have e : ((-(p : ℤ)) ^ m) ^ 2 = (p : ℤ) ^ (2 * m) := by
    rw [← pow_mul, mul_comm, pow_mul, neg_sq, ← pow_mul]
  rw [show 2 * m / 2 = m by omega, mul_pow, e]
  norm_num

private lemma p_mod (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (p % 4 = 1 ∨ p % 4 = 3) ∧ (p % 3 = 1 ∨ p % 3 = 2) := by
  have h2 : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

/-- For a prime `p ≥ 5` and `q = p^{2m}` (`m ≥ 1`),
`(q - 1)/2 · hurwitzP p (4q) ≤ traceCount (GaloisField p (2m)) 0`. -/
theorem traceCount_zero_ge_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m) :
    ((p : ℚ) ^ (2 * m) - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ (2 * m)) ≤
      (traceCount (GaloisField p (2 * m)) 0 : ℚ) := by
  rw [hurwitzP_four_pow_even p hp5 m hm]
  by_cases h4 : p % 4 = 3
  swap
  · rw [ite_eq_right h4]; simp
  rw [ite_eq_left h4, mul_one]
  set F := GaloisField p (2 * m)
  have hc : Fintype.card F = p ^ (2 * m) := card_gf p _ (by omega)
  have hF : ringChar F ≠ 2 := by
    rw [ringChar_gf]; intro h; omega
  have hsq1 : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hc, pow_mul]
    have hodd : p % 2 = 1 := by omega
    have : (p ^ 2) % 4 = 1 := by
      have : p % 4 = 3 := h4
      rw [Nat.pow_mod, this]
    rw [Nat.pow_mod, this]; simp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; simp [h4]
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have hab : 4 * (1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by simpa using h4ne
  have h0 := traceFrob_shortW_a_zero_of_not_isSquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) hns 1 one_ne_zero
  have h4q : traceFrob (shortW (1 : F) 0) ^ 2 = 4 * (Fintype.card F : ℤ) := by
    have := trace_sq_even p hp5 1 0 hab h0 m hm
    simpa [hc] using this
  have hT := card_traceFrob_shortW_a_zero_ge hF hsq1 h4q
  have hcq : (Fintype.card F : ℚ) = (p : ℚ) ^ (2 * m) := by rw [hc]; push_cast; rfl
  have hle : (Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0).card ≤
      traceCount F 0 := by
    unfold traceCount
    have hinj : Function.Injective (fun a : F => (a, (0 : F))) := fun x y h => by
      simpa using congrArg Prod.fst h
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ⟨ha, ht⟩, rfl⟩ := hx
    refine ⟨?_, ht⟩
    have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero _ h2F
    simpa using mul_ne_zero this (pow_ne_zero 3 ha)
  have := hT.trans (by exact_mod_cast hle :
      ((Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0).card : ℚ) ≤
        (traceCount F 0 : ℚ))
  rwa [hcq] at this

/-- For a prime `p ≥ 5`, `q = p^{2m}` (`m ≥ 1`) and `t² = q`,
`(q - 1)/2 · hurwitzP p (4q - t²) ≤ traceCount (GaloisField p (2m)) t`. -/
theorem traceCount_ge_of_sq_eq_even (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (t : ℤ) (ht : t ^ 2 = (p : ℤ) ^ (2 * m)) :
    ((p : ℚ) ^ (2 * m) - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ (2 * m) - t ^ 2) ≤
      (traceCount (GaloisField p (2 * m)) t : ℚ) := by
  rw [ht, show 4 * (p : ℤ) ^ (2 * m) - (p : ℤ) ^ (2 * m) = 3 * (p : ℤ) ^ (2 * m) by ring,
    hurwitzP_three_pow_even p hp5 m hm]
  by_cases h3 : p % 3 = 2
  swap
  · rw [ite_eq_right h3]; simp
  rw [ite_eq_left h3]
  set F := GaloisField p (2 * m)
  have hc : Fintype.card F = p ^ (2 * m) := card_gf p _ (by omega)
  have hF : ringChar F ≠ 2 := by
    rw [ringChar_gf]; intro h; omega
  have hF3 : ringChar F ≠ 3 := by
    rw [ringChar_gf]; intro h; omega
  have hcard3 : Fintype.card F % 3 = 1 := by
    rw [hc, pow_mul, Nat.pow_mod, Nat.pow_mod p, h3]
    norm_num
  have h3p : (3 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h27 : (27 : ZMod p) ≠ 0 := by
    have : (27 : ZMod p) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3p
  have hab : 4 * (0 : ZMod p) ^ 3 + 27 * (1 : ZMod p) ^ 2 ≠ 0 := by simpa using h27
  have hcp : Fintype.card (ZMod p) % 3 = 2 := by rw [ZMod.card]; exact h3
  have h0 := traceFrob_shortW_zero_b_of_card_mod_three (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) hcp 1 one_ne_zero
  have h4q : traceFrob (shortW 0 (1 : F)) ^ 2 = 4 * (Fintype.card F : ℤ) := by
    have := trace_sq_even p hp5 0 1 hab h0 m hm
    simpa [hc] using this
  have ht' : t ^ 2 = Fintype.card F := by rw [hc]; exact_mod_cast ht
  have hT := card_traceFrob_shortW_zero_b_ge hF hF3 hcard3 h4q t ht'
  have hcq : (Fintype.card F : ℚ) = (p : ℚ) ^ (2 * m) := by rw [hc]; push_cast; rfl
  have hle : (Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t).card ≤
      traceCount F t := by
    unfold traceCount
    have hinj : Function.Injective (fun b : F => ((0 : F), b)) := fun x y h => by
      simpa using congrArg Prod.snd h
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨b, ⟨hb, htb⟩, rfl⟩ := hx
    refine ⟨?_, htb⟩
    have h27F : (27 : F) ≠ 0 := by
      have h3F : (3 : F) ≠ 0 := by
        intro h
        apply hF3
        have : ringChar F ∣ 3 := ringChar.dvd (by exact_mod_cast h)
        exact (Nat.prime_dvd_prime_iff_eq (by rw [ringChar_gf]; exact Fact.out)
          Nat.prime_three).mp this
      have : (27 : F) = 3 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero _ h3F
    simpa using mul_ne_zero h27F (pow_ne_zero 2 hb)
  have := hT.trans (by exact_mod_cast hle :
      ((Finset.univ.filter fun b : F => b ≠ 0 ∧ traceFrob (shortW 0 b) = t).card : ℚ) ≤
        (traceCount F t : ℚ))
  rw [hcq] at this
  linarith

end RamanujanPetersson
