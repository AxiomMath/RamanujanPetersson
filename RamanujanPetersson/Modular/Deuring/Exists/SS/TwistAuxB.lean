module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAux

/-!
# Character sums over a finite field: the sums `∑_x χ(x³ + b)`

For a finite field `F` of characteristic `≠ 2, 3` with quadratic character `χ`, `q = #F`, and
`S(b) = ∑_x χ(x³ + b)`: `S(d³ b) = χ(d) S(b)`, `traceFrob (shortW 0 b) = -S(b)` for `b ≠ 0`,
`∑_b χ(b) S(b) = 0`, and, when `q ≡ 1 mod 3`, `∑_b S(b)² = 2q(q - 1)`.

## Main definitions

* `charSumB`: `S(b) = ∑_x χ(x³ + b)`.

## Main results

* `charSumB_cube_mul`: `S(d³ b) = χ(d) S(b)`.
* `traceFrob_shortW_zero_b_eq`: `traceFrob (shortW 0 b) = -S(b)`.
* `sum_chi_mul_charSumB`: `∑_b χ(b) S(b) = 0`.
* `card_cube_pairs`: `#{(x, y) | x³ = y³} = 3q - 2` when `q ≡ 1 mod 3`.
* `sum_charSumB_sq`: `∑_b S(b)² = 2q(q - 1)` when `q ≡ 1 mod 3`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- `3 ≠ 0` in a field of characteristic `≠ 3`. -/
lemma three_ne_zero_of_ringChar (h3 : ringChar F ≠ 3) : (3 : F) ≠ 0 := by
  intro h
  have hd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).1 (by exact_mod_cast h)
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact h3 h1

/-- `S(b) = ∑_x χ(x³ + b)`. -/
noncomputable def charSumB (b : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + b)

/-- `S(d³ b) = χ(d) S(b)` for `d ≠ 0`. -/
lemma charSumB_cube_mul {d : F} (hd : d ≠ 0) (b : F) :
    charSumB (d ^ 3 * b) = quadraticChar F d * charSumB b := by
  unfold charSumB
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change quadraticChar F ((d * y) ^ 3 + d ^ 3 * b) = _
  have : (d * y) ^ 3 + d ^ 3 * b = d ^ 3 * (y ^ 3 + b) := by ring
  rw [this, map_mul, chi_pow_three]

/-- `S(0) = ∑_x χ(x³) = 0` in odd characteristic. -/
lemma charSumB_zero (hF : ringChar F ≠ 2) : charSumB (0 : F) = 0 := by
  unfold charSumB
  simp only [add_zero, chi_pow_three]
  exact sum_chi_eq_zero' hF

/-- In characteristic `≠ 2, 3`, `traceFrob (shortW 0 b) = -S(b)` for `b ≠ 0`. -/
lemma traceFrob_shortW_zero_b_eq (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) {b : F}
    (hb : b ≠ 0) : traceFrob (shortW 0 b) = - charSumB b := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_ringChar hF3
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have := isElliptic_shortW_aux h2 0 b (by simpa using mul_ne_zero h27 (pow_ne_zero 2 hb))
  rw [traceFrob_eq_neg_sum hF (shortW 0 b) rfl rfl]
  simp [shortW, charSumB]

/-- The linear moment: `∑_b χ(b) S(b) = 0` in odd characteristic. -/
lemma sum_chi_mul_charSumB (hF : ringChar F ≠ 2) :
    ∑ b : F, quadraticChar F b * charSumB b = 0 := by
  unfold charSumB
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ b : F, quadraticChar F b * quadraticChar F (x ^ 3 + b) =
      if x = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
    intro x
    have e := sum_chi_mul_add hF (x ^ 3)
    have hx3 : x ^ 3 = 0 ↔ x = 0 := pow_eq_zero_iff (by norm_num)
    simp only [hx3] at e
    rw [← e]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_mul, add_comm (x ^ 3) b]
  simp only [this]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Fintype.card_pos (α := F)
    simp only [ite_true, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]
    push_cast; ring
  · intro x hx; simp [(Finset.mem_erase.1 hx).1]

/-- If `q ≡ 1 mod 3`, `Fˣ` has exactly three cube roots of unity. -/
lemma card_units_cube_roots (h3 : Fintype.card F % 3 = 1) :
    #{z : Fˣ | z ^ 3 = 1} = 3 := by
  have hk := IsCyclic.card_powMonoidHom_ker Fˣ 3
  have hc : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hd : (Nat.card Fˣ).gcd 3 = 3 := by
    apply Nat.gcd_eq_right
    rw [hc]; omega
  rw [hd, Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
  refine Eq.trans ?_ hk
  congr 1

/-- If `q ≡ 1 mod 3` and `x ≠ 0`, exactly three `y` have `y³ = x³`. -/
lemma card_cube_eq (h3 : Fintype.card F % 3 = 1) {x : F} (hx : x ≠ 0) :
    #{y : F | y ^ 3 = x ^ 3} = 3 := by
  refine Eq.trans ?_ (card_units_cube_roots h3)
  symm
  refine Finset.card_bij (fun z _ => x * (z : F)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [mul_pow, ← Units.val_pow_eq_pow_val, hz]; simp
  · intro z1 _ z2 _ h
    exact Units.ext (mul_left_cancel₀ hx h)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy0 : y ≠ 0 := by
      rintro rfl; simp at hy; exact hx (pow_eq_zero_iff (by norm_num) |>.1 hy.symm)
    refine ⟨Units.mk0 (y / x) (div_ne_zero hy0 hx), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Units.ext
      simp [div_pow, hy, pow_ne_zero 3 hx]
    · simp; field_simp

/-- If `q ≡ 1 mod 3`, `∑_x #{y | y³ = x³} = 3q - 2`. -/
lemma card_cube_pairs (h3 : Fintype.card F % 3 = 1) :
    ∑ x : F, (#{y : F | y ^ 3 = x ^ 3} : ℤ) = 3 * Fintype.card F - 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [Finset.sum_congr rfl (g := fun _ => (3 : ℤ))]
  · have h0 : #{y : F | y ^ 3 = (0 : F) ^ 3} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext y; simp [pow_eq_zero_iff]
    rw [h0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have := Fintype.card_pos (α := F)
    simp only [nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]
    push_cast; ring
  · intro x hx
    rw [card_cube_eq h3 (Finset.mem_erase.1 hx).1]; rfl

/-- The second moment of `S`: in odd characteristic with `q ≡ 1 mod 3`, `∑_b S(b)² = 2q(q - 1)`. -/
lemma sum_charSumB_sq (hF : ringChar F ≠ 2) (h3 : Fintype.card F % 3 = 1) :
    ∑ b : F, charSumB b ^ 2 = 2 * Fintype.card F * (Fintype.card F - 1) := by
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have key : ∀ x y : F, ∑ b : F, quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
      q * (if y ^ 3 = x ^ 3 then 1 else 0) - 1 := by
    intro x y
    have : ∀ b : F, quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
        quadraticChar F ((b + x ^ 3) * ((b + x ^ 3) + (y ^ 3 - x ^ 3))) := by
      intro b
      rw [← map_mul]; congr 1; ring
    simp only [this]
    rw [sum_chi_shift hF]
    simp only [sub_eq_zero]
    split_ifs <;> simp [hq]
  have hsq : ∀ b : F, charSumB b ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) := by
    intro b; rw [sq]; unfold charSumB; rw [Finset.sum_mul_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ b : F, ∑ y : F,
      quadraticChar F (x ^ 3 + b) * quadraticChar F (y ^ 3 + b) =
      ∑ y : F, (q * (if y ^ 3 = x ^ 3 then 1 else 0) - 1) := by
    intro x; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => key x y
  simp only [this]
  have e : ∀ x : F, ∑ y : F, (q * (if y ^ 3 = x ^ 3 then (1 : ℤ) else 0) - 1) =
      q * #{y : F | y ^ 3 = x ^ 3} - q := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [hq]
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, card_cube_pairs h3]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hq]
  ring

end RamanujanPetersson
