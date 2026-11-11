module

public import RamanujanPetersson.EllipticCurve.QuadraticTwistTrace
public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.Modular.Deuring.Exists.SS.TwistAuxC

/-!
# Quartic and sextic twists of a curve with `a² = 4q` (character-sum moments)

Let `F` be finite of characteristic `≠ 2, 3`, `q = #F`, `χ` its quadratic character and
`S(a, b) = ∑_x χ(x³ + a x + b) = -traceFrob (shortW a b)`.

For `j = 1728` (`q ≡ 1 mod 4`): `S(u² a, 0) = χ(u) S(a, 0)` (substitute `x ↦ u x`), so `S(·, 0)` is
constant on cosets of `F^×4` and changes sign under a nonsquare factor: `S₂ = -S₀`, `S₃ = -S₁`.
Second moment: `∑_{a ∈ F} S(a, 0)² = 2q(q-1)` (expand, `∑_a χ((a + x²)(a + y²)) = q[x² = y²] - 1`,
`χ(-1) = 1`). Hence `S₀² + S₁² = 4q`; with `S₀² = 4q` we get `S₁ = 0`: every nonsquare `a` gives
trace `0`, and there are `(q-1)/2` of them.

For `j = 0` (`q ≡ 1 mod 3`): `S(0, d³ b) = χ(d) S(0, b)`, so `S(0, ·)` is constant on cosets of
`F^×6`, `S_{k+3} = -S_k`. Moments: `∑_b S(0, b)² = 2q(q-1)` (`#{x³ = y³} = 3q - 2`) and
`∑_b χ(b) S(0, b) = 0`, i.e. `S₀ + S₂ + S₄ = 0`, `S₀² + S₂² + S₄² = 6q`. With `S₀² = 4q`:
`S₂ = S₄ = -S₀/2`, so each `t` with `t² = q` is the trace of the curves in two of the six cosets.

## Main results

* `card_traceFrob_shortW_a_zero_ge`: at least `(q - 1)/2` values `a` give trace `0` for
  `y² = x³ + ax`.
* `card_traceFrob_shortW_zero_b_ge`: at least `(q - 1)/3` values `b` give trace `t` for
  `y² = x³ + b`, for each `t² = q`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- Let `F` be finite of characteristic `≠ 2` with `-1` a square, and suppose `y² = x³ + x` has
trace `τ` with `τ² = 4q`, `q = #F`. Then at least `(q - 1)/2` values `a ≠ 0` have
`traceFrob (shortW a 0) = 0`. -/
theorem card_traceFrob_shortW_a_zero_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h1 : IsSquare (-1 : F))
    (h4q : traceFrob (shortW (1 : F) 0) ^ 2 = 4 * (Fintype.card F : ℤ)) :
    ((Fintype.card F : ℚ) - 1) / 2 ≤ #{a : F | a ≠ 0 ∧ traceFrob (shortW a 0) = 0} := by
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have hS1 : charSumA (1 : F) ^ 2 = 4 * q := by
    have := traceFrob_shortW_a_zero_eq hF (one_ne_zero : (1 : F) ≠ 0)
    rw [this] at h4q
    simpa [neg_sq] using h4q
  have hP : ∀ a : F, quadraticChar F a = 1 → charSumA a ^ 2 = 4 * q := by
    intro a ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare ha0).1 ha
    have hu0 : u ≠ 0 := by rintro rfl; exact ha0 (by simpa using hu)
    have e : a = u ^ 2 * 1 := by rw [hu]; ring
    rw [e, charSumA_sq_mul hu0, mul_pow, sq, ← sq, quadraticChar_sq_one hu0, one_mul, hS1]
  have hmom := sum_charSumA_sq hF h1
  have hcard := card_chi_pos_eq_neg hF (F := F)
  have hcard' := card_chi_pos_add_neg (F := F)
  set T : F → ℤ := fun a => if quadraticChar F a = 1 then 0 else charSumA a ^ 2 with hT
  have hsplit : ∀ a : F, charSumA a ^ 2 = (if quadraticChar F a = 1 then 4 * q else 0) + T a := by
    intro a
    by_cases h : quadraticChar F a = 1
    · simp only [hT, ite_eq_left h, hP a h]; ring
    · simp only [hT, ite_eq_right h]; ring
  have hTsum : ∑ a : F, T a = 0 := by
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul] at hmom
    rw [← hq] at hmom hcard'
    linear_combination hmom - 2 * q * (hcard + hcard')
  have hT0 : ∀ a : F, T a = 0 := by
    have hnn : ∀ a ∈ (Finset.univ : Finset F), 0 ≤ T a := by
      intro a _
      simp only [hT]; split_ifs <;> positivity
    exact fun a => (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hTsum a (Finset.mem_univ a)
  have hN : ∀ a ∈ (Finset.univ.filter fun a : F => quadraticChar F a = -1),
      a ∈ (Finset.univ.filter fun a : F => a ≠ 0 ∧ traceFrob (shortW a 0) = 0) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    refine ⟨ha0, ?_⟩
    have := hT0 a
    simp only [hT] at this
    rw [ite_eq_right (by rw [ha]; decide)] at this
    rw [traceFrob_shortW_a_zero_eq hF ha0, pow_eq_zero_iff (two_ne_zero)  |>.1 this]
    simp
  have hle := Finset.card_le_card hN
  have h2 : (2 : ℚ) * #{a : F | quadraticChar F a = -1} = (Fintype.card F : ℚ) - 1 := by
    have : (2 : ℤ) * #{a : F | quadraticChar F a = -1} = (Fintype.card F : ℤ) - 1 := by
      rw [← hq]; linarith
    exact_mod_cast this
  have : ((Fintype.card F : ℚ) - 1) / 2 ≤ #{a : F | quadraticChar F a = -1} := by linarith
  exact this.trans (by exact_mod_cast hle)

/-- Let `F` be finite of characteristic `≠ 2, 3` with `q = #F ≡ 1 mod 3`, and suppose `y² = x³ + 1`
has trace `τ` with `τ² = 4q`. Then for each `t` with `t² = q`, at least `(q - 1)/3` values `b ≠ 0`
have `traceFrob (shortW 0 b) = t`. -/
theorem card_traceFrob_shortW_zero_b_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) (h3 : Fintype.card F % 3 = 1)
    (h4q : traceFrob (shortW 0 (1 : F)) ^ 2 = 4 * (Fintype.card F : ℤ))
    (t : ℤ) (ht : t ^ 2 = Fintype.card F) :
    ((Fintype.card F : ℚ) - 1) / 3 ≤ #{b : F | b ≠ 0 ∧ traceFrob (shortW 0 b) = t} := by
  refine card_core hF hF3 h3 ?_ t ht
  have := traceFrob_shortW_zero_b_eq hF hF3 (one_ne_zero : (1 : F) ≠ 0)
  rw [this] at h4q
  simpa [neg_sq] using h4q

end RamanujanPetersson
