module

public import RamanujanPetersson.EllipticCurve.QuadraticTwistTrace
public import RamanujanPetersson.Modular.Basic

/-!
# Character sums over a finite field: the family `y² = x³ + ax`

For a finite field `F` of odd characteristic with quadratic character `χ`, `q = #F`, and
`S(a) = ∑_x χ(x³ + ax)`: `S(u² a) = χ(u) S(a)`, `traceFrob (shortW a 0) = -S(a)` for `a ≠ 0`, and,
when `-1` is a square, `∑_a S(a)² = 2q(q - 1)`.

## Main definitions

* `charSumA`: `S(a) = ∑_x χ(x³ + ax)`.

## Main results

* `sum_chi_mul_add`: `∑_a χ(a (a + c)) = q - 1` if `c = 0` and `-1` otherwise.
* `charSumA_sq_mul`: `S(u² a) = χ(u) S(a)`.
* `sum_charSumA_sq`: `∑_a S(a)² = 2q(q - 1)` when `-1` is a square.
* `traceFrob_shortW_a_zero_eq`: `traceFrob (shortW a 0) = -S(a)`.
* `card_chi_pos_eq_neg`: there are as many nonzero squares as nonsquares.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `∑_a χ(a (a + c)) = q - 1` if `c = 0` and `-1` otherwise. -/
lemma sum_chi_mul_add (hF : ringChar F ≠ 2) (c : F) :
    ∑ a : F, quadraticChar F (a * (a + c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  split_ifs with hc
  · subst hc
    have : ∀ a : F, quadraticChar F (a * (a + 0)) = if a = 0 then 0 else 1 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp only [add_zero, ha, ite_false]
        rw [← sq, map_pow, quadraticChar_sq_one ha]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have : (Finset.univ.filter fun a : F => ¬ a = 0) = Finset.univ.erase 0 := by
      ext a; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have := Fintype.card_pos (α := F)
    rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]; simp
  · have h1 : ∀ a : F, quadraticChar F (a * (a + c)) =
        quadraticChar F (1 + c * a⁻¹) - if a = 0 then 1 else 0 := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · simp only [ha, ite_false, sub_zero]
        have : a * (a + c) = a ^ 2 * (1 + c * a⁻¹) := by field_simp
        rw [this, map_mul, map_pow, quadraticChar_sq_one ha, one_mul]
    simp only [h1, Finset.sum_sub_distrib]
    have h2 : ∑ a : F, quadraticChar F (1 + c * a⁻¹) = 0 := by
      rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (inv_involutive (G := F)))]
      simp only [Function.Involutive.coe_toPerm, inv_inv]
      rw [Fintype.sum_equiv ((Equiv.mulLeft₀ c hc).trans (Equiv.addLeft (1 : F)))
        (fun a => quadraticChar F (1 + c * a)) (fun v => quadraticChar F v) (fun a => rfl)]
      simpa using quadraticChar_sum_zero hF
    rw [h2]
    simp

/-- `χ(u³) = χ(u)`. -/
lemma chi_pow_three (u : F) : quadraticChar F (u ^ 3) = quadraticChar F u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [map_pow, pow_succ, quadraticChar_sq_one hu, one_mul]

/-- `S(a) = ∑_x χ(x³ + a x)`. -/
noncomputable def charSumA (a : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + a * x)

/-- `S(u² a) = χ(u) S(a)` for `u ≠ 0`. -/
lemma charSumA_sq_mul {u : F} (hu : u ≠ 0) (a : F) :
    charSumA (u ^ 2 * a) = quadraticChar F u * charSumA a := by
  unfold charSumA
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change quadraticChar F ((u * y) ^ 3 + u ^ 2 * a * (u * y)) = _
  have : (u * y) ^ 3 + u ^ 2 * a * (u * y) = u ^ 3 * (y ^ 3 + a * y) := by ring
  rw [this, map_mul, chi_pow_three]

/-- `∑_a χ((a + e)(a + e + c)) = q - 1` if `c = 0` and `-1` otherwise. -/
lemma sum_chi_shift (hF : ringChar F ≠ 2) (e c : F) :
    ∑ a : F, quadraticChar F ((a + e) * ((a + e) + c)) =
      if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  rw [← sum_chi_mul_add hF c]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun a => rfl)

/-- `∑_x χ(x) = 0` in odd characteristic. -/
lemma sum_chi_eq_zero' (hF : ringChar F ≠ 2) : ∑ x : F, quadraticChar F x = 0 := by
  simpa using quadraticChar_sum_zero hF

/-- `χ(x) χ(x)` is `0` if `x = 0` and `1` otherwise. -/
lemma sum_chi_sq (x : F) : quadraticChar F x * quadraticChar F x = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ← sq, quadraticChar_sq_one hx]

/-- `∑_a [a ≠ 0] = q - 1`. -/
lemma sum_ite_ne_zero : ∑ a : F, (if a = 0 then (0 : ℤ) else 1) = (Fintype.card F : ℤ) - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
  have : (Finset.univ.filter fun a : F => ¬ a = 0) = Finset.univ.erase 0 := by
    ext a; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
  have := Fintype.card_pos (α := F)
  rw [Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (R := ℤ) (by omega : 1 ≤ Fintype.card F)]; simp

/-- The second moment of `S`: in odd characteristic with `-1` a square, `∑_a S(a)² = 2q(q - 1)`. -/
lemma sum_charSumA_sq (hF : ringChar F ≠ 2) (h1 : IsSquare (-1 : F)) :
    ∑ a : F, charSumA a ^ 2 = 2 * Fintype.card F * (Fintype.card F - 1) := by
  have hm1 : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 h1
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set q : ℤ := (Fintype.card F : ℤ) with hq
  have key : ∀ x y : F, ∑ a : F, quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
      quadraticChar F x * quadraticChar F y * (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) := by
    intro x y
    have : ∀ a : F, quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
        quadraticChar F x * quadraticChar F y *
          quadraticChar F ((a + x ^ 2) * ((a + x ^ 2) + (y ^ 2 - x ^ 2))) := by
      intro a
      have e1 : x ^ 3 + a * x = x * (a + x ^ 2) := by ring
      have e2 : y ^ 3 + a * y = y * (a + y ^ 2) := by ring
      have e3 : (a + x ^ 2) + (y ^ 2 - x ^ 2) = a + y ^ 2 := by ring
      rw [e1, e2, e3, map_mul, map_mul, map_mul]; ring
    simp only [this]
    rw [← Finset.mul_sum, sum_chi_shift hF]
    simp only [sub_eq_zero]
    split_ifs <;> simp [hq]
  have hy : ∀ x : F, ∑ y : F, quadraticChar F y * (if y ^ 2 = x ^ 2 then (1 : ℤ) else 0) =
      2 * quadraticChar F x := by
    intro x
    have : ∀ y : F, quadraticChar F y * (if y ^ 2 = x ^ 2 then (1 : ℤ) else 0) =
        (if y = x then quadraticChar F y else 0) + (if y = -x then quadraticChar F y else 0) := by
      intro y
      by_cases hy0 : y = 0
      · simp [hy0]
      by_cases hx0 : x = 0
      · simp [hx0, hy0]
      simp only [sq_eq_sq_iff_eq_or_eq_neg]
      have hxx : x ≠ -x := fun h => hx0 (by
        have : (2 : F) * x = 0 := by linear_combination h
        exact (mul_eq_zero.1 this).resolve_left h2)
      by_cases a1 : y = x
      · have : y ≠ -x := by rw [a1]; exact hxx
        simp [a1, hxx]
      · by_cases a2 : y = -x
        · simp [a2, hxx.symm]
        · simp [a1, a2]
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [show -x = (-1) * x by ring, map_mul, hm1]; ring
  have hsq : ∀ a : F, charSumA a ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) := by
    intro a; rw [sq]; unfold charSumA; rw [Finset.sum_mul_sum]
  simp only [hsq]
  rw [Finset.sum_comm]
  have : ∀ x : F, ∑ a : F, ∑ y : F,
      quadraticChar F (x ^ 3 + a * x) * quadraticChar F (y ^ 3 + a * y) =
      ∑ y : F, quadraticChar F x * quadraticChar F y *
        (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) := by
    intro x; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => key x y
  simp only [this]
  have e : ∀ x : F, ∑ y : F, quadraticChar F x * quadraticChar F y *
      (q * (if y ^ 2 = x ^ 2 then 1 else 0) - 1) =
      2 * q * (quadraticChar F x * quadraticChar F x) - quadraticChar F x * 0 := by
    intro x
    have := hy x
    have h0 := sum_chi_eq_zero' hF (F := F)
    calc _ = ∑ y : F, (q * quadraticChar F x *
          (quadraticChar F y * (if y ^ 2 = x ^ 2 then (1:ℤ) else 0))
          - quadraticChar F x * quadraticChar F y) := by
          refine Finset.sum_congr rfl fun y _ => ?_; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, this, ← Finset.mul_sum, h0]; ring
  simp only [e, sum_chi_sq]
  simp only [mul_zero, sub_zero]
  rw [← Finset.mul_sum, sum_ite_ne_zero]

omit [Fintype F] [DecidableEq F] in
/-- Over a field with `2 ≠ 0`, `y² = x³ + ax + b` is elliptic when `4a³ + 27b² ≠ 0`. -/
lemma isElliptic_shortW_aux (h2 : (2 : F) ≠ 0) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.2 h16) h

/-- In odd characteristic, `traceFrob (shortW a 0) = -S(a)` for `a ≠ 0`. -/
lemma traceFrob_shortW_a_zero_eq (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    traceFrob (shortW a 0) = - charSumA a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have := isElliptic_shortW_aux h2 a 0
    (by simpa using And.intro h4 (pow_ne_zero 3 ha) |> fun h => mul_ne_zero h.1 h.2)
  rw [traceFrob_eq_neg_sum hF (shortW a 0) rfl rfl]
  simp [shortW, charSumA]

/-- In odd characteristic the numbers of nonzero squares and of nonsquares agree. -/
lemma card_chi_pos_eq_neg (hF : ringChar F ≠ 2) :
    (#{a : F | quadraticChar F a = 1} : ℤ) = #{a : F | quadraticChar F a = -1} := by
  have h := sum_chi_eq_zero' hF (F := F)
  have e : ∀ a : F, quadraticChar F a =
      (if quadraticChar F a = 1 then 1 else 0) - (if quadraticChar F a = -1 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_sub_distrib] at h
  simp only [Finset.sum_boole] at h
  linarith

/-- The numbers of nonzero squares and of nonsquares add up to `q - 1`. -/
lemma card_chi_pos_add_neg :
    (#{a : F | quadraticChar F a = 1} : ℤ) + #{a : F | quadraticChar F a = -1} =
      (Fintype.card F : ℤ) - 1 := by
  rw [← sum_ite_ne_zero]
  have e : ∀ a : F, (if a = 0 then (0 : ℤ) else 1) =
      (if quadraticChar F a = 1 then 1 else 0) + (if quadraticChar F a = -1 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [ha, h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_boole]

end RamanujanPetersson
