module

public import RamanujanPetersson.Modular.Deuring.IsoClass
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Bounds for `#Aut_F(E_{a,b})`

For a finite field `F`, `autCard (a, b)` counts the `u ∈ Fˣ` with `(u⁴ a, u⁶ b) = (a, b)`; in
characteristic other than `2` and `3` these `u` are the automorphisms `(x, y) ↦ (u² x, u³ y)` of
`E_{a,b} : y² = x³ + a x + b`. If `F` contains a primitive 12th root of unity (equivalently
`#F ≡ 1 mod 12`), then `autCard (a, b)` is at least `6` for `a = 0`, at least `4` for `b = 0` and
at least `2` otherwise; for `(a, b) ≠ (0, 0)` the reverse inequalities hold over every finite
field.

## Main results

* `exists_primitiveRoot_twelve`: a finite field with `12 ∣ #F - 1` contains a primitive 12th root
  of unity.
* `autCard_ge`: the lower bounds on `autCard (a, b)` when `12 ∣ #F - 1`.
* `autCard_le`: the upper bounds on `autCard (a, b)` for `(a, b) ≠ (0, 0)`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- A field with `12 ∣ #F - 1` has a primitive 12th root of unity. -/
lemma exists_primitiveRoot_twelve (h : 12 ∣ Fintype.card F - 1) :
    ∃ ω : F, IsPrimitiveRoot ω 12 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hg
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have h0 : IsPrimitiveRoot g (Fintype.card F - 1) := hg ▸ IsPrimitiveRoot.orderOf g
  have h1 := h0.pow_of_dvd (p := m) hm0.ne' ⟨12, by omega⟩
  have e : (Fintype.card F - 1) / m = 12 := by rw [hm]; exact Nat.mul_div_cancel 12 hm0
  rw [e] at h1
  exact h1.map_of_injective (f := Units.coeHom F) Units.val_injective

/-- If `F` contains a primitive `k`-th root of unity and every `u ∈ Fˣ` with `u ^ k = 1` fixes `x`
under `scaleAB`, then `k ≤ autCard x`. -/
lemma card_le_autCard_of_pow_eq_one (x : F × F) (k : ℕ) (hk : 0 < k)
    (hex : ∃ ζ : F, IsPrimitiveRoot ζ k)
    (hst : ∀ u : Fˣ, (u : F) ^ k = 1 → scaleAB u x = x) : k ≤ autCard x := by
  obtain ⟨ζ, hζ⟩ := hex
  have hζu : IsUnit ζ := hζ.isUnit hk.ne'
  let z : Fˣ := hζu.unit
  have hz : IsPrimitiveRoot z k :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom F) (by simpa [z] using hζ)
      Units.val_injective
  have hinj : Function.Injective (fun i : Fin k => z ^ (i : ℕ)) := by
    intro i j hij
    exact Fin.ext (hz.pow_inj i.2 j.2 hij)
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image (fun i : Fin k => z ^ (i : ℕ))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ autCard x := by
        apply Finset.card_le_card
        intro u hu
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply hst
        have := hz.pow_eq_one
        have h3 : (z : F) ^ k = 1 := by simpa using congrArg Units.val this
        push_cast
        rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]

/-- If `12 ∣ #F - 1`, then `autCard x` is at least `6` when `x.1 = 0`, at least `4` when `x.1 ≠ 0`
and `x.2 = 0`, and at least `2` otherwise. -/
lemma autCard_ge (h12 : 12 ∣ Fintype.card F - 1) (x : F × F) :
    (if x.1 = 0 then 6 else if x.2 = 0 then 4 else 2) ≤ autCard x := by
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_twelve (F := F) h12
  obtain ⟨a, b⟩ := x
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    refine card_le_autCard_of_pow_eq_one (0, b) 6 (by norm_num)
      ⟨ω ^ 2, by simpa using hω.pow_of_dvd (p := 2) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨by simp [], ?_⟩
    rw [hu, one_mul]
  by_cases hb : b = 0
  · simp only [ha, hb, ite_false, ite_true]
    refine card_le_autCard_of_pow_eq_one (a, 0) 4 (by norm_num)
      ⟨ω ^ 3, by simpa using hω.pow_of_dvd (p := 3) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    refine ⟨by rw [hu, one_mul], by simp []⟩
  · simp only [ha, hb, ite_false]
    refine card_le_autCard_of_pow_eq_one (a, b) 2 (by norm_num)
      ⟨ω ^ 6, by simpa using hω.pow_of_dvd (p := 6) (by norm_num) (by norm_num)⟩ ?_
    intro u hu
    simp only [scaleAB, Prod.mk.injEq]
    have h4 : (u : F) ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hu, one_pow]
    have h6 : (u : F) ^ 6 = 1 := by rw [show 6 = 2 * 3 by rfl, pow_mul, hu, one_pow]
    rw [h4, h6, one_mul, one_mul]
    exact ⟨rfl, rfl⟩

/-- For `0 < k`, at most `k` units `u` of `F` satisfy `u ^ k = 1`. -/
lemma card_pow_eq_one_le (k : ℕ) (hk : 0 < k) :
    #{u : Fˣ | (u : F) ^ k = 1} ≤ k := by
  calc #{u : Fˣ | (u : F) ^ k = 1}
      ≤ #(Polynomial.nthRootsFinset k (1 : F)) := by
        refine Finset.card_le_card_of_injOn (fun u => (u : F)) ?_ (Units.val_injective.injOn)
        intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
        simp [Polynomial.mem_nthRootsFinset hk, hu]
    _ ≤ k := by
        rw [Polynomial.nthRootsFinset]
        refine le_trans (le_of_eq ?_)
          ((Multiset.toFinset_card_le (Polynomial.nthRoots k (1 : F))).trans
            (Polynomial.card_nthRoots k 1))
        congr
        exact Subsingleton.elim _ _

/-- If `x ≠ (0, 0)`, then `autCard x` is at most `6` when `x.1 = 0`, at most `4` when `x.1 ≠ 0` and
`x.2 = 0`, and at most `2` otherwise. -/
lemma autCard_le (x : F × F) (hx : x.1 ≠ 0 ∨ x.2 ≠ 0) :
    autCard x ≤ (if x.1 = 0 then 6 else if x.2 = 0 then 4 else 2) := by
  obtain ⟨a, b⟩ := x
  simp only at hx ⊢
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hx.resolve_left (by simpa using not_not.2 ha)
    simp only [ha, ite_true]
    refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 6 (by norm_num))
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hu.2
    have h6 : (u : F) ^ 6 * b = 1 * b := by rw [this, one_mul]
    exact mul_right_cancel₀ hb h6
  · by_cases hb : b = 0
    · simp only [ha, hb, ite_false, ite_true]
      refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 4 (by norm_num))
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h4 : (u : F) ^ 4 * a = 1 * a := by rw [hu.1, one_mul]
      exact mul_right_cancel₀ ha h4
    · simp only [ha, hb, ite_false]
      refine le_trans (Finset.card_le_card ?_) (card_pow_eq_one_le 2 (by norm_num))
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scaleAB, Prod.mk.injEq] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h4 : (u : F) ^ 4 * a = 1 * a := by rw [hu.1, one_mul]
      have h6 : (u : F) ^ 6 * b = 1 * b := by rw [hu.2, one_mul]
      have h4' := mul_right_cancel₀ ha h4
      have h6' := mul_right_cancel₀ hb h6
      have hu0 : (u : F) ≠ 0 := u.ne_zero
      apply mul_right_cancel₀ (pow_ne_zero 4 hu0)
      calc (u : F) ^ 2 * (u : F) ^ 4 = (u : F) ^ 6 := by ring
        _ = 1 * (u : F) ^ 4 := by rw [h6', h4', one_mul]

end RamanujanPetersson.SS3
