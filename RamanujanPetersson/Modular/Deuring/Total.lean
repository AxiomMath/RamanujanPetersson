module

public import RamanujanPetersson.Modular.TraceCount

/-!
# The total number of nonsingular short Weierstrass curves

`4a³ + 27b² = 0` has exactly `q` solutions `(a, b) = (-3s², 2s³)` in characteristic `≠ 2, 3`, so
there are `q² - q` nonsingular pairs; every one has `|a_W| ≤ q ≤ 2q`.

## Main results

* `card_singular_short`: exactly `q` pairs `(a, b)` satisfy `4a³ + 27b² = 0`.
* `sum_traceCount`: `∑_{|t| ≤ 2q} traceCount F t = q² - q`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- In characteristic other than `2` and `3`, exactly `#F` pairs `(a, b) ∈ F²` satisfy
`4a³ + 27b² = 0`, namely the `(-3s², 2s³)` for `s ∈ F`. -/
theorem card_singular_short {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    #{x : F × F | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0} = Fintype.card F := by
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  let f : F → F × F := fun s => (-3 * s ^ 2, 2 * s ^ 3)
  have hinj : Function.Injective f := by
    intro s s' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have e1' : s ^ 2 = s' ^ 2 := by
      have : (-3 : F) ≠ 0 := neg_ne_zero.mpr h3
      exact mul_left_cancel₀ this e1
    have e2' : s ^ 3 = s' ^ 3 := mul_left_cancel₀ h2 e2
    by_cases hs : s = 0
    · subst hs
      have : s' ^ 2 = 0 := by simpa using e1'.symm
      exact (pow_eq_zero_iff (by norm_num)).mp this |>.symm
    · have hs' : s' ≠ 0 := by
        rintro rfl
        exact hs (by simpa using e1')
      have : s ^ 2 * s = s ^ 2 * s' := by
        calc s ^ 2 * s = s ^ 3 := by ring
          _ = s' ^ 3 := e2'
          _ = s' ^ 2 * s' := by ring
          _ = s ^ 2 * s' := by rw [e1']
      exact mul_left_cancel₀ (pow_ne_zero 2 hs) this
  have hset : (Finset.univ.filter fun x : F × F => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0) =
      Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_cases ha : a = 0
      · subst ha
        have : b ^ 2 = 0 := by
          have : 27 * b ^ 2 = 0 := by simpa using h
          exact (mul_eq_zero.mp this).resolve_left h27
        have hb : b = 0 := (pow_eq_zero_iff (by norm_num)).mp this
        exact ⟨0, by simp [f, hb]⟩
      · refine ⟨-3 * b / (2 * a), ?_⟩
        have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
        simp only [f, Prod.mk.injEq]
        constructor
        · field_simp
          linear_combination (-1 : F) * h
        · field_simp
          linear_combination (-b) * h
    · rintro ⟨s, hs⟩
      simp only [f, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      ring
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- In characteristic other than `2` and `3`, `∑_{|t| ≤ 2q} traceCount F t = q² - q`, where
`q = #F`: every one of the `q² - q` nonsingular pairs `(a, b)` has its trace of Frobenius in
`[-2q, 2q]`. -/
theorem sum_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ t ∈ Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F), (traceCount F t : ℤ) =
      (Fintype.card F : ℤ) ^ 2 - Fintype.card F := by
  have h := shortSum_eq_sum_traceCount (F := F) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [← h]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
    (fun x : F × F => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0)
  have hs := card_singular_short h2 h3
  rw [Finset.card_univ, Fintype.card_prod] at hc
  have : #{x : F × F | ¬ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0} =
      Fintype.card F * Fintype.card F - Fintype.card F := by omega
  simp only [ne_eq, this]
  have hle : Fintype.card F ≤ Fintype.card F * Fintype.card F :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  push_cast [hle]
  ring

end RamanujanPetersson
