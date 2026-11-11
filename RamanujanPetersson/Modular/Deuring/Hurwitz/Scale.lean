module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.HeckeAux

/-!
# Scaling reduced forms: `Q ↦ m • Q` maps `R_D` onto the `m`-divisible part of `R_{m² D}`

Here `R_D` is the set of reduced forms of discriminant `D`; scaling by `m > 0` preserves
reducedness and the weight.

## Main results

* `isReduced_smul`: `m • Q` is reduced iff `Q` is.
* `wt_smul`: `w(m • Q) = w(Q)`.
* `sum_dvd_smul`: `∑_{Q ∈ R_{m²D}, m ∣ Q} f(Q) = ∑_{Q' ∈ R_D} f(m • Q')`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- For `m > 0`, `m • Q` is reduced iff `Q` is reduced. -/
theorem isReduced_smul {m : ℤ} (hm : 0 < m) (Q : QForm) :
    IsReducedForm (Q.smul m).1 (Q.smul m).2.1 (Q.smul m).2.2 ↔ IsReducedForm Q.1 Q.2.1 Q.2.2 := by
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.smul, IsReducedForm]
  rw [abs_mul, abs_of_pos hm]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨pos_of_mul_pos_right h1 hm.le, le_of_mul_le_mul_left h2 hm,
      le_of_mul_le_mul_left h3 hm, fun h => ?_⟩
    have := h4 (by rcases h with h | h
                   · left; rw [h]
                   · right; rw [h])
    exact nonneg_of_mul_nonneg_right this hm
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨mul_pos hm h1, by nlinarith, by nlinarith, fun h => ?_⟩
    have : |b| = a ∨ a = c := by
      rcases h with h | h
      · left; exact mul_left_cancel₀ hm.ne' h
      · right; exact mul_left_cancel₀ hm.ne' h
    exact mul_nonneg hm.le (h4 this)

/-- For `m > 0`, `w(m • Q) = w(Q)`. -/
theorem wt_smul {m : ℤ} (hm : 0 < m) (Q : QForm) : wt (Q.smul m) = wt Q := by
  obtain ⟨a, b, c⟩ := Q
  simp only [wt, QForm.smul, hurwitzWeight]
  have e1 : m * a = m * b ↔ a = b := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  have e2 : m * b = m * c ↔ b = c := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  have e3 : m * b = 0 ↔ b = 0 :=
    ⟨fun h => (mul_eq_zero.1 h).resolve_left hm.ne', fun h => by rw [h]; ring⟩
  have e4 : m * a = m * c ↔ a = c := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  simp only [e1, e2, e3, e4]

/-- For `m > 0` and `D > 0`, the sum of `f` over the reduced forms of discriminant `m²D` whose
coefficients are all divisible by `m` is `∑_{Q' ∈ R_D} f(m • Q')`. -/
theorem sum_dvd_smul {m : ℤ} (hm : 0 < m) {D : ℤ} (hD : 0 < D) (f : QForm → ℚ) :
    ∑ Q ∈ (redForms_hz (m ^ 2 * D)).filter (QForm.Dvd m), f Q =
      ∑ Q' ∈ redForms_hz D, f (Q'.smul m) := by
  have hmD : 0 < m ^ 2 * D := by positivity
  symm
  refine Finset.sum_nbij' (fun Q' => Q'.smul m) (fun Q => Q.div m) ?_ ?_ ?_ ?_ ?_
  · intro Q' hQ'
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hD).1 hQ'
    simp only [Finset.mem_filter]
    refine ⟨(mem_redForms_hz hmD).2 ⟨(isReduced_smul hm Q').2 hr, ?_⟩, QForm.dvd_iff.2 ⟨Q', rfl⟩⟩
    rw [QForm.smul_disc, hd]
  · intro Q hQ
    simp only [Finset.mem_filter] at hQ
    obtain ⟨hQ, hdv⟩ := hQ
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hmD).1 hQ
    have hs := QForm.smul_div hdv
    refine (mem_redForms_hz hD).2 ⟨?_, ?_⟩
    · rw [← isReduced_smul hm, hs]; exact hr
    · have := QForm.smul_disc m (Q.div m)
      rw [hs, hd] at this
      exact (mul_left_cancel₀ (pow_pos hm 2).ne' this).symm
  · intro Q' _; exact QForm.div_smul hm.ne' Q'
  · intro Q hQ
    simp only [Finset.mem_filter] at hQ
    exact QForm.smul_div hQ.2
  · intro Q' _
    rfl

end RamanujanPetersson
