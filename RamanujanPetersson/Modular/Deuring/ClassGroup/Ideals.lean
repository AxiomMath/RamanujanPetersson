module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Setup

/-!
# Class groups of imaginary quadratic orders: the ideals `I(a, t) = (a, ω - t)`

When `a c = t² - st + m`, so that `a` divides the norm of `ω - t`, the ideal `(a, ω - t)` of
`O = ℤ[ω]` is the `ℤ`-module `ℤa + ℤ(ω - t)`.

## Main definitions

* `QOrd.Iq`: the ideal `(a, ω - t)`.
* `QOrd.NormEq`: `a c = t² - st + m`.

## Main results

* `QOrd.mem_Iq_iff`: if `a c = t² - st + m`, then `(a, ω - t) = ℤa + ℤ(ω - t)`.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] (Q : QOrd O)

/-- The ideal `(a, ω - t)`. -/
noncomputable def Iq (a t : ℤ) : Ideal O := Ideal.span {(a : O), Q.ω - (t : O)}

variable {Q}

/-- `a c = t² - s t + m`: `a` divides the norm of `ω - t`, with cofactor `c`. -/
def NormEq (Q : QOrd O) (a t c : ℤ) : Prop := a * c = t ^ 2 - Q.s * t + Q.m

/-- `a c = t² - st + m` holds in `O`. -/
theorem NormEq.cast {a t c : ℤ} (h : Q.NormEq a t c) :
    (a : O) * c = (t : O) ^ 2 - Q.s * t + Q.m := by
  have h0 : a * c = t ^ 2 - Q.s * t + Q.m := h
  have := congrArg (Int.cast : ℤ → O) h0
  push_cast at this
  exact this

/-- `ω a = t a + a (ω - t)`. -/
theorem omega_mul_a (a t : ℤ) :
    Q.ω * (a : O) = (t : O) * a + (a : O) * (Q.ω - t) := by ring

/-- If `a c = t² - st + m`, then `ω (ω - t) = -c a + (s - t)(ω - t)`. -/
theorem omega_mul_u {a t c : ℤ} (h : Q.NormEq a t c) :
    Q.ω * (Q.ω - (t : O)) = -(c : O) * a + ((Q.s - t : ℤ) : O) * (Q.ω - t) := by
  have h' := h.cast
  push_cast
  linear_combination Q.rel + h'

/-- If `a c = t² - st + m`, then `z ∈ (a, ω - t)` iff `z = p a + q (ω - t)` for some `p, q ∈ ℤ`. -/
theorem mem_Iq_iff {a t c : ℤ} (h : Q.NormEq a t c) {z : O} :
    z ∈ Q.Iq a t ↔ ∃ p q : ℤ, z = (p : O) * a + (q : O) * (Q.ω - t) := by
  constructor
  · intro hz
    rw [Iq, Ideal.mem_span_pair] at hz
    obtain ⟨r1, r2, rfl⟩ := hz
    rw [Q.eq_xy r1, Q.eq_xy r2]
    refine ⟨Q.x r1 + Q.y r1 * t - Q.y r2 * c, Q.y r1 * a + Q.x r2 + Q.y r2 * (Q.s - t), ?_⟩
    have h1 := Q.omega_mul_u h
    have h' := h.cast
    push_cast at h1 ⊢
    linear_combination (Q.y r2 : O) * h1
  · rintro ⟨p, q, rfl⟩
    rw [Iq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end QOrd

end RamanujanPetersson
