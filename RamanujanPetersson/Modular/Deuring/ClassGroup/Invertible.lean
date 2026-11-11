module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Ideals

/-!
# Class groups of imaginary quadratic orders: primitive ideals are invertible

If `a c = t² - st + m` and `gcd(a, s - 2t, c) = 1`, then `(a, ω - t) (a, ω - (s - t)) = (a)`.

## Main results

* `QOrd.u_mul_conj`: `(ω - t)(ω - (s - t)) = -a c`.
* `QOrd.Iq_mul_conj`: `(a, ω - t) (a, ω - (s - t)) = (a)` for a primitive triple `a, s - 2t, c`.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] {Q : QOrd O}

/-- If `a c = t² - st + m`, then also `a c = (s - t)² - s(s - t) + m`. -/
theorem NormEq.conj {a t c : ℤ} (h : Q.NormEq a t c) : Q.NormEq a (Q.s - t) c := by
  unfold NormEq at h ⊢
  rw [h]; ring

/-- If `gcd(a, b, c) = 1`, then `l a + n b + k c = 1` for some `l, n, k ∈ ℤ`. -/
theorem gcd_comb {a b c : ℤ} (h : Int.gcd (Int.gcd a b) c = 1) :
    ∃ l n k : ℤ, l * a + n * b + k * c = 1 := by
  have h1 := Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c
  have h2 := Int.gcd_eq_gcd_ab a b
  rw [h] at h1
  refine ⟨a.gcdA b * (((a.gcd b : ℕ) : ℤ)).gcdA c, a.gcdB b * (((a.gcd b : ℕ) : ℤ)).gcdA c,
    (((a.gcd b : ℕ) : ℤ)).gcdB c, ?_⟩
  push_cast at h1
  linear_combination (-(((a.gcd b : ℕ) : ℤ)).gcdA c) * h2 - h1

/-- If `a c = t² - st + m`, then `(ω - t)(ω - (s - t)) = -a c`. -/
theorem u_mul_conj {a t c : ℤ} (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) * (Q.ω - ((Q.s - t : ℤ) : O)) = -((a : O) * c) := by
  have h' := h.cast
  push_cast
  linear_combination Q.rel + h'

/-- If `a c = t² - st + m` and `gcd(a, s - 2t, c) = 1`, then `(a, ω - t) (a, ω - (s - t)) = (a)`.
-/
theorem Iq_mul_conj {a t c : ℤ} (h : Q.NormEq a t c)
    (hp : Int.gcd (Int.gcd a (Q.s - 2 * t)) c = 1) :
    Q.Iq a t * Q.Iq a (Q.s - t) = Ideal.span {(a : O)} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Q.mem_Iq_iff h] at hx
    rw [Q.mem_Iq_iff h.conj] at hy
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    rw [Ideal.mem_span_singleton']
    refine ⟨p * p' * a + p * q' * (Q.ω - ((Q.s - t : ℤ) : O)) + q * p' * (Q.ω - t) - q * q' * c, ?_⟩
    have := Q.u_mul_conj h
    linear_combination (-(q * q' : O)) * this
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨l, n, k, hl⟩ := gcd_comb hp
    have ha1 : (a : O) ∈ Q.Iq a t := Ideal.subset_span (by simp)
    have ha2 : (a : O) ∈ Q.Iq a (Q.s - t) := Ideal.subset_span (by simp)
    have hu1 : Q.ω - (t : O) ∈ Q.Iq a t := Ideal.subset_span (by simp)
    have hu2 : Q.ω - ((Q.s - t : ℤ) : O) ∈ Q.Iq a (Q.s - t) := Ideal.subset_span (by simp)
    have e1 := Ideal.mul_mem_mul ha1 ha2
    have e2 := Ideal.mul_mem_mul ha1 hu2
    have e3 := Ideal.mul_mem_mul hu1 ha2
    have e4 := Ideal.mul_mem_mul hu1 hu2
    have hl' : (l : O) * a + n * ((Q.s - 2 * t : ℤ) : O) + k * c = 1 := by
      have := congrArg (Int.cast : ℤ → O) hl
      push_cast at this ⊢
      exact this
    have h4 := Q.u_mul_conj h
    have : (a : O) = (l : O) * (a * a) + (-(n : O)) * (a * (Q.ω - ((Q.s - t : ℤ) : O))) +
        (n : O) * ((Q.ω - t) * a) + (-(k : O)) * ((Q.ω - t) * (Q.ω - ((Q.s - t : ℤ) : O))) := by
      push_cast at hl' h4 ⊢
      linear_combination (-(a : O)) * hl' + (k : O) * h4
    rw [this]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (by assumption)

end QOrd

end RamanujanPetersson
