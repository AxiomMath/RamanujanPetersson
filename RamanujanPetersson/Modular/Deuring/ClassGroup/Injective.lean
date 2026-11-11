module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Invariance

/-!
# Class groups: equivalent ideals give equivalent forms

If the ideals `(a, ω - t)` and `(a₂, ω - t₂)` of two primitive forms `[a, b, c]` and `[a₂, b₂, c₂]`
have the same class in `ClassGroup O`, then `[a₂, b₂, c₂] = [a, b, c] ∘ γ` for some `γ ∈ SL₂(ℤ)`.

## Main results

* `QOrd.comb_eq_zero`: `a` and `ω - t` are linearly independent over `ℤ` (`a > 0`).
* `QOrd.lattice_rel`: the coordinates of a relation `(x) I = (y) I₂` between ideals of forms.
* `QOrd.eq_comp`: primitive forms with the same ideal class are `SL₂(ℤ)`-equivalent.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

omit [IsDomain O] in
/-- `a` and `ω - t` are linearly independent over `ℤ`: for `a > 0`, `K₁ a + K₂ (ω - t) = 0` forces
`K₁ = K₂ = 0`. -/
theorem comb_eq_zero {a t K1 K2 : ℤ} (ha : 0 < a)
    (h : (K1 : O) * a + (K2 : O) * (Q.ω - t) = 0) : K1 = 0 ∧ K2 = 0 := by
  have h1 := Q.lin_indep (a := K1 * a - K2 * t) (b := K2) (by push_cast; linear_combination h)
  refine ⟨?_, h1.2⟩
  have := h1.1
  rw [h1.2] at this
  have : K1 * a = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · omega

omit [IsDomain O] in
/-- Coordinates of a relation between the ideals `I = (a, ω - t)` and `I₂ = (a₂, ω - t₂)` of two
primitive forms (`t = (s - b)/2`, `t₂ = (s - b₂)/2`): if `(x) I = (y) I₂` with `x, y ≠ 0`, then
`y a₂` and `y (ω - t₂)` are `x` times `ℤ`-combinations of `a`, `ω - t`, and `x a` and `x (ω - t)`
are `y` times `ℤ`-combinations of `a₂`, `ω - t₂`. -/
theorem lattice_rel {a b c a2 b2 c2 : ℤ} (h : Q.IsPF a b c) (h2 : Q.IsPF a2 b2 c2) {x y : O}
    (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hI : Ideal.span {x} * Q.Iform a b = Ideal.span {y} * Q.Iform a2 b2) :
    ∃ p q r w p' q' r' w' : ℤ,
      y * a2 = x * (p * a + r * (Q.ω - (Q.tOf b : ℤ))) ∧
      y * (Q.ω - (Q.tOf b2 : ℤ)) = x * (q * a + w * (Q.ω - (Q.tOf b : ℤ))) ∧
      x * a = y * (p' * a2 + r' * (Q.ω - (Q.tOf b2 : ℤ))) ∧
      x * (Q.ω - (Q.tOf b : ℤ)) = y * (q' * a2 + w' * (Q.ω - (Q.tOf b2 : ℤ))) := by
  have hn := h.normEq
  have hn2 := h2.normEq
  have m1 : y * (a2 : O) ∈ Ideal.span {x} * Q.Iform a b := by
    rw [hI]; exact Ideal.mem_span_singleton_mul.2 ⟨a2, Ideal.subset_span (by simp), rfl⟩
  have m2 : y * (Q.ω - (Q.tOf b2 : ℤ)) ∈ Ideal.span {x} * Q.Iform a b := by
    rw [hI]; exact Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.subset_span (by simp), rfl⟩
  have m3 : x * (a : O) ∈ Ideal.span {y} * Q.Iform a2 b2 := by
    rw [← hI]; exact Ideal.mem_span_singleton_mul.2 ⟨a, Ideal.subset_span (by simp), rfl⟩
  have m4 : x * (Q.ω - (Q.tOf b : ℤ)) ∈ Ideal.span {y} * Q.Iform a2 b2 := by
    rw [← hI]; exact Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.subset_span (by simp), rfl⟩
  obtain ⟨z1, hz1, e1⟩ := Ideal.mem_span_singleton_mul.1 m1
  obtain ⟨z2, hz2, e2⟩ := Ideal.mem_span_singleton_mul.1 m2
  obtain ⟨z3, hz3, e3⟩ := Ideal.mem_span_singleton_mul.1 m3
  obtain ⟨z4, hz4, e4⟩ := Ideal.mem_span_singleton_mul.1 m4
  rw [Iform, Q.mem_Iq_iff hn] at hz1 hz2
  rw [Iform, Q.mem_Iq_iff hn2] at hz3 hz4
  obtain ⟨p, r, rfl⟩ := hz1
  obtain ⟨q, w, rfl⟩ := hz2
  obtain ⟨p', r', rfl⟩ := hz3
  obtain ⟨q', w', rfl⟩ := hz4
  exact ⟨p, q, r, w, p', q', r', w', e1.symm, e2.symm, e3.symm, e4.symm⟩

/-- Primitive forms `[a, b, c]`, `[a₂, b₂, c₂]` whose ideals have the same class are properly
equivalent: there are `p, q, r, w ∈ ℤ` with `pw - qr = 1`, `a₂ = ap² + bpr + cr²`,
`b₂ = 2apq + b(pw + qr) + 2crw` and `c₂ = aq² + bqw + cw²`. -/
theorem eq_comp {a b c a2 b2 c2 : ℤ} (h : Q.IsPF a b c) (h2 : Q.IsPF a2 b2 c2)
    (heq : h.invt.cls = h2.invt.cls) :
    ∃ p q r w : ℤ, p * w - q * r = 1 ∧ a2 = a * p ^ 2 + b * p * r + c * r ^ 2 ∧
      b2 = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w ∧
      c2 = a * q ^ 2 + b * q * w + c * w ^ 2 := by
  obtain ⟨x, y, hx, hy, hI⟩ := (Invt.cls_eq_iff _ _).1 heq
  obtain ⟨p, q, r, w, p', q', r', w', e1, e2, e3, e4⟩ := lattice_rel h h2 hx hy hI
  have hn := h.normEq
  have hn2 := h2.normEq
  have ht := h.two_t
  have ht2 := h2.two_t
  set t := Q.tOf b with htdef
  set t2 := Q.tOf b2 with htdef2
  have hsq := Q.u_sq ht hn
  have k1 :
      ((p * p' + r * q' - 1 : ℤ) : O) * a2 + ((p * r' + r * w' : ℤ) : O) * (Q.ω - t2) = 0 := by
    apply mul_left_cancel₀ hy
    push_cast
    linear_combination -e1 - (p : O) * e3 - (r : O) * e4
  have k2 :
      ((q * p' + w * q' : ℤ) : O) * a2 + ((q * r' + w * w' - 1 : ℤ) : O) * (Q.ω - t2) = 0 := by
    apply mul_left_cancel₀ hy
    push_cast
    linear_combination -e2 - (q : O) * e3 - (w : O) * e4
  obtain ⟨k11, k12⟩ := comb_eq_zero h2.pos k1
  obtain ⟨k21, k22⟩ := comb_eq_zero h2.pos k2
  have hdd : (p * w - r * q) * (p' * w' - r' * q') = 1 := by
    have : (p * w - r * q) * (p' * w' - r' * q') =
        (p * p' + r * q') * (q * r' + w * w') - (p * r' + r * w') * (q * p' + w * q') := by ring
    rw [this]
    have a1 : p * p' + r * q' = 1 := by omega
    have a2' : q * r' + w * w' = 1 := by omega
    rw [a1, a2', k12, k21]; ring
  have hε : p * w - q * r = 1 ∨ p * w - q * r = -1 := by
    have : (p * w - q * r) * (p' * w' - r' * q') = 1 := by linarith [hdd]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1
    · left; exact h1
    · right; exact h1
  have E : x * ((a2 : O) * ((q : O) * a + (w : O) * (Q.ω - t))) =
      x * (((p : O) * a + (r : O) * (Q.ω - t)) * (Q.ω - t2)) := by
    linear_combination (-(a2 : O)) * e2 + (Q.ω - t2) * e1
  have E' := mul_left_cancel₀ hx E
  have k3 : ((a2 * q - p * (t - t2) + r * c : ℤ) : O) * a +
      ((a2 * w - p * a - r * b - r * (t - t2) : ℤ) : O) * (Q.ω - t) = 0 := by
    push_cast
    linear_combination E' + (r : O) * hsq
  obtain ⟨R1, R2⟩ := comb_eq_zero h.pos k3
  have hF : a2 * (p * w - q * r) = a * p ^ 2 + b * p * r + c * r ^ 2 := by
    linear_combination (p : ℤ) * R2 - (r : ℤ) * R1
  have hδ : (t - t2) * (p * w - q * r) = a * p * q + b * q * r + c * r * w := by
    linear_combination (-(w : ℤ)) * R1 + (q : ℤ) * R2
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  have hFpos : 0 < a * p ^ 2 + b * p * r + c * r ^ 2 := by
    have hd := h.disc
    by_contra hneg
    push Not at hneg
    have h4 : 4 * a * (a * p ^ 2 + b * p * r + c * r ^ 2) =
        (2 * a * p + b * r) ^ 2 + (4 * a * c - b ^ 2) * r ^ 2 := by ring
    have hr : r = 0 := by
      by_contra hr0
      have : 0 < r ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * p + b * r), h.pos]
    subst hr
    have hp : p = 0 := by
      by_contra hp0
      have : 0 < p ^ 2 := by positivity
      nlinarith [h.pos]
    subst hp
    rcases hε with h1 | h1 <;> simp at h1
  have hε1 : p * w - q * r = 1 := by
    rcases hε with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hF
      nlinarith [h2.pos]
  have ha2 : a2 = a * p ^ 2 + b * p * r + c * r ^ 2 := by rw [hε1] at hF; linarith
  have hb2f : b2 = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w := by
    have := h2.two_t
    have hb2 : b2 = b + 2 * (t - t2) := by omega
    rw [hε1] at hδ
    have hδ' : t - t2 = a * p * q + b * q * r + c * r * w := by linarith
    rw [hb2, hδ']
    linear_combination (-b) * hε1
  refine ⟨p, q, r, w, hε1, ha2, hb2f, ?_⟩
  have key : 4 * a2 * (a * q ^ 2 + b * q * w + c * w ^ 2) = b2 ^ 2 + (4 * a * c - b ^ 2) := by
    rw [ha2, hb2f]
    linear_combination (4 * a * c - b ^ 2) * (p * w - q * r + 1) * hε1
  have key2 : 4 * a2 * c2 = b2 ^ 2 + (4 * a * c - b ^ 2) := by
    have := h2.disc; have := h.disc; linarith
  have : (4 * a2) * c2 = (4 * a2) * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
    rw [key2, ← key]
  exact mul_left_cancel₀ (by have := h2.pos; omega) this

end QOrd

end RamanujanPetersson
