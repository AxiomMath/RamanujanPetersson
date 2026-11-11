module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.FormIdeal

/-!
# Class groups: equivalent forms give equivalent ideals

If `[a', b', c'] = [a, b, c] ∘ γ` for `γ = (p q; r w) ∈ SL₂(ℤ)`, the ideals of the primitive forms
`[a, b, c]` and `[a', b', c']` have the same class in `ClassGroup O`.

## Main definitions

* `QOrd.ubar`: the conjugate `(s - t) - ω` of `ω - t`.

## Main results

* `QOrd.u_sq`: `u = ω - t` satisfies `u² = bu - ac`.
* `QOrd.key_I2`: `a' (qa + wu) = (pa + ru)(ω - t')`.
* `QOrd.cls_comp`: `SL₂(ℤ)`-equivalent primitive forms have the same ideal class.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

omit [IsDomain O] in
/-- If `2t = s - b` and `a c = t² - st + m`, then `u = ω - t` satisfies `u² = b u - a c`. -/
theorem u_sq {a b c t : ℤ} (hb : 2 * t = Q.s - b) (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) ^ 2 = (b : O) * (Q.ω - t) - (a : O) * c := by
  have h' := h.cast
  have hb' : (2 : O) * t = Q.s - b := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this; exact this
  have hb'' : (b : O) = Q.s - 2 * t := by linear_combination hb'
  rw [hb'']
  linear_combination Q.rel + h'

/-- The conjugate `ū = (s - t) - ω` of `u = ω - t`. -/
def ubar (Q : QOrd O) (t : ℤ) : O := ((Q.s - t : ℤ) : O) - Q.ω

omit [IsDomain O] in
/-- If `2t = s - b` and `a c = t² - st + m`, then `u = ω - t` and its conjugate `ū` satisfy
`u + ū = b` and `u ū = a c`. -/
theorem u_ubar {a b c t : ℤ} (hb : 2 * t = Q.s - b) (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) + Q.ubar t = (b : O) ∧ (Q.ω - (t : O)) * Q.ubar t = (a : O) * c := by
  have hb' : (2 : O) * t = Q.s - b := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this; exact this
  have hb'' : (b : O) = Q.s - 2 * t := by linear_combination hb'
  refine ⟨?_, ?_⟩
  · rw [ubar, hb'']; push_cast; ring
  · have := Q.u_mul_conj h
    rw [ubar]
    linear_combination -this

omit [IsDomain O] in
/-- The basis change `(a, u) ↦ (p a + r u, q a + w u)`, `u = ω - t`, `pw - qr = 1`: if
`2t = s - b`, `2t' = s - b'`, `a c = t² - st + m`, `a' = ap² + bpr + cr²` and
`b' = 2apq + b(pw + qr) + 2crw`, then `a' (q a + w u) = (p a + r u)(ω - t')`. -/
theorem key_I2 {a b c a' b' t t' p q r w : ℤ} (hb : 2 * t = Q.s - b) (hb2 : 2 * t' = Q.s - b')
    (h : Q.NormEq a t c) (hdet : p * w - q * r = 1)
    (ha' : a' = a * p ^ 2 + b * p * r + c * r ^ 2)
    (hb' : b' = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) :
    (a' : O) * ((q : O) * a + (w : O) * (Q.ω - t)) =
      ((p : O) * a + (r : O) * (Q.ω - t)) * (Q.ω - t') := by
  have hsq := Q.u_sq hb h
  have hδ : t - t' = a * p * q + b * q * r + c * r * w := by
    have : 2 * (t - t') = 2 * (a * p * q + b * q * r + c * r * w) := by
      have e : (b' - b) = 2 * (a * p * q + b * q * r + c * r * w) := by
        rw [hb']; linear_combination b * hdet
      omega
    omega
  have hδ' : (t' : O) = t - (a * p * q + b * q * r + c * r * w : ℤ) := by
    have := congrArg (Int.cast : ℤ → O) hδ
    push_cast at this ⊢
    linear_combination -this
  have hdetO : (p : O) * w - q * r = 1 := by
    have := congrArg (Int.cast : ℤ → O) hdet
    push_cast at this; exact this
  rw [hδ']
  rw [ha']
  push_cast
  linear_combination (-(r : O)) * hsq + (-(a : O) * c * r + (Q.ω - t) * (a * p + b * r)) * (hdetO)

/-- If `pw - qr = 1`, `a' = ap² + bpr + cr²` and `b' = 2apq + b(pw + qr) + 2crw`, the ideals of the
primitive forms `[a, b, c]` and `[a', b', c']` have the same class in `ClassGroup O`. -/
theorem cls_comp {a b c a' b' c' p q r w : ℤ} (h : Q.IsPF a b c) (h' : Q.IsPF a' b' c')
    (hdet : p * w - q * r = 1)
    (ha' : a' = a * p ^ 2 + b * p * r + c * r ^ 2)
    (hb' : b' = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) :
    h'.invt.cls = h.invt.cls := by
  rw [Invt.cls_eq_iff]
  have hn := h.normEq
  have hn' := h'.normEq
  have ht := h.two_t
  have ht' := h'.two_t
  set t := Q.tOf b with htdef
  set t' := Q.tOf b' with htdef'
  obtain ⟨e1, e2⟩ := Q.u_ubar ht hn
  have ha'O : (a' : O) = a * p ^ 2 + b * p * r + c * r ^ 2 := by
    have := congrArg (Int.cast : ℤ → O) ha'
    push_cast at this; exact this
  have hI2 := Q.key_I2 ht ht' hn hdet ha' hb'
  set u : O := Q.ω - t with hu
  set u' : O := Q.ω - t' with hu'
  set ub : O := Q.ubar t with hub
  set α : O := p * a + r * u with hα
  set β : O := q * a + w * u with hβ
  set αb : O := p * a + r * ub with hαb
  have I1 : αb * α = ((a * a' : ℤ) : O) := by
    push_cast
    rw [hα, hαb, ha'O]
    linear_combination (p * r * a : O) * e1 + (r ^ 2 : O) * e2
  have hxne : ((a * a' : ℤ) : O) ≠ 0 := QOrd.cast_ne Q (mul_ne_zero h.pos.ne' h'.pos.ne')
  have hyne : (a' : O) * αb ≠ 0 := by
    intro h0
    have h1 : ((a * a' * a' : ℤ) : O) = 0 := by
      have : (a' : O) * αb * α = 0 := by rw [h0]; ring
      push_cast at I1 ⊢
      linear_combination this + (a' : O) * (-I1)
    exact QOrd.cast_ne Q (mul_ne_zero (mul_ne_zero h.pos.ne' h'.pos.ne') h'.pos.ne') h1
  have I3 : ((a' : O) * αb) * α = ((a * a' : ℤ) : O) * a' := by
    push_cast at I1 ⊢
    linear_combination (a' : O) * I1
  have I4 : ((a' : O) * αb) * β = ((a * a' : ℤ) : O) * u' := by
    push_cast at I1 ⊢
    have hI2' : (a' : O) * β = α * u' := hI2
    linear_combination αb * hI2' + u' * I1
  refine ⟨((a * a' : ℤ) : O), (a' : O) * αb, hxne, hyne, ?_⟩
  have memα : ∀ P Q' : ℤ, (P : O) * α + (Q' : O) * β ∈ Q.Iq a t := fun P Q' =>
    (Q.mem_Iq_iff hn).2 ⟨P * p + Q' * q, P * r + Q' * w, by
      rw [hα, hβ]; push_cast; ring⟩
  ext z
  rw [Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [Iform, Q.mem_Iq_iff hn'] at hz'
    obtain ⟨P, Q', rfl⟩ := hz'
    refine ⟨(P : O) * α + (Q' : O) * β, memα P Q', ?_⟩
    linear_combination (P : O) * I3 + (Q' : O) * I4
  · rintro ⟨z', hz', rfl⟩
    rw [Iform, Q.mem_Iq_iff hn] at hz'
    obtain ⟨P, Q', rfl⟩ := hz'
    refine ⟨((P * w - Q' * q : ℤ) : O) * a' + ((-P * r + Q' * p : ℤ) : O) * u', ?_, ?_⟩
    · rw [Iform, Q.mem_Iq_iff hn']
      exact ⟨P * w - Q' * q, -P * r + Q' * p, rfl⟩
    · have hdetO : (p : O) * w - q * r = 1 := by
        have := congrArg (Int.cast : ℤ → O) hdet
        push_cast at this; exact this
      have ha_eq : (a : O) = w * α - r * β := by
        rw [hα, hβ]; linear_combination (-(a : O)) * hdetO
      have hu_eq : u = -(q : O) * α + p * β := by
        rw [hα, hβ]; linear_combination (-u) * hdetO
      push_cast
      push_cast at I3 I4
      linear_combination (-((P : O) * w - Q' * q)) * I3 + (-(-(P : O) * r + Q' * p)) * I4 +
        (-((a' : O) * αb * P)) * ha_eq + (-((a' : O) * αb * Q')) * hu_eq

end QOrd

end RamanujanPetersson
