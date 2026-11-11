module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Cls

/-!
# Class groups: the ideal of a primitive form

For an imaginary quadratic order `O = ℤ[ω]` (`ω² = sω - m`) and a primitive form `[a, b, c]` with
`a > 0` and `4ac - b² = 4m - s²`, the ideal `(a, ω - (s - b)/2)` of `O` is invertible; its class in
`ClassGroup O` is the class of the form.

## Main definitions

* `QOrd.IsPF`: `[a, b, c]` is primitive with `a > 0` and `4ac - b² = 4m - s²`.
* `QOrd.tOf`: `t = (s - b)/2`.
* `QOrd.Iform`: the ideal `(a, ω - (s - b)/2)` of the form `[a, b, c]`.
* `QOrd.Phi`: the class in `ClassGroup O` of a primitive form.

## Main results

* `QOrd.IsPF.normEq`: `a c = t² - st + m` for `t = (s - b)/2`.
* `QOrd.IsPF.invt`: the ideal of a primitive form is invertible.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] (Q : QOrd O)

/-- A primitive positive definite form `[a, b, c]` of discriminant `-(s² - 4m)`: `a > 0`,
`4ac - b² = 4m - s²` and `gcd(a, b, c) = 1`. -/
structure IsPF (a b c : ℤ) : Prop where
  pos : 0 < a
  disc : 4 * a * c - b ^ 2 = 4 * Q.m - Q.s ^ 2
  prim : Int.gcd (Int.gcd a b) c = 1

/-- `t = (s - b)/2` (integer division). -/
def tOf (b : ℤ) : ℤ := (Q.s - b) / 2

variable {Q}

omit [IsDomain O] in
/-- If `4ac - b² = 4m - s²`, then `s - b` is even. -/
theorem parity_sb {a b c : ℤ} (h : 4 * a * c - b ^ 2 = 4 * Q.m - Q.s ^ 2) : (Q.s - b) % 2 = 0 := by
  by_contra hne
  have h1 : Odd (Q.s - b) := Int.odd_iff.2 (by omega)
  have h2 : Odd (Q.s + b) := by
    have : Q.s + b = (Q.s - b) + 2 * b := by ring
    rw [this]; exact h1.add_even (even_two_mul b)
  have h3 : Odd ((Q.s - b) * (Q.s + b)) := h1.mul h2
  have h4 : (Q.s - b) * (Q.s + b) = 4 * (Q.m - a * c) := by linear_combination h
  rw [h4] at h3
  obtain ⟨k, hk⟩ := h3
  omega

omit [IsDomain O] in
/-- For a primitive form `[a, b, c]`, `2 t = s - b` where `t = (s - b)/2`. -/
theorem IsPF.two_t {a b c : ℤ} (h : Q.IsPF a b c) : 2 * Q.tOf b = Q.s - b := by
  have := parity_sb h.disc
  unfold tOf; omega

omit [IsDomain O] in
/-- For a primitive form `[a, b, c]` and `t = (s - b)/2`, `a c = t² - st + m`. -/
theorem IsPF.normEq {a b c : ℤ} (h : Q.IsPF a b c) : Q.NormEq a (Q.tOf b) c := by
  have h2 := h.two_t
  have hd := h.disc
  unfold NormEq
  have : 4 * (a * c) = 4 * (Q.tOf b ^ 2 - Q.s * Q.tOf b + Q.m) := by
    have hb : b = Q.s - 2 * Q.tOf b := by omega
    rw [hb] at hd
    nlinarith
  omega

/-- The ideal `(a, ω - (s-b)/2)` of the form `[a, b, c]`. -/
noncomputable def Iform (a b : ℤ) : Ideal O := Q.Iq a (Q.tOf b)

omit [IsDomain O] in
/-- The ideal `(a, ω - t)` of a primitive form `[a, b, c]` (`t = (s - b)/2`) is invertible:
`(a, ω - t) (a, ω - (s - t)) = (a)`. -/
theorem IsPF.invt {a b c : ℤ} (h : Q.IsPF a b c) : Invt (Q.Iform a b) := by
  refine ⟨Q.Iq a (Q.s - Q.tOf b), (a : O), ?_, ?_⟩
  · exact QOrd.cast_ne Q h.pos.ne'
  · have := Q.Iq_mul_conj h.normEq (by
      have h2 := h.two_t
      have : Q.s - 2 * Q.tOf b = b := by omega
      rw [this]; exact h.prim)
    exact this

/-- The class of the primitive form `[a, b, c]`: the class in `ClassGroup O` of
`(a, ω - (s - b)/2)`. -/
noncomputable def Phi {a b c : ℤ} (h : Q.IsPF a b c) : ClassGroup O := h.invt.cls

end QOrd

end RamanujanPetersson
