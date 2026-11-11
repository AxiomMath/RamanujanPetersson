module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Hnf
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Invariance

/-!
# Class groups: the index of `(a, ω - t)` is `a`

If `a c = t² - st + m`, then `x + yω ↦ x + ty` is a surjective ring homomorphism `O → ℤ/|a|ℤ` with
kernel `(a, ω - t)`, so `#(O ⧸ (a, ω - t)) = |a|`.

## Main definitions

* `QOrd.redMod`: the ring homomorphism `O → ℤ/|a|ℤ`, `x + yω ↦ x + ty`.

## Main results

* `QOrd.xy_mul`: the coordinates of a product.
* `QOrd.ker_redMod`: the kernel of `redMod` is `(a, ω - t)`.
* `QOrd.natCard_quot`: `#(O ⧸ (a, ω - t)) = |a|`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

omit [IsDomain O] in
/-- `x (z + w) = x z + x w`. -/
theorem x_add' (z w : O) : Q.x (z + w) = Q.x z + Q.x w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).1

omit [IsDomain O] in
/-- The coordinates of a product: `x (zw) = x z · x w - m · y z · y w` and
`y (zw) = x z · y w + y z · x w + s · y z · y w`. -/
theorem xy_mul (z w : O) :
    Q.x (z * w) = Q.x z * Q.x w - Q.m * Q.y z * Q.y w ∧
      Q.y (z * w) = Q.x z * Q.y w + Q.y z * Q.x w + Q.s * Q.y z * Q.y w := by
  have h : z * w = ((Q.x z * Q.x w - Q.m * Q.y z * Q.y w : ℤ) : O) +
      ((Q.x z * Q.y w + Q.y z * Q.x w + Q.s * Q.y z * Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast
    linear_combination (Q.y z : O) * Q.y w * Q.rel
  exact Q.coord_unique h

omit [IsDomain O] in
/-- `x n = n` for `n ∈ ℤ`. -/
theorem x_cast' (n : ℤ) : Q.x (n : O) = n :=
  (Q.coord_unique (z := (n : O)) (a := n) (b := 0) (by simp)).1

omit [IsDomain O] in
/-- `y n = 0` for `n ∈ ℤ`. -/
theorem y_cast' (n : ℤ) : Q.y (n : O) = 0 :=
  (Q.coord_unique (z := (n : O)) (a := n) (b := 0) (by simp)).2

/-- Reduction modulo `(a, ω - t)` when `a c = t² - st + m`: the ring homomorphism `O → ℤ/|a|ℤ`,
`x + yω ↦ x + ty`. -/
def redMod (Q : QOrd O) {a t c : ℤ} (h : Q.NormEq a t c) : O →+* ZMod a.natAbs where
  toFun z := ((Q.x z + t * Q.y z : ℤ) : ZMod a.natAbs)
  map_one' := by
    have h1 := Q.x_cast' 1
    have h2 := Q.y_cast' 1
    simp only [Int.cast_one] at h1 h2
    simp [h1, h2]
  map_zero' := by
    have h1 := Q.x_cast' 0
    have h2 := Q.y_cast' 0
    simp only [Int.cast_zero] at h1 h2
    simp [h1, h2]
  map_add' z w := by
    rw [Q.x_add', Q.y_add']
    push_cast; ring
  map_mul' z w := by
    obtain ⟨hx, hy⟩ := Q.xy_mul z w
    have hac : ((a * c : ℤ) : ZMod a.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.2 ⟨c, rfl⟩
    have h0 : ((a * c : ℤ) : ZMod a.natAbs) = ((t ^ 2 - Q.s * t + Q.m : ℤ) : ZMod a.natAbs) := by
      rw [show a * c = t ^ 2 - Q.s * t + Q.m from h]
    rw [hx, hy]
    have : ((t ^ 2 - Q.s * t + Q.m : ℤ) : ZMod a.natAbs) = 0 := by rw [← h0]; exact hac
    push_cast at this ⊢
    linear_combination (-(Q.y z : ZMod a.natAbs)) * Q.y w * this

omit [IsDomain O] in
/-- If `a c = t² - st + m`, the kernel of `redMod` is `(a, ω - t)`. -/
theorem ker_redMod {a t c : ℤ} (h : Q.NormEq a t c) : RingHom.ker (redMod Q h) = Q.Iq a t := by
  ext z
  rw [RingHom.mem_ker, Q.mem_Iq_iff h]
  change ((Q.x z + t * Q.y z : ℤ) : ZMod a.natAbs) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Q.y z, ?_⟩
    have : Q.x z = a * k - t * Q.y z := by linarith
    have hxO : (Q.x z : O) = a * k - t * Q.y z := by
      have := congrArg (Int.cast : ℤ → O) this
      push_cast at this; exact this
    calc z = (Q.x z : O) + (Q.y z : O) * Q.ω := Q.eq_xy z
      _ = (k : O) * a + (Q.y z : O) * (Q.ω - t) := by rw [hxO]; ring
  · rintro ⟨p, q, hz⟩
    have h1 : z = ((p * a - q * t : ℤ) : O) + (q : O) * Q.ω := by rw [hz]; push_cast; ring
    obtain ⟨hx, hy⟩ := Q.coord_unique h1
    exact ⟨p, by rw [hx, hy]; ring⟩

omit [IsDomain O] in
/-- If `a c = t² - st + m`, then `#(O ⧸ (a, ω - t)) = |a|`. -/
theorem natCard_quot {a t c : ℤ} (h : Q.NormEq a t c) :
    Nat.card (O ⧸ Q.Iq a t) = a.natAbs := by
  have hsurj : Function.Surjective (redMod Q h) := by
    intro u
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective u
    refine ⟨(k : O), ?_⟩
    change (((Q.x (k : O) + t * Q.y (k : O) : ℤ)) : ZMod a.natAbs) = k
    rw [Q.x_cast', Q.y_cast']; simp
  let e : (O ⧸ Q.Iq a t) ≃+* ZMod a.natAbs :=
    (Ideal.quotEquivOfEq (ker_redMod h).symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

end QOrd

end RamanujanPetersson
