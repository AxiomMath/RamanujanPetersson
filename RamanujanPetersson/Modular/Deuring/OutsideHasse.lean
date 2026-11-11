module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.EllipticCurve.Hasse

/-!
# Traces outside the Hasse interval

For `t² > 4q` both sides of the Deuring–Schoof formula vanish: `traceCount` by the Hasse bound
`traceFrob_sq_le`, and `hurwitzP` because `H(N) = 0` for `N < 0`.

## Main results

* `hurwitz_of_neg_hz`: `H(N) = 0` for `N < 0`.
* `hurwitzP_of_neg`: `hurwitzP p N = 0` for a prime `p` and `N < 0`.
* `isElliptic_shortW`: if `(2 : F) ≠ 0`, `y² = x³ + ax + b` is elliptic when `4a³ + 27b² ≠ 0`.
* `traceCount_eq_zero_of_lt`: if `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `traceCount F t = 0` for
  `t² > 4 #F`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `H(N) = 0` for `N < 0`. -/
lemma hurwitz_of_neg_hz (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  omega

/-- For a prime `p` and `N < 0`, `hurwitzP p N = 0`. -/
theorem hurwitzP_of_neg (p : ℕ) (hp : p.Prime) (N : ℤ) (hN : N < 0) : hurwitzP p N = 0 := by
  unfold hurwitzP
  rw [hurwitz_of_neg_hz N hN]
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by
    have := hp.pos
    positivity
  have : N / (p : ℤ) ^ 2 < 0 := Int.ediv_neg_of_neg_of_pos hN hp2
  rw [hurwitz_of_neg_hz _ this]
  simp

/-- If `(2 : F) ≠ 0` and `4a³ + 27b² ≠ 0`, the curve `y² = x³ + ax + b` is elliptic. -/
theorem isElliptic_shortW {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.mpr h16) h

/-- Over a finite field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `traceCount F t = 0` when
`t² > 4 #F`: no nonsingular short Weierstrass curve has trace of Frobenius `t` outside the Hasse
interval. -/
theorem traceCount_eq_zero_of_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : ℤ) (ht : 4 * (Fintype.card F : ℤ) < t ^ 2) :
    traceCount F t = 0 := by
  unfold traceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ - ⟨hab, htr⟩
  have := isElliptic_shortW h2 a b hab
  have := traceFrob_sq_le h2 h3 (shortW a b)
  rw [htr] at this
  omega

end RamanujanPetersson
