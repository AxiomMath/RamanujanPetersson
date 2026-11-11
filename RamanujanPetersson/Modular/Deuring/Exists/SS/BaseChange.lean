module

public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The trace of a trace-zero curve over `F_p` after base change to `F_{pⁿ}`

`(W⁄E).frobeniusTrace = W.frobeniusPowTrace [E : F]` (`frobeniusPowTrace_finrank`) and the
recurrence `t (k + 2) = a t (k + 1) - p t k` (`frobeniusPowTrace_add_two`) with `a = 0` give
`t k = 0` for `k` odd and `t (2m) = 2 (-p)^m`.

## Main results

* `traceFrob_baseChange_of_traceFrob_eq_zero`: a short curve over `F_p` with trace `0` has trace
  `0` over `F_{pⁿ}` for `n` odd and `2 (-p)^{n/2}` for `n` even.
-/

@[expose] public section

namespace RamanujanPetersson

/-- If `y² = x³ + ax + b` over `ZMod p` (`p ≥ 5`) is nonsingular with trace `0`, then over
`GaloisField p n` (`n ≥ 1`) its trace is `0` for `n` odd and `2 (-p)^{n/2}` for `n` even. -/
theorem traceFrob_baseChange_of_traceFrob_eq_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h0 : traceFrob (shortW a b) = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    traceFrob (shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b)) =
      if Odd n then 0 else 2 * (-(p : ℤ)) ^ (n / 2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have := shortW_isElliptic h2 a b hab
  set W := shortW a b with hW
  have ht1 : W.frobeniusPowTrace 1 = 0 := by
    rw [WeierstrassCurve.frobeniusPowTrace_one, ← traceFrob_eq_frobeniusTrace]; exact h0
  have hrec : ∀ k, W.frobeniusPowTrace (k + 2) = -(p : ℤ) * W.frobeniusPowTrace k := by
    intro k
    rw [WeierstrassCurve.frobeniusPowTrace_add_two, ← traceFrob_eq_frobeniusTrace, h0]
    simp [ZMod.card]
  have hmain : ∀ j, W.frobeniusPowTrace (2 * j + 1) = 0 ∧
      W.frobeniusPowTrace (2 * j) = 2 * (-(p : ℤ)) ^ j := by
    intro j
    induction j with
    | zero => simp [ht1]
    | succ j ih =>
      refine ⟨?_, ?_⟩
      · rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, hrec, ih.1]; simp
      · rw [show 2 * (j + 1) = (2 * j) + 2 by ring, hrec, ih.2]; ring
  have hfr := WeierstrassCurve.frobeniusPowTrace_finrank W (GaloisField p n)
  rw [GaloisField.finrank p (by omega)] at hfr
  have h2E : (2 : GaloisField p n) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap (ZMod p) (GaloisField p n)).injective
    rw [map_ofNat, map_zero]; exact h
  have := shortW_isElliptic h2E (algebraMap (ZMod p) (GaloisField p n) a)
    (algebraMap (ZMod p) (GaloisField p n) b) (by
      intro h
      apply hab
      apply (algebraMap (ZMod p) (GaloisField p n)).injective
      rw [map_zero, map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat]
      exact h)
  have : traceFrob (shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b)) = W.frobeniusPowTrace n := by
    rw [hfr, traceFrob_eq_frobeniusTrace]
    have hc : shortW (algebraMap (ZMod p) (GaloisField p n) a)
        (algebraMap (ZMod p) (GaloisField p n) b) = WeierstrassCurve.Affine.baseChange W
          (GaloisField p n) := by
      simp only [hW]
      ext <;> simp [shortW, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange]
    simp only [hc]
  rw [this]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [ite_eq_right (by simp), (hmain j).2]
    congr 2; omega
  · rw [ite_eq_left ⟨j, rfl⟩, (hmain j).1]

end RamanujanPetersson
