module

public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

/-!
# Traces over extensions of a curve with trace `0` over `𝔽_p`

If the nonsingular curve `y² = x³ + Ax + B` over `ZMod p`, `p ≠ 2`, has trace of Frobenius `0`,
then over a finite extension of `ZMod p` of degree `2m` its trace of Frobenius is `2 (-p)ᵐ`.

## Main results

* `SS3.traceFrob_ext_of_trace_zero`: the trace over the extension of degree `2m` is `2 (-p)ᵐ`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS3

/-- If `y² = x³ + Ax + B` over `ZMod p` is nonsingular, `2 ≠ 0` in `ZMod p`, and its trace of
Frobenius is `0`, then for a finite field `E` with `Module.finrank (ZMod p) E = 2 * m` the curve
with coefficients mapped to `E` has trace of Frobenius `2 * (-p) ^ m`. -/
theorem traceFrob_ext_of_trace_zero (p : ℕ) [hp : Fact p.Prime] (A B : ZMod p)
    (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (htr : traceFrob (shortW A B) = 0)
    (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E] (m : ℕ)
    (hE : Module.finrank (ZMod p) E = 2 * m) :
    traceFrob (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)) =
      2 * (-(p : ℤ)) ^ m := by
  classical
  have : (shortW A B).IsElliptic := shortW_isElliptic h2 A B hAB
  set W : WeierstrassCurve.Affine (ZMod p) := (shortW A B).toAffine with hW
  have h1 : W.frobeniusTrace = 0 := by
    rw [hW, ← traceFrob_eq_frobeniusTrace]; exact htr
  have hq : (Nat.card (ZMod p) : ℤ) = p := by simp
  have key : ∀ k : ℕ, W.frobeniusPowTrace (2 * k) = 2 * (-(p : ℤ)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := WeierstrassCurve.frobeniusPowTrace_add_two W (2 * k)
      rw [h1, hq, zero_mul, zero_sub, ih] at this
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, this, pow_succ]
      ring
  have hfin := WeierstrassCurve.frobeniusPowTrace_finrank W E
  rw [hE, key] at hfin
  have e : (shortW A B).map (algebraMap (ZMod p) E) =
      shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B) := by
    ext <;> simp [shortW]
  have : (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)).IsElliptic := by
    rw [← e]; infer_instance
  rw [traceFrob_eq_frobeniusTrace, hfin, ← e]
  rfl

end RamanujanPetersson.SS3
