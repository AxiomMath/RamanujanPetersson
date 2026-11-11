module

public import RamanujanPetersson.Geometric.RhoTwo.CurveCharpoly
public import RamanujanPetersson.Geometric.RhoTwo.FibrePoints
public import RamanujanPetersson.Geometric.RhoTwo.FibreDim

/-!
# The Frobenius on `H¹` of a fibre of the `j`-family

For `ℓ ≠ p`, `t ∈ U(F_{p^N})` and `y` the closed point below `t`, the characteristic polynomial of
`F_y^{N/deg y}` on `H¹(E_ȳ, ℚ_ℓ)` is `X² - a_t X + p^N`, where
`a_t = traceFrob (ofJ t) = p^N + 1 - #(ofJ t)(F_{p^N})`. This is the formula for curves with
`b₁ = 2` (`charpoly_pow_frobenius_one_of_curve`) applied to `E_y` over `κ(y)` and the extension
`F_{p^N} / κ(y)` of degree `N / deg y`.

## Main results

* `charpoly_jFibFrob_pow`: `charpoly(F_y^{N/deg y} | H¹(E_ȳ)) = X² - a_t X + p^N`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For `ℓ ≠ p`, `N ≥ 1` and `t ∈ U(F_{p^N})`, with `y` the closed point below `t`, the
characteristic polynomial of `(jFibFrob ℓ y) ^ (N / deg y)` is `X² - traceFrob (ofJ t) X + p^N`. -/
theorem charpoly_jFibFrob_pow [Fact (ℓ ≠ p)] {N : ℕ} (hN : 1 ≤ N) (t : JPoint (p := p) N) :
    (jFibFrob ℓ (jLineClosed t) ^ (N / residueDegree (jLineHom p) (jLinePt t))).charpoly =
      Polynomial.X ^ 2 - C (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) * Polynomial.X +
        C ((p : ℚ_[ℓ]) ^ N) := by
  obtain ⟨inst, hrank, hdiv, hpts⟩ := exists_algebra_jFib_points hN t
  letI := inst
  set d := residueDegree (jLineHom p) (jLinePt t) with hd
  haveI : FiniteDimensional (jRes (jLineClosed t)) (GaloisField p N) := Module.Finite.of_finite
  have hℓ : ℓ ≠ ringChar (jRes (jLineClosed t)) := by
    rw [ringChar.eq (jRes (jLineClosed t)) p]; exact Fact.out
  have h := charpoly_pow_frobenius_one_of_curve (jLineSite p) (jFibObj (jLineClosed t)) (jFibHom (jLineClosed t)) ℓ hℓ p d
    (card_jRes (jLineClosed t)) (finrank_jFibH1 ℓ (jLineClosed t)) (GaloisField p N)
  have hcardGF : Fintype.card (GaloisField p N) = p ^ N := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p N (by omega)
  have hpow : Fintype.card (jRes (jLineClosed t)) ^ (N / d) = p ^ N := by
    rw [card_jRes (jLineClosed t), ← pow_mul]
    exact congrArg _ hdiv
  rw [hrank, hpow, hpts] at h
  have hc : ((Fintype.card (jRes (jLineClosed t)) : ℚ_[ℓ])) ^ (N / d) = (p : ℚ_[ℓ]) ^ N := by
    rw [← Nat.cast_pow, hpow]; push_cast; rfl
  have htf : (((1 + p ^ N : ℕ) : ℚ_[ℓ]) - (Nat.card (WeierstrassCurve.ofJ t.1).toAffine.Point : ℚ_[ℓ])) =
      (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) := by
    simp only [traceFrob, hcardGF]
    push_cast
    ring
  rw [hc, htf] at h
  exact h
