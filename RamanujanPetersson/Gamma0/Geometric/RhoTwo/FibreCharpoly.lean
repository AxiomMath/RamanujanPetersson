module

public import RamanujanPetersson.Geometric.RhoTwo.CurveCharpoly
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.FibrePoints
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.FibreDim

/-!
# The characteristic polynomial of Frobenius on `H¹` of a fibre

For `t ∈ U_g(F_{p^N})` lying over the closed point `y` of degree `d`, the `(N / d)`-th power of the
geometric Frobenius of `κ(y)` on `H¹(E_ȳ, ℚ_ℓ)` has characteristic polynomial `X² - a_t X + p^N`,
where `a_t = p^N + 1 - #E_t(F_{p^N})` is the trace of Frobenius of the fibre `C.map (baseEval t)`.

## Main results

* `charpoly_rFibFrob_pow`: `charpoly (rFibFrob C ℓ y ^ (N / d)) = X² - a_t X + p^N`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For `ℓ ≠ p`, `N ≥ 1` and `t : BPoint g N`, the characteristic polynomial of the `(N / d)`-th
power of `rFibFrob C ℓ (baseClosed t)`, where `d` is the residue degree of `basePt t`, is
`X ^ 2 - a X + p ^ N` with `a = traceFrob (C.map (baseEval t))`. -/
theorem charpoly_rFibFrob_pow [Fact (ℓ ≠ p)] {N : ℕ} (hN : 1 ≤ N) (t : BPoint g N) :
    (rFibFrob C ℓ (baseClosed t) ^ (N / residueDegree (baseHom g) (basePt t))).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (traceFrob (C.map (baseEval t)) : ℚ_[ℓ]) * Polynomial.X +
        Polynomial.C ((p : ℚ_[ℓ]) ^ N) := by
  obtain ⟨inst, hrank, hdiv, hpts⟩ := exists_algebra_rFib_points C hN t
  letI := inst
  set d := residueDegree (baseHom g) (basePt t) with hd
  haveI : FiniteDimensional (rRes (baseClosed t)) (GaloisField p N) := Module.Finite.of_finite
  have hℓ : ℓ ≠ ringChar (rRes (baseClosed t)) := by
    rw [ringChar.eq (rRes (baseClosed t)) p]; exact Fact.out
  have h := charpoly_pow_frobenius_one_of_curve (baseSite g) (rFibObj C (baseClosed t)) (rFibHom C (baseClosed t)) ℓ hℓ p d
    (card_rRes (baseClosed t)) (finrank_rFibH1 C ℓ (baseClosed t)) (GaloisField p N)
  have hcardGF : Fintype.card (GaloisField p N) = p ^ N := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p N (by omega)
  have hpow : Fintype.card (rRes (baseClosed t)) ^ (N / d) = p ^ N := by
    rw [card_rRes (baseClosed t), ← pow_mul]
    exact congrArg _ hdiv
  rw [hrank, hpow, hpts] at h
  have hc : ((Fintype.card (rRes (baseClosed t)) : ℚ_[ℓ])) ^ (N / d) = (p : ℚ_[ℓ]) ^ N := by
    rw [← Nat.cast_pow, hpow]; push_cast; rfl
  have htf : (((1 + p ^ N : ℕ) : ℚ_[ℓ]) - (Nat.card (C.map (baseEval t)).toAffine.Point : ℚ_[ℓ])) =
      (traceFrob (C.map (baseEval t)) : ℚ_[ℓ]) := by
    simp only [traceFrob, hcardGF]
    push_cast
    ring
  rw [hc, htf] at h
  exact h
