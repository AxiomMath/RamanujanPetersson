module

public import RamanujanPetersson.EllipticCurve.Hasse.Twist
public import RamanujanPetersson.EllipticCurve.Hasse.SymHeight
public import RamanujanPetersson.EllipticCurve.Hasse.Doubling
public import RamanujanPetersson.EllipticCurve.Hasse.ShortGroupLaw
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# The exact parallelogram law for `ht`

If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then `ht (A + B) + ht (A - B) = 2 ht A + 2 ht B` for all
points `A`, `B` of the twist `E_d`. With `Θ = diag(1, d, d²)` and
`S(A, B) = sym2 (xrepD A) (xrepD B) = Θ · sym2x A B`: the height of `S(A, B)` is `ht A + ht B`
(`projHeight_sym2`); the addition-subtraction map `σ₀ = shortSigma a b` over `F(T)` satisfies
`σ₀ ∘ Θ = Θ ∘ σ_d` for the addition-subtraction map `σ_d` of `E_d`, so
`σ₀ (S(A, B)) = c • S(A + B, A - B)` for some `c ≠ 0` (`shortSigma_sym2x`); and `σ₀` doubles the
height (`projHeight_shortSigma`).

## Main results

* `ht_add_add_sub`: the parallelogram law `ht (A + B) + ht (A - B) = 2 ht A + 2 ht B`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (a b : F)

/-- `sym2 (xrepD A) (xrepD B) = Θ · sym2x A B`, where `Θ = diag(1, d, d²)`. -/
theorem sym2_xrepD_eq (A B : (twist a b).toAffine.Point) :
    sym2 (xrepD a b A) (xrepD a b B) =
      ![(A.sym2x B) 0, dT a b * (A.sym2x B) 1, dT a b ^ 2 * (A.sym2x B) 2] := by
  ext i
  fin_cases i <;> simp [sym2, xrepD, Point.sym2x] <;> ring

/-- `σ₀ ∘ Θ = Θ ∘ σ_d`, where `Θ = diag(1, d, d²)`, `σ₀ = shortSigma a b` and
`σ_d = shortSigma (a d²) (b d³)` over `F(T)`. -/
theorem shortSigma_theta (v : Fin 3 → RatFunc F) :
    shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
        ![v 0, dT a b * v 1, dT a b ^ 2 * v 2] =
      ![(shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 0,
        dT a b * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 1,
        dT a b ^ 2 * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 2] := by
  ext i
  fin_cases i <;> simp [shortSigma] <;> ring

variable [DecidableEq (RatFunc F)] [(twist a b).IsElliptic]

/-- The parallelogram law for the height on the twist: if `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then
`ht (A + B) + ht (A - B) = 2 ht A + 2 ht B`. -/
theorem ht_add_add_sub (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (A B : (twist a b).toAffine.Point) :
    ht a b (A + B) + ht a b (A - B) = 2 * ht a b A + 2 * ht a b B := by
  have hu : ∀ P : (twist a b).toAffine.Point, xrepD a b P ≠ 0 := xrepD_ne_zero a b
  have hS : sym2 (xrepD a b A) (xrepD a b B) ≠ 0 := sym2_ne_zero _ _ (hu A) (hu B)
  have : (shortCurve (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3)).IsElliptic := inferInstanceAs (twist a b).IsElliptic
  obtain ⟨c, hc, hcσ⟩ := shortSigma_sym2x (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3) A B
  have hcσ' : shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
      (algebraMap F (RatFunc F) b * dT a b ^ 3) (Point.sym2x A B) =
      c • Point.sym2x (A + B) (A - B) := hcσ
  have e : shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
      (sym2 (xrepD a b A) (xrepD a b B)) = c • sym2 (xrepD a b (A + B)) (xrepD a b (A - B)) := by
    rw [sym2_xrepD_eq, shortSigma_theta, hcσ', sym2_xrepD_eq]
    ext i
    fin_cases i <;> simp <;> ring
  have h1 := projHeight_shortSigma a b h2 hΔ _ hS
  rw [e, projHeight_smul c hc, projHeight_sym2 _ _ (hu _) (hu _),
    projHeight_sym2 _ _ (hu _) (hu _)] at h1
  simp only [ht]
  omega

end RamanujanPetersson.Hasse
