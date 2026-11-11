module

public import RamanujanPetersson.EllipticCurve.Hasse.Twist
public import RamanujanPetersson.EllipticCurve.Hasse.PolyPair

/-!
# `x(Ψ - P₀)` explicitly

Let `q = #F` be odd, `f = X³ + a X + b` and `g = f^((q-1)/2)`. On the twist `E_d`, the line through
`Ψ` and `-P₀ = (dT, -d²)` has slope `λ = d (g + 1) / (T^q - T)`, so `x(Ψ - P₀) = λ² - dT^q - dT`,
and `x(Ψ - P₀) / d = nPoly / (T^q - T)²` with
`nPoly = X^(2q+1) + X^(q+2) + a X^q + a X + 2b + 2 f g`.

## Main definitions

* `fPoly`: the cubic `X³ + a X + b`.
* `nPoly`: the numerator of `x(Ψ - P₀) / d`.

## Main results

* `ht_Psi_sub`: `ht (Ψ - P₀)` is the projective height of `(nPoly : (X^q - X)²)`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F]

/-- The cubic `f = X³ + a X + b`. -/
noncomputable def fPoly (a b : F) : F[X] := X ^ 3 + C a * X + C b

/-- The numerator `X^(2q+1) + X^(q+2) + a X^q + a X + 2b + 2 f f^((q-1)/2)` of
`x(Ψ - P₀) / d = nPoly / (X^q - X)²`, where `f = X³ + a X + b` and `q = #F`. -/
noncomputable def nPoly (a b : F) : F[X] :=
  X ^ (2 * Fintype.card F + 1) + X ^ (Fintype.card F + 2) + C a * X ^ Fintype.card F + C a * X
    + 2 * C b + 2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2)

variable [DecidableEq (RatFunc F)] (a b : F) [(twist a b).IsElliptic]

/-- For `q = #F` odd and `q ≥ 3`, `ht (Ψ - P₀)` is the projective height of the pair
`(nPoly, (X^q - X)²)` of polynomials, viewed in `F(T)`. -/
theorem ht_Psi_sub (hq : Odd (Fintype.card F)) (hq3 : 3 ≤ Fintype.card F) :
    ht a b (Psi a b hq - P0 a b) =
      projHeight ![algebraMap F[X] (RatFunc F) (nPoly a b),
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)] := by
  have hne : (RatFunc.X : RatFunc F) ^ Fintype.card F ≠ RatFunc.X := by
    intro h
    have h' : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) = algebraMap F[X] (RatFunc F) X := by
      simpa using h
    have := congrArg (fun p => Polynomial.coeff p (Fintype.card F))
      (IsFractionRing.injective F[X] (RatFunc F) h')
    simp [Polynomial.coeff_X] at this
    omega
  have hxx : dT a b * (RatFunc.X : RatFunc F) ^ Fintype.card F ≠ dT a b * RatFunc.X :=
    fun h => hne (mul_left_cancel₀ (dT_ne_zero a b) h)
  have hsub := Point.xRep_sub_of_X_ne (W := (twist a b).toAffine)
    (equation_iff_nonsingular.mp (equation_Psi a b hq))
    (equation_iff_nonsingular.mp (equation_P0 a b)) hxx
  unfold ht xrepD Psi P0
  rw [hsub]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, twist, shortCurve, RatFunc.algebraMap_eq_C,
    zero_mul, add_zero, zero_add, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, map_pow, map_sub, RatFunc.algebraMap_X]
  obtain ⟨k, hk⟩ := hq
  have hk2 : (Fintype.card F + 3) / 2 = k + 2 := by omega
  have hk1 : (Fintype.card F - 1) / 2 = k := by omega
  rw [hk2]
  have hd := dT_pow_card a b
  have hdA : dT a b = algebraMap F[X] (RatFunc F) (fPoly a b) := by simp [dT, fPoly]
  have hn : algebraMap F[X] (RatFunc F) (nPoly a b) =
      ((RatFunc.X : RatFunc F) ^ Fintype.card F) ^ 2 * RatFunc.X +
      (RatFunc.X : RatFunc F) ^ Fintype.card F * RatFunc.X ^ 2 +
      algebraMap F (RatFunc F) a * RatFunc.X ^ Fintype.card F +
      algebraMap F (RatFunc F) a * RatFunc.X + 2 * algebraMap F (RatFunc F) b +
      2 * dT a b * dT a b ^ k := by
    rw [hdA]
    simp only [nPoly, hk1, map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_ofNat]
    rw [pow_add, pow_add, pow_succ, pow_mul]
    simp only [RatFunc.algebraMap_eq_C]
    ring
  rw [hn]
  have hDne := dT_ne_zero a b
  have hEne : ((RatFunc.X : RatFunc F) ^ Fintype.card F - RatFunc.X) ≠ 0 := sub_ne_zero.mpr hne
  set D := dT a b with hDdef
  set Xq : RatFunc F := RatFunc.X ^ Fintype.card F with hXq
  have hD : D = RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X +
    algebraMap F (RatFunc F) b := rfl
  have hDq : D * (D ^ k) ^ 2 =
      Xq ^ 3 + algebraMap F (RatFunc F) a * Xq + algebraMap F (RatFunc F) b := by
    have : D * (D ^ k) ^ 2 = D ^ Fintype.card F := by rw [hk]; ring
    rw [this, hd, hXq]; ring
  have hN : (D ^ (k + 2) + D ^ 2) ^ 2 - (D * Xq + D * RatFunc.X) * (D * Xq - D * RatFunc.X) ^ 2 =
      D ^ 3 * (Xq ^ 2 * RatFunc.X + Xq * RatFunc.X ^ 2 + algebraMap F (RatFunc F) a * Xq +
        algebraMap F (RatFunc F) a * RatFunc.X + 2 * algebraMap F (RatFunc F) b +
        2 * D * D ^ k) := by
    rw [pow_add]
    linear_combination D ^ 3 * hDq + D ^ 3 * hD
  have key : (![((D ^ (k + 2) + D ^ 2) ^ 2 -
        (D * Xq + D * RatFunc.X) * (D * Xq - D * RatFunc.X) ^ 2) /
      (D * Xq - D * RatFunc.X) ^ 2, D] : Fin 2 → RatFunc F) =
      (D / (Xq - RatFunc.X) ^ 2) • ![Xq ^ 2 * RatFunc.X + Xq * RatFunc.X ^ 2 +
        algebraMap F (RatFunc F) a * Xq + algebraMap F (RatFunc F) a * RatFunc.X +
        2 * algebraMap F (RatFunc F) b + 2 * D * D ^ k, (Xq - RatFunc.X) ^ 2] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      rw [hN, show (D * Xq - D * RatFunc.X) ^ 2 = D ^ 2 * (Xq - RatFunc.X) ^ 2 by ring]
      field_simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      simp [mul_comm]
  rw [key]
  exact projHeight_smul _ (div_ne_zero hDne (pow_ne_zero _ hEne)) _

end RamanujanPetersson.Hasse
