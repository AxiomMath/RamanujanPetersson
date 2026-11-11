module

public import RamanujanPetersson.EllipticCurve.Hasse.ShortGroupLaw
public import RamanujanPetersson.EllipticCurve.Hasse.SymHeight
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The twisted curve over `F(T)`, the points `P₀`, `Ψ` and the height `ht`

For `W : y² = x³ + a x + b` over `F` (`q = #F` odd) put `d = T³ + aT + b ∈ F(T)` and
`E_d : y² = x³ + a d² x + b d³` over `F(T)` (the twist by `d`; `x_{E_d} = d · x_W`).
`P₀ = (dT, d²)` is the generic point `(T, √d)` and `Ψ = (d T^q, d^{(q+3)/2})` its Frobenius image
`(T^q, (√d)^q)`. The height of a point `A` is `ht A = projHeight (X(A) : d)`, i.e. the degree of
the rational function `x(A) = X(A)/d` (`ht 0 = 0`).

## Main definitions

* `dT`: the cubic `d = T³ + aT + b` in `F(T)`.
* `twist`: the twist `E_d : y² = x³ + a d² x + b d³`.
* `P0`: the generic point `(dT, d²)` of `E_d`.
* `Psi`: its Frobenius image `(d T^q, d^{(q+3)/2})`.
* `xrepD`: the projective `x`-coordinate `(X(A) : d)` of a point `A`.
* `ht`: the height of a point of `E_d`.

## Main results

* `ht_P0`: `ht P₀ = 1`.
* `ht_Psi`: `ht Ψ = q`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- `d = T³ + a T + b ∈ F(T)`. -/
noncomputable def dT (a b : F) : RatFunc F :=
  RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X + algebraMap F (RatFunc F) b

/-- `d = T³ + a T + b` is nonzero. -/
theorem dT_ne_zero (a b : F) : dT a b ≠ 0 := by
  have h : dT a b = algebraMap F[X] (RatFunc F) (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X +
      Polynomial.C b) := by
    simp [dT]
  rw [h]
  refine (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr ?_
  intro h0
  have := congrArg (fun p => Polynomial.coeff p 3) h0
  simp [Polynomial.coeff_X_pow] at this

/-- The twist `y² = x³ + a d² x + b d³` over `F(T)`. -/
noncomputable def twist (a b : F) : WeierstrassCurve (RatFunc F) :=
  shortCurve (algebraMap F (RatFunc F) a * dT a b ^ 2) (algebraMap F (RatFunc F) b * dT a b ^ 3)

/-- If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, the twist `y² = x³ + a d² x + b d³` is elliptic. -/
theorem twist_isElliptic (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b).IsElliptic := by
  have h2' : (2 : RatFunc F) ≠ 0 := by
    intro h
    exact h2 ((map_eq_zero_iff _ (algebraMap F (RatFunc F)).injective).mp
      (by rw [map_ofNat]; exact h))
  have hd := dT_ne_zero a b
  have hΔ' : algebraMap F (RatFunc F) (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hΔ
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have : (twist a b).Δ = -16 * dT a b ^ 6 * algebraMap F (RatFunc F) (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [twist, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [this]
  have h16 : (-16 : RatFunc F) ≠ 0 := by
    have : (16 : RatFunc F) = 2 ^ 4 := by norm_num
    simpa [this] using h2'
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hd)) hΔ'


section

variable [Fintype F] (a b : F)

omit [Fintype F] in
/-- The point `(dT, d²)` satisfies the equation of the twist. -/
theorem equation_P0 :
    (twist a b).toAffine.Equation (dT a b * RatFunc.X) (dT a b ^ 2) := by
  rw [equation_iff]
  have hd : dT a b = RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X +
    algebraMap F (RatFunc F) b := rfl
  simp only [twist, shortCurve]
  linear_combination (dT a b) ^ 3 * hd

/-- `d^q = T^(3q) + a T^q + b`, where `q = #F`. -/
theorem dT_pow_card : dT a b ^ Fintype.card F = RatFunc.X ^ (3 * Fintype.card F) +
    algebraMap F (RatFunc F) a * RatFunc.X ^ Fintype.card F + algebraMap F (RatFunc F) b := by
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card F (ringChar F)
  have : CharP (RatFunc F) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective _
  have : Fact (ringChar F).Prime := ⟨hpn⟩
  have hfrob : ∀ x y : RatFunc F,
      (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    intro x y
    rw [hcard]
    exact add_pow_char_pow x y (ringChar F) (n : ℕ)
  have hpow : ∀ c : F,
      (algebraMap F (RatFunc F) c) ^ Fintype.card F = algebraMap F (RatFunc F) c := by
    intro c
    rw [← map_pow, FiniteField.pow_card]
  unfold dT
  rw [hfrob, hfrob, mul_pow, hpow, hpow, pow_mul]

/-- For `q = #F` odd, the point `(d T^q, d^((q+3)/2))` satisfies the equation of the twist. -/
theorem equation_Psi (hq : Odd (Fintype.card F)) :
    (twist a b).toAffine.Equation (dT a b * RatFunc.X ^ Fintype.card F)
      (dT a b ^ ((Fintype.card F + 3) / 2)) := by
  rw [equation_iff]
  have hd := dT_pow_card a b
  obtain ⟨k, hk⟩ := hq
  have hk2 : (Fintype.card F + 3) / 2 = k + 2 := by omega
  rw [hk2]
  simp only [twist, shortCurve]
  have e : dT a b ^ (Fintype.card F + 3) = dT a b ^ 3 * dT a b ^ Fintype.card F := by
    rw [pow_add, mul_comm]
  have e2 : (dT a b ^ (k + 2)) ^ 2 = dT a b ^ (Fintype.card F + 3) := by
    rw [← pow_mul]; congr 1; omega
  rw [e2, e, hd]
  ring

variable [(twist a b).IsElliptic]

/-- The generic point `(dT, d²)`. -/
noncomputable def P0 : (twist a b).toAffine.Point :=
  .some _ _ ((equation_iff_nonsingular).mp (equation_P0 a b))

/-- The Frobenius image `(d T^q, d^{(q+3)/2})` of the generic point. -/
noncomputable def Psi (hq : Odd (Fintype.card F)) : (twist a b).toAffine.Point :=
  .some _ _ ((equation_iff_nonsingular).mp (equation_Psi a b hq))

end

variable (a b : F)

/-- The projective `x`-coordinate `(X(A) : d)` of a point of the twist (`(1 : 0)` for `0`). -/
noncomputable def xrepD (A : (twist a b).toAffine.Point) : Fin 2 → RatFunc F :=
  ![A.xRep 0, A.xRep 1 * dT a b]

/-- The height of a point `A` of the twist: `ht A = projHeight (X(A) : d)`, the degree of the
rational function `x(A) = X(A) / d` (`ht 0 = 0`). -/
noncomputable def ht (A : (twist a b).toAffine.Point) : ℕ := projHeight (xrepD a b A)

/-- The projective `x`-coordinate `(X(A) : d)` of a point `A` of the twist is a nonzero vector. -/
theorem xrepD_ne_zero (A : (twist a b).toAffine.Point) : xrepD a b A ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases A with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def, xrepD] at h0
  | some x y hxy => simp [xrepD, dT_ne_zero] at h1

/-- The projective height of `(Tⁿ : 1)` is `n`. -/
theorem projHeight_X_pow_one (n : ℕ) :
    projHeight (![(RatFunc.X : RatFunc F) ^ n, 1]) = n := by
  have hv : (![(RatFunc.X : RatFunc F) ^ n, 1]) ≠ 0 := fun h => by
    have := congrFun h 1; simp at this
  have hrep : IsProjRep (![(RatFunc.X : RatFunc F) ^ n, 1]) ![(Polynomial.X : F[X]) ^ n, 1] :=
    ⟨⟨1, one_ne_zero, fun i => by fin_cases i <;> simp⟩, fun g hg => by
      have := hg 1
      simpa using isUnit_of_dvd_one this⟩
  rw [projHeight_eq hv hrep]
  simp [maxDeg, Fin.univ_succ]

/-- `ht 0 = 0`. -/
theorem ht_zero : ht a b (0 : (twist a b).toAffine.Point) = 0 := by
  have hv : (![1, 0] : Fin 2 → RatFunc F) ≠ 0 := fun h => by
    have := congrFun h 0; simp at this
  have hrep : IsProjRep (![1, 0] : Fin 2 → RatFunc F) ![(1 : F[X]), 0] :=
    ⟨⟨1, one_ne_zero, fun i => by fin_cases i <;> simp⟩, fun g hg => by
      simpa using isUnit_of_dvd_one (hg 0)⟩
  have : projHeight (![1, 0] : Fin 2 → RatFunc F) = 0 := by
    rw [projHeight_eq hv hrep]; simp [maxDeg, Fin.univ_succ]
  simp only [ht, xrepD, Point.xRep_zero]
  simpa using this

/-- `ht (-A) = ht A`. -/
theorem ht_neg (A : (twist a b).toAffine.Point) : ht a b (-A) = ht a b A := by
  simp [ht, xrepD, Point.xRep_neg]

variable [(twist a b).IsElliptic] [Fintype F]

omit [Fintype F] in
/-- `ht P₀ = 1`. -/
theorem ht_P0 : ht a b (P0 a b) = 1 := by
  have h := projHeight_smul (dT a b) (dT_ne_zero a b) ![(RatFunc.X : RatFunc F) ^ 1, 1]
  rw [projHeight_X_pow_one] at h
  rw [← h]
  unfold ht
  congr 1
  ext i
  fin_cases i <;> simp [xrepD, P0, Point.xRep_some, mul_comm]

/-- For `q = #F` odd, `ht Ψ = q`. -/
theorem ht_Psi (hq : Odd (Fintype.card F)) : ht a b (Psi a b hq) = Fintype.card F := by
  have h := projHeight_smul (dT a b) (dT_ne_zero a b)
    ![(RatFunc.X : RatFunc F) ^ Fintype.card F, 1]
  rw [projHeight_X_pow_one] at h
  rw [← h]
  unfold ht
  congr 1
  ext i
  fin_cases i <;> simp [xrepD, Psi, Point.xRep_some, mul_comm]

end RamanujanPetersson.Hasse
