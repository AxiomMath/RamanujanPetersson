module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.FieldTheory.Separable.OfRootCount

/-!
# Roots of `Φ_m - x₀ ΨSq_m`: the `x`-coordinates of `[m]⁻¹(R₀)`

For an elliptic curve `W` over a field `K`, `m` invertible in `K`, and a point `R₀ = (x₀, y₀)` with
`2 R₀ ≠ 0`: the roots in `K` of `g = Φ_m - x₀ ΨSq_m` are exactly the abscissae of the `K`-points
`P` with `m P = R₀`, `x` is injective on those points, and `g` is separable of degree `m²`.

## Main results

* `eval_Φ_sub_eq_zero_iff`: the roots of `g` in `K` are the abscissae of the `K`-points `P` with
  `m P = R₀`.
* `eq_of_xCoord_eq`: `x` is injective on `[m]⁻¹(R₀)`.
* `natDegree_Φ_sub`: `g` has degree `m²`.
* `separable_Φ_sub`: `g` is separable.
* `Φ_sub_dvd`: `Φ_m - x₀ ΨSq_m ∣ Φ_{ℓm} - x₁ ΨSq_{ℓm}` when `ℓ R₀ = (x₁, y₁)`.
-/

@[expose] public noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RamanujanPeterssonGeneral

section Aux

variable {F : Type*} [Field F] [DecidableEq F] (V : WeierstrassCurve F)

/-- At a nonsingular point `P = (x, y)`, `ΨSq_n(x) = 0` iff `n • P = 0`. -/
theorem eval_ΨSq_eq_zero_iff_nsmul {x y : F} (hns : V.toAffine.Nonsingular x y) (n : ℕ) :
    (V.ΨSq (n : ℤ)).eval x = 0 ↔ n • (Point.some x y hns : V.toAffine.Point) = 0 := by
  rw [eval_ΨSq_eq_zero_iff_zsmul_eq_zero V hns (n : ℤ)]
  exact zsmul_fromAffine_eq_zero_iff

/-- If `n • (x, y) = (x', y')` for nonsingular points, then `x' · ΨSq_n(x) = Φ_n(x)`. -/
theorem mul_eval_ΨSq_eq_eval_Φ_nsmul {x y x' y' : F} (hns : V.toAffine.Nonsingular x y)
    (hns' : V.toAffine.Nonsingular x' y') (n : ℕ)
    (h : n • (Point.some x y hns : V.toAffine.Point) = Point.some x' y' hns') :
    x' * (V.ΨSq (n : ℤ)).eval x = (V.Φ (n : ℤ)).eval x :=
  V.mul_eval_ΨSq_eq_eval_Φ_of_zsmul hns hns' (by rw [natCast_zsmul]; exact h)

/-- If `m • (x, y) = (x₀, y₀)` for nonsingular points, then `x` is a root of `Φ_m - x₀ ΨSq_m`. -/
theorem eval_Φ_sub_eq_zero_of_nsmul {x y x₀ y₀ : F} (hns : V.toAffine.Nonsingular x y)
    (h₀ : V.toAffine.Nonsingular x₀ y₀) (m : ℕ)
    (h : m • (Point.some x y hns : V.toAffine.Point) = Point.some x₀ y₀ h₀) :
    (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).eval x = 0 := by
  rw [eval_sub, eval_mul, eval_C, ← mul_eval_ΨSq_eq_eval_Φ_nsmul V hns h₀ m h, sub_self]

/-- On an elliptic curve, if `R₀ = (x₀, y₀)` has `2 • R₀ ≠ 0`, then two points `P₁`, `P₂` with
`m • Pᵢ = R₀` and the same `x`-coordinate are equal. -/
theorem eq_of_nsmul_eq_of_xCoord_eq [V.IsElliptic] {m : ℕ} {x₀ y₀ : F}
    (h₀ : V.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : V.toAffine.Point) ≠ 0)
    {P₁ P₂ : V.toAffine.Point} (h₁ : m • P₁ = Point.some x₀ y₀ h₀) (h₂ : m • P₂ = Point.some x₀ y₀ h₀)
    (hx : Point.xCoord P₁ = Point.xCoord P₂) : P₁ = P₂ := by
  have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at h₁
  have hP₂ : P₂ ≠ 0 := by rintro rfl; simp at h₂
  rcases Point.eq_or_eq_neg_of_xCoord_eq hP₁ hP₂ hx with h | h
  · exact h
  · exfalso
    rw [h, smul_neg, h₂] at h₁
    apply h2
    rw [two_nsmul]
    nth_rewrite 2 [← h₁]
    exact add_neg_cancel _

/-- Over an algebraically closed field every root of `Φ_m - x₀ ΨSq_m` is the abscissa of a point
`P` with `m P = R₀`. -/
theorem exists_point_of_root [IsAlgClosed F] [V.IsElliptic] {m : ℕ} {x₀ y₀ : F}
    (h₀ : V.toAffine.Nonsingular x₀ y₀) (x : F)
    (hx : (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).eval x = 0) :
    ∃ (y : F) (h : V.toAffine.Nonsingular x y), m • Point.some x y h = Point.some x₀ y₀ h₀ := by
  obtain ⟨y, hy⟩ := V.toAffine.exists_point_on_curve x
  have hΔ : V.Δ ≠ 0 := V.coe_Δ' ▸ V.Δ'.ne_zero
  have hns : V.toAffine.Nonsingular x y := (V.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hy
  have hψ : (V.ΨSq (m : ℤ)).eval x ≠ 0 := by
    intro h0
    rw [eval_sub, eval_mul, eval_C, h0, mul_zero, sub_zero] at hx
    obtain ⟨u, w, huw⟩ := V.isCoprime_Φ_ΨSq (m : ℤ) hΔ
    have := congrArg (eval x) huw
    rw [eval_add, eval_mul, eval_mul, eval_one, hx, h0] at this
    simp at this
  have hne : m • (Point.some x y hns : V.toAffine.Point) ≠ 0 := fun h0 =>
    hψ ((eval_ΨSq_eq_zero_iff_nsmul V hns m).mpr h0)
  obtain ⟨x', y', hns', hP⟩ : ∃ x' y' hns', m • (Point.some x y hns : V.toAffine.Point) =
      Point.some x' y' hns' := by
    rcases h : m • (Point.some x y hns : V.toAffine.Point) with _ | ⟨x', y', hns'⟩
    · exact absurd h hne
    · exact ⟨x', y', hns', rfl⟩
  have hx' : x' = x₀ := by
    have := mul_eval_ΨSq_eq_eval_Φ_nsmul V hns hns' m hP
    rw [eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    rw [hx] at this
    exact mul_right_cancel₀ hψ this
  subst hx'
  rcases Point.eq_or_eq_neg_of_xCoord_eq (P := m • (Point.some x y hns : V.toAffine.Point))
      (Q := Point.some x' y₀ h₀) hne (by simp) (by rw [hP]; simp [Point.xCoord_some]) with h | h
  · exact ⟨y, hns, h⟩
  · refine ⟨V.toAffine.negY x y, (Affine.nonsingular_neg x y).mpr hns, ?_⟩
    rw [← Point.neg_some hns, smul_neg, h, neg_neg]

/-- For `m ≠ 0`, `Φ_m - c ΨSq_m` has degree `m²`. -/
theorem natDegree_Φ_sub' [Nontrivial F] {m : ℕ} (hm : m ≠ 0) (c : F) :
    (V.Φ (m : ℤ) - C c * V.ΨSq (m : ℤ)).natDegree = m ^ 2 := by
  have h1 : (V.Φ (m : ℤ)).natDegree = m ^ 2 := by
    rw [natDegree_Φ]; simp
  have h2 : (C c * V.ΨSq (m : ℤ)).natDegree < m ^ 2 :=
    (natDegree_C_mul_le _ _).trans_lt <| (V.natDegree_ΨSq_le _).trans_lt <| by
      have : 0 < m ^ 2 := by positivity
      simp only [Int.natAbs_natCast]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [h1]), h1]

/-- Over an algebraically closed field, if `m ≠ 0` in the field and `2 • (x₀, y₀) ≠ 0`, then
`Φ_m - x₀ ΨSq_m` has at least `m²` distinct roots. -/
theorem card_roots_Φ_sub_alg [IsAlgClosed F] [V.IsElliptic] {m : ℕ} (hm : (m : F) ≠ 0) {x₀ y₀ : F}
    (h₀ : V.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : V.toAffine.Point) ≠ 0) :
    m ^ 2 ≤ (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).roots.toFinset.card := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmon := V.monic_Φ_sub_C_mul_ΨSq (m : ℤ) x₀
  have hg0 := hmon.ne_zero
  have hdeg := natDegree_Φ_sub' V hm0 x₀
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : V.toAffine.Point, m • P₀ = Point.some x₀ y₀ h₀ := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ))
      (by rw [degree_eq_natDegree hg0, hdeg]; exact_mod_cast (by positivity : m ^ 2 ≠ 0))
    obtain ⟨y, hy, h⟩ := exists_point_of_root V h₀ x (by simpa using hx)
    exact ⟨_, h⟩
  have hcard : Nat.card {P : V.toAffine.Point // m • P = Point.some x₀ y₀ h₀} = m ^ 2 := by
    have := V.toAffine.natCard_setOf_zsmul_eq_zero (n := (m : ℤ)) (by simpa using hm)
    rw [Int.natAbs_natCast] at this
    rw [← this]
    refine Nat.card_congr ((Equiv.subRight P₀).subtypeEquiv fun P => ?_)
    simp only [Equiv.subRight_apply, Set.mem_ofPred_eq, natCast_zsmul, smul_sub, sub_eq_zero, hP₀]
  rw [← hcard]
  have hfin : Finite {P : V.toAffine.Point // m • P = Point.some x₀ y₀ h₀} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hroot : ∀ P : {P : V.toAffine.Point // m • P = Point.some x₀ y₀ h₀},
      Point.xCoord P.1 ∈ (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).roots.toFinset := by
    rintro ⟨P, hP⟩
    show Point.xCoord P ∈ _
    rcases P with _ | ⟨x, y, h⟩
    · exfalso
      have h0 : m • (0 : V.toAffine.Point) = Point.some x₀ y₀ h₀ := hP
      rw [smul_zero] at h0
      exact Point.some_ne_zero h₀ h0.symm
    · rw [Point.xCoord_some, Multiset.mem_toFinset, mem_roots hg0, IsRoot.def]
      exact eval_Φ_sub_eq_zero_of_nsmul V h h₀ m hP
  have hinj : Function.Injective fun P : {P : V.toAffine.Point // m • P = Point.some x₀ y₀ h₀} =>
      (⟨Point.xCoord P.1, hroot P⟩ :
        ↥(V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).roots.toFinset) := by
    intro P Q hPQ
    exact Subtype.ext (eq_of_nsmul_eq_of_xCoord_eq V h₀ h2 P.2 Q.2 (congrArg Subtype.val hPQ))
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := ↥(V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).roots.toFinset),
    Fintype.card_coe] at this

/-- Over an algebraically closed field, if `m ≠ 0` in the field and `2 • (x₀, y₀) ≠ 0`, then
`Φ_m - x₀ ΨSq_m` is separable. -/
theorem separable_Φ_sub_alg [IsAlgClosed F] [V.IsElliptic] {m : ℕ} (hm : (m : F) ≠ 0) {x₀ y₀ : F}
    (h₀ : V.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : V.toAffine.Point) ≠ 0) :
    (V.Φ (m : ℤ) - C x₀ * V.ΨSq (m : ℤ)).Separable := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  apply Polynomial.separable_of_natDegree_le_card_roots
    ((V.monic_Φ_sub_C_mul_ΨSq (m : ℤ) x₀).ne_zero)
  rw [natDegree_Φ_sub' _ hm0]
  exact card_roots_Φ_sub_alg V hm h₀ h2

end Aux

/-- Mapping points along a field embedding commutes with `n • ·`. -/
theorem mapAlong_nsmul {K Ω : Type} [Field K] [Field Ω] [DecidableEq K] [DecidableEq Ω]
    {W : WeierstrassCurve K} (f : K →+* Ω) (n : ℕ) (P : W.toAffine.Point) :
    Point.mapAlong f f.injective (n • P) = n • Point.mapAlong f f.injective P := by
  rw [← natCast_zsmul, Point.mapAlong_zsmul, natCast_zsmul]

variable {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- Let `Ω / K` be normal and algebraic, `R₀ = (x₀, y₀)` a point with coordinates in `K` and
`2 • R₀ ≠ 0`, and `(x, z)` a point over `Ω` with `x ∈ K` and `m • (x, z) = R₀`. Then `z ∈ K`. -/
theorem y_mem_range {Ω : Type} [Field Ω] [DecidableEq Ω] [Algebra K Ω] [Normal K Ω]
    [Algebra.IsAlgebraic K Ω] {m : ℕ} {x₀ y₀ : K}
    (h₀ : (W.baseChange Ω).toAffine.Nonsingular (algebraMap K Ω x₀) (algebraMap K Ω y₀))
    (h2 : 2 • (Point.some _ _ h₀ : (W.baseChange Ω).toAffine.Point) ≠ 0)
    {x : K} {z : Ω} (hz : (W.baseChange Ω).toAffine.Nonsingular (algebraMap K Ω x) z)
    (h : m • (Point.some _ _ hz : (W.baseChange Ω).toAffine.Point) = Point.some _ _ h₀) :
    z ∈ Set.range (algebraMap K Ω) := by
  by_contra hnr
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  let q : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hq : ∀ w : Ω, (W.baseChange Ω).toAffine.Equation (algebraMap K Ω x) w → aeval w q = 0 := by
    intro w hw
    rw [Affine.equation_iff] at hw
    simp only [q, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at hw
    simp only [q, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_add, map_mul, map_pow]
    linear_combination hw
  have hqm : q.Monic := by unfold q; monicity!
  have hqd : q.natDegree = 2 := by unfold q; compute_degree!
  have hq0 : q ≠ 0 := hqm.ne_zero
  let z' := (W.baseChange Ω).toAffine.negY (algebraMap K Ω x) z
  have hz' : (W.baseChange Ω).toAffine.Nonsingular (algebraMap K Ω x) z' :=
    (Affine.nonsingular_neg _ _).mpr hz
  have hqz := hq z hz.left
  have hqz' := hq z' hz'.left
  have hdvd : minpoly K z ∣ q := minpoly.dvd K z hqz
  have h1 : (minpoly K z).natDegree ≠ 1 := fun h1 =>
    hnr (RingHom.mem_range.mp (minpoly.natDegree_eq_one_iff.mp h1))
  have hpos := minpoly.natDegree_pos hint
  have hle : (minpoly K z).natDegree ≤ 2 := hqd ▸ Polynomial.natDegree_le_of_dvd hdvd hq0
  have heq : minpoly K z = q :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd (by omega)).symm
  have hmz' : minpoly K z = minpoly K z' :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) (by rw [heq]; exact hqz')
      (minpoly.monic hint)
  obtain ⟨σ, hσ⟩ := MulAction.mem_orbit_iff.mp ((Normal.minpoly_eq_iff_mem_orbit (F := K) (E := Ω)).mp hmz')
  rw [AlgEquiv.smul_def] at hσ
  apply h2
  have hP'' : (Point.some _ _ hz' : (W.baseChange Ω).toAffine.Point) = -Point.some _ _ hz :=
    (Point.neg_some hz).symm
  have hmap : Point.map (W' := W) σ.toAlgHom (Point.some _ _ hz' : (W.baseChange Ω).toAffine.Point) =
      Point.some _ _ hz := by
    rw [Point.map_some]
    simp only [Point.some.injEq]
    exact ⟨σ.commutes x, hσ⟩
  have hR : Point.map (W' := W) σ.toAlgHom (Point.some _ _ h₀ : (W.baseChange Ω).toAffine.Point) =
      Point.some _ _ h₀ := by
    rw [Point.map_some]
    simp only [Point.some.injEq]
    exact ⟨σ.commutes x₀, σ.commutes y₀⟩
  have key : (Point.some _ _ h₀ : (W.baseChange Ω).toAffine.Point) =
      -Point.some _ _ h₀ := by
    have := congrArg (Point.map (W' := W) σ.toAlgHom) (show m • (Point.some _ _ hz' : (W.baseChange Ω).toAffine.Point) = -Point.some _ _ h₀ by
      rw [hP'', smul_neg, h])
    rwa [map_nsmul, hmap, h, map_neg, hR] at this
  rw [two_nsmul]
  nth_rewrite 2 [key]
  exact add_neg_cancel _

/-- If `m ≠ 0` in `K` and `R₀ = (x₀, y₀)` has `2 • R₀ ≠ 0`, then `x ∈ K` is a root of
`Φ_m - x₀ ΨSq_m` iff it is the abscissa of a `K`-point `P` with `m • P = R₀`. -/
theorem eval_Φ_sub_eq_zero_iff {m : ℕ} (hm : (m : K) ≠ 0) {x₀ y₀ : K}
    (h₀ : W.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0)
    (x : K) :
    (W.Φ (m : ℤ) - C x₀ * W.ΨSq (m : ℤ)).eval x = 0 ↔
      ∃ (y : K) (h : W.toAffine.Nonsingular x y), m • Point.some x y h = Point.some x₀ y₀ h₀ := by
  classical
  constructor
  swap
  · rintro ⟨y, hy, h⟩
    exact eval_Φ_sub_eq_zero_of_nsmul W hy h₀ m h
  intro hx
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  have hmap : ∀ (n : ℕ) (c : K), (W.Φ (n : ℤ) - C c * W.ΨSq (n : ℤ)).map ι =
      (W.map ι).Φ (n : ℤ) - C (ι c) * (W.map ι).ΨSq (n : ℤ) := fun n c => by
    rw [WeierstrassCurve.map_Φ, WeierstrassCurve.map_ΨSq, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C]
  have h₀' : (W.map ι).toAffine.Nonsingular (ι x₀) (ι y₀) :=
    (Affine.map_nonsingular W.toAffine ι.injective x₀ y₀).mpr h₀
  have h2' : 2 • (Point.some (ι x₀) (ι y₀) h₀' : (W.map ι).toAffine.Point) ≠ 0 := by
    intro h
    apply h2
    apply Point.mapAlong_injective ι ι.injective
    rw [mapAlong_nsmul, Point.mapAlong_some, Point.mapAlong_zero]
    exact h
  have hxΩ : ((W.map ι).Φ (m : ℤ) - C (ι x₀) * (W.map ι).ΨSq (m : ℤ)).eval (ι x) = 0 := by
    rw [← hmap, eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  obtain ⟨z, hz, hP⟩ := exists_point_of_root (W.map ι) h₀' (ι x) hxΩ
  obtain ⟨y, rfl⟩ := y_mem_range W (Ω := Ω) h₀' h2' hz hP
  have hy : W.toAffine.Nonsingular x y := (Affine.map_nonsingular W.toAffine ι.injective x y).mp hz
  refine ⟨y, hy, ?_⟩
  apply Point.mapAlong_injective ι ι.injective
  rw [mapAlong_nsmul, Point.mapAlong_some, Point.mapAlong_some]
  exact hP

/-- If `2 • R₀ ≠ 0`, then `x` is injective on `[m]⁻¹(R₀)`. -/
theorem eq_of_xCoord_eq {m : ℕ} {x₀ y₀ : K}
    (h₀ : W.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0)
    {P₁ P₂ : W.toAffine.Point} (h₁ : m • P₁ = Point.some x₀ y₀ h₀) (h₂ : m • P₂ = Point.some x₀ y₀ h₀)
    (hx : Point.xCoord P₁ = Point.xCoord P₂) : P₁ = P₂ :=
  eq_of_nsmul_eq_of_xCoord_eq W h₀ h2 h₁ h₂ hx

/-- For `m ≠ 0`, `Φ_m - c ΨSq_m` has degree `m²`. -/
theorem natDegree_Φ_sub {m : ℕ} (hm : m ≠ 0) (c : K) :
    (W.Φ (m : ℤ) - C c * W.ΨSq (m : ℤ)).natDegree = m ^ 2 := by
  have h1 : (W.Φ (m : ℤ)).natDegree = m ^ 2 := by
    rw [natDegree_Φ]; simp
  have h2 : (C c * W.ΨSq (m : ℤ)).natDegree < m ^ 2 :=
    (natDegree_C_mul_le _ _).trans_lt <| (W.natDegree_ΨSq_le _).trans_lt <| by
      have : 0 < m ^ 2 := by positivity
      simp only [Int.natAbs_natCast]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [h1]), h1]

/-- If `m ≠ 0` in `K` and `R₀ = (x₀, y₀)` has `2 • R₀ ≠ 0`, then `Φ_m - x₀ ΨSq_m` is separable. -/
theorem separable_Φ_sub {m : ℕ} (hm : (m : K) ≠ 0) {x₀ y₀ : K}
    (h₀ : W.toAffine.Nonsingular x₀ y₀) (h2 : 2 • (Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0) :
    (W.Φ (m : ℤ) - C x₀ * W.ΨSq (m : ℤ)).Separable := by
  classical
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [← Polynomial.separable_map ι]
  have hmap : (W.Φ (m : ℤ) - C x₀ * W.ΨSq (m : ℤ)).map ι =
      (W.map ι).Φ (m : ℤ) - C (ι x₀) * (W.map ι).ΨSq (m : ℤ) := by
    rw [WeierstrassCurve.map_Φ, WeierstrassCurve.map_ΨSq, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C]
  rw [hmap]
  have hmΩ : (m : Ω) ≠ 0 := by simpa using (map_ne_zero_iff ι ι.injective).mpr hm
  have h₀' : (W.map ι).toAffine.Nonsingular (ι x₀) (ι y₀) :=
    (Affine.map_nonsingular W.toAffine ι.injective x₀ y₀).mpr h₀
  have h2' : 2 • (Point.some (ι x₀) (ι y₀) h₀' : (W.map ι).toAffine.Point) ≠ 0 := by
    intro h
    apply h2
    apply Point.mapAlong_injective ι ι.injective
    have : Point.mapAlong ι ι.injective (2 • (Point.some x₀ y₀ h₀ : W.toAffine.Point)) = 0 := by
      rw [← natCast_zsmul, Point.mapAlong_zsmul, natCast_zsmul]
      simpa using h
    simpa using this
  apply Polynomial.separable_of_natDegree_le_card_roots ((W.map ι).monic_Φ_sub_C_mul_ΨSq (m : ℤ) (ι x₀)).ne_zero
  rw [natDegree_Φ_sub' _ hm0]
  exact card_roots_Φ_sub_alg (W.map ι) hmΩ h₀' h2'

/-- Let `R₀ = (x₀, y₀)` and `R₁ = (x₁, y₁)` with `2 • R₀ ≠ 0`, `2 • R₁ ≠ 0` and `ℓ • R₀ = R₁`, and
let `ℓ m ≠ 0` in `K`. Then `Φ_m - x₀ ΨSq_m` divides `Φ_{ℓm} - x₁ ΨSq_{ℓm}`. -/
theorem Φ_sub_dvd {m ℓ : ℕ} (hM : ((ℓ * m : ℕ) : K) ≠ 0) {x₀ y₀ x₁ y₁ : K}
    (h₀ : W.toAffine.Nonsingular x₀ y₀) (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h2 : 2 • (Point.some x₀ y₀ h₀ : W.toAffine.Point) ≠ 0)
    (h2' : 2 • (Point.some x₁ y₁ h₁ : W.toAffine.Point) ≠ 0)
    (hℓ : ℓ • (Point.some x₀ y₀ h₀ : W.toAffine.Point) = Point.some x₁ y₁ h₁) :
    (W.Φ (m : ℤ) - C x₀ * W.ΨSq (m : ℤ)) ∣ (W.Φ ((ℓ * m : ℕ) : ℤ) - C x₁ * W.ΨSq ((ℓ * m : ℕ) : ℤ)) := by
  classical
  let Ω := AlgebraicClosure K
  let ι : K →+* Ω := algebraMap K Ω
  have hm : (m : K) ≠ 0 := fun h => hM (by rw [Nat.cast_mul, h, mul_zero])
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hM0 : ℓ * m ≠ 0 := by rintro h; apply hM; rw [h]; simp
  rw [← Polynomial.map_dvd_map ι ι.injective (((W.monic_Φ_sub_C_mul_ΨSq (m : ℤ) x₀)))]
  have hmap : ∀ (n : ℕ) (c : K), (W.Φ (n : ℤ) - C c * W.ΨSq (n : ℤ)).map ι =
      (W.map ι).Φ (n : ℤ) - C (ι c) * (W.map ι).ΨSq (n : ℤ) := fun n c => by
    rw [WeierstrassCurve.map_Φ, WeierstrassCurve.map_ΨSq, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C]
  rw [hmap, hmap]
  have hmΩ : (m : Ω) ≠ 0 := by simpa using (map_ne_zero_iff ι ι.injective).mpr hm
  have h₀' : (W.map ι).toAffine.Nonsingular (ι x₀) (ι y₀) :=
    (Affine.map_nonsingular W.toAffine ι.injective x₀ y₀).mpr h₀
  have h₁' : (W.map ι).toAffine.Nonsingular (ι x₁) (ι y₁) :=
    (Affine.map_nonsingular W.toAffine ι.injective x₁ y₁).mpr h₁
  have h2' : 2 • (Point.some (ι x₀) (ι y₀) h₀' : (W.map ι).toAffine.Point) ≠ 0 := by
    intro h
    apply h2
    apply Point.mapAlong_injective ι ι.injective
    rw [mapAlong_nsmul, Point.mapAlong_some, Point.mapAlong_zero]
    exact h
  have hsep := separable_Φ_sub_alg (W.map ι) hmΩ h₀' h2'
  have hg0 := ((W.map ι).monic_Φ_sub_C_mul_ΨSq (m : ℤ) (ι x₀)).ne_zero
  have hG0 := ((W.map ι).monic_Φ_sub_C_mul_ΨSq ((ℓ * m : ℕ) : ℤ) (ι x₁)).ne_zero
  rw [IsAlgClosed.dvd_iff_roots_le_roots hg0 hG0, Multiset.le_iff_subset (Polynomial.nodup_roots hsep)]
  intro x hx
  rw [mem_roots hg0, IsRoot.def] at hx
  rw [mem_roots hG0, IsRoot.def]
  obtain ⟨y, hy, hP⟩ := exists_point_of_root (W.map ι) h₀' x hx
  refine eval_Φ_sub_eq_zero_of_nsmul (W.map ι) hy h₁' (ℓ * m) ?_
  rw [mul_smul, hP]
  have := congrArg (Point.mapAlong ι ι.injective) hℓ
  rw [mapAlong_nsmul, Point.mapAlong_some, Point.mapAlong_some] at this
  exact this

end RamanujanPeterssonGeneral
