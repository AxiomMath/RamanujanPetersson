module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndPhi
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# The `2`-torsion of `y² = x³ + A x + B`

In characteristic `≠ 2`, the nonzero `2`-torsion points of `y² = x³ + Ax + B` are the points
`(x, 0)` with `x³ + Ax + B = 0`. If `2ω = ±φ + 1` in `End(V)`, where `φ` acts on points by
`(x, y) ↦ (xᵖ, yᵖ)`, then `φ` fixes the `2`-torsion, so `x³ + ax + b` splits over `F_p`.

## Main results

* `shortW_two_torsion`: a `2`-torsion point is `0` or `(x, 0)` with `x³ + Ax + B = 0`.
* `exists_eq_of_pow_eq`: `xᵖ = x` implies `x ∈ F_p`.
* `exists_split_of_half`: if `(1 ± φ)/2` is an endomorphism, `x³ + ax + b` splits over `F_p`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open WeierstrassCurve WeierstrassCurve.Affine

section TwoTorsion

variable {K : Type*} [Field K] [DecidableEq K] {A B : K} {W : WeierstrassCurve K}

omit [DecidableEq K] in
/-- The `Y`-derivative of the equation of `W = shortW A B` at `(x, y)` is `2y`. -/
lemma shortW_psi2 (hW : W = shortW A B) (x y : K) :
    W.toAffine.polynomialY.evalEval x y = 2 * y := by
  subst hW
  simp [shortW, evalEval_polynomialY]

omit [DecidableEq K] in
/-- `(x, y)` lies on `W = shortW A B` iff `y² = x³ + Ax + B`. -/
lemma shortW_equation_iff (hW : W = shortW A B) (x y : K) :
    W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  subst hW
  simp [equation_iff, shortW]

omit [DecidableEq K] in
/-- If `4A³ + 27B² ≠ 0` and `x³ + Ax + B = 0`, then `(x, 0)` is a nonsingular point of
`W = shortW A B`. -/
lemma shortW_nonsingular_of_root (hW : W = shortW A B) (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {x : K} (hx : x ^ 3 + A * x + B = 0) : W.toAffine.Nonsingular x 0 := by
  have hW' := hW
  subst hW
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp [shortW]; linear_combination -hx, ?_⟩
  left
  simp only [shortW]
  intro h
  apply hd
  have h3 : 3 * x ^ 2 + A = 0 := by simp at h; linear_combination -h
  have hA : A = -3 * x ^ 2 := by linear_combination h3
  have hB : B = 2 * x ^ 3 := by linear_combination hx - x * h3
  rw [hA, hB]; ring

/-- `(x, 0) + (x, 0) = 0` on `W = shortW A B`. -/
lemma shortW_some_add_self (hW : W = shortW A B) {x : K} (h : W.toAffine.Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 := by
  rw [Point.some_add_self_eq_zero_iff, shortW_psi2 hW]; simp

/-- If `2 ≠ 0`, a point `P` of `W = shortW A B` with `P + P = 0` is `0` or `(x, 0)` with
`x³ + Ax + B = 0`. -/
lemma shortW_two_torsion (h2 : (2 : K) ≠ 0) (hW : W = shortW A B) {P : W.toAffine.Point}
    (hP : P + P = 0) :
    P = 0 ∨ ∃ (x : K) (h : W.toAffine.Nonsingular x 0), x ^ 3 + A * x + B = 0 ∧
      P = Point.some x 0 h := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  right
  have hψ := (Point.some_add_self_eq_zero_iff h).1 hP
  rw [shortW_psi2 hW] at hψ
  have hy : y = 0 := by
    rcases mul_eq_zero.1 hψ with h | h
    · exact absurd h h2
    · exact h
  subst hy
  have := (shortW_equation_iff hW x 0).1 h.1
  exact ⟨x, h, by linear_combination -this, rfl⟩

end TwoTorsion

section Roots

open Polynomial

/-- An element of a field `K` with `x ^ p = x` is in the image of `ZMod p`. -/
lemma exists_eq_of_pow_eq (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] (κ : ZMod p →+* K) {x : K}
    (hx : x ^ p = x) : ∃ c : ZMod p, κ c = x := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp1
  have hdeg : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp1
  set S : Finset K := (X ^ p - X : K[X]).roots.toFinset with hS
  have hSc : S.card ≤ p := by
    calc S.card ≤ Multiset.card (X ^ p - X : K[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : K[X]).natDegree := card_roots' _
      _ = p := hdeg
  set T : Finset K := Finset.univ.image κ with hT
  have hTc : T.card = p := by
    rw [hT, Finset.card_image_of_injective _ κ.injective, Finset.card_univ, ZMod.card]
  have hTS : T ⊆ S := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hS, Multiset.mem_toFinset, mem_roots hq]
    simp [IsRoot.def, ← map_pow, ZMod.pow_card]
  have := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hxS : x ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hq]
    simp [IsRoot.def, hx]
  rw [← this] at hxS
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hxS
  exact ⟨c, hc⟩

/-- Over an algebraically closed field of characteristic `≠ 2`, `x³ + A x + B` has three roots
summing to `0`: `x³ + Ax + B = (x - r₁)(x - r₂)(x - r₃)`. -/
lemma exists_three_roots {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (A B : K) :
    ∃ r₁ r₂ r₃ : K, ∀ x : K, x ^ 3 + A * x + B = (x - r₁) * (x - r₂) * (x - r₃) := by
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root (X ^ 3 + C A * X + C B : K[X]) (by
    have : (X ^ 3 + C A * X + C B : K[X]).degree = 3 := by compute_degree!
    rw [this]; norm_num)
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hr₁
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 * r₁ ^ 2 - 4 * A)
  refine ⟨r₁, (-r₁ + s) / 2, (-r₁ - s) / 2, fun x => ?_⟩
  field_simp
  have hB : B = -(r₁ ^ 3 + A * r₁) := by linear_combination hr₁
  subst hB
  linear_combination (-(x - r₁)) * hs

end Roots

section Fix

universe u

open TauCeti.Isogeny

/-- If `2ω = εφ + 1` in `End(V)` with `ε = ±1`, then `φ` fixes every point `Q` of `V` over `K` with
`Q + Q = 0`. -/
lemma pointMap_fix_of_half {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    [DecidableEq K] {V : WeierstrassCurve F} [V.IsElliptic]
    [(V.toAffine.map (algebraMap F K)).IsElliptic] (φ ω : Hom V.toAffine V.toAffine) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hω : 2 * ω = (ε : Hom V.toAffine V.toAffine) * φ + 1)
    (Q : (V.toAffine.map (algebraMap F K)).Point) (hQ : Q + Q = 0) :
    (φ.map (algebraMap F K)).pointMap Q = Q := by
  have h := congrArg (Hom.mapRingHom (algebraMap F K)) hω
  simp only [map_mul, map_add, map_one, map_intCast, map_ofNat, Hom.mapRingHom_apply] at h
  have h0 : ((2 : Hom (V.toAffine.map (algebraMap F K)) (V.toAffine.map (algebraMap F K))) *
      ω.map (algebraMap F K)).pointMap Q = 0 := by
    rw [two_mul, Hom.add_pointMap, ← Hom.pointMap_add, hQ, Hom.pointMap_zero]
  rw [h] at h0
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at h0
    rw [Hom.add_pointMap, Hom.one_def, Hom.id_pointMap] at h0
    exact (eq_neg_of_add_eq_zero_left h0).trans (neg_eq_of_add_eq_zero_left hQ)
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h0
    rw [Hom.add_pointMap, Hom.one_def, Hom.id_pointMap, Hom.neg_pointMap] at h0
    exact neg_add_eq_zero.1 h0

/-- `2 ≠ 0` in `ZMod p` for `p ≥ 5`. -/
lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-- If `(1 ± φ)/2` is an endomorphism then `x³ + a x + b` splits over `F_p`: here
`V = shortW (ι a) (ι b)` with `4a³ + 27b² ≠ 0`, `φ` acts on the points of `V` over an algebraically
closed `K` by `(x, y) ↦ (xᵖ, yᵖ)`, and `2ω = εφ + 1` with `ε = ±1`. -/
theorem exists_split_of_half (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {F : Type u} [Field F]
    (ι : ZMod p →+* F) (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (V : WeierstrassCurve F) (hV : V = shortW (ι a) (ι b)) [V.IsElliptic]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    [(V.toAffine.map (algebraMap F K)).IsElliptic]
    (φ ω : Hom V.toAffine V.toAffine)
    (hφ : ∀ (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h')
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hω : 2 * ω = (ε : Hom V.toAffine V.toAffine) * φ + 1) :
    ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
      X ^ 3 + a * X + b = (X - e₁) * (X - e₂) * (X - e₃) := by
  set κ : ZMod p →+* K := (algebraMap F K).comp ι with hκ
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply two_ne_zero_zmod p hp5
    apply κ.injective
    rw [map_ofNat, map_zero]
    exact h
  have hVK : V.toAffine.map (algebraMap F K) = shortW (κ a) (κ b) := by
    change V.map (algebraMap F K) = _
    rw [hV, shortW_map]; rfl
  have hd : 4 * (κ a) ^ 3 + 27 * (κ b) ^ 2 ≠ 0 := by
    intro h; apply hab; apply κ.injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h
  obtain ⟨r₁, r₂, r₃, hr⟩ := exists_three_roots h2 (κ a) (κ b)
  have hroot : ∀ r : K, r ^ 3 + κ a * r + κ b = 0 → ∃ c : ZMod p, κ c = r := by
    intro r hr0
    have hns := shortW_nonsingular_of_root hVK hd hr0
    have hQ := shortW_some_add_self hVK hns
    have hfix := pointMap_fix_of_half K φ ω ε hε hω _ hQ
    obtain ⟨h', he⟩ := hφ r 0 hns
    rw [he] at hfix
    exact exists_eq_of_pow_eq p κ (Point.some.inj hfix).1
  obtain ⟨c₁, hc₁⟩ := hroot r₁ (by rw [hr r₁]; ring)
  obtain ⟨c₂, hc₂⟩ := hroot r₂ (by rw [hr r₂]; ring)
  obtain ⟨c₃, hc₃⟩ := hroot r₃ (by rw [hr r₃]; ring)
  refine ⟨c₁, c₂, c₃, fun X => κ.injective ?_⟩
  simp only [map_add, map_mul, map_pow, map_sub, hc₁, hc₂, hc₃]
  exact hr (κ X)

end Fix

end RamanujanPetersson
