module

public import Mathlib

/-!
# Normalizing bivariate polynomials over a valuation ring

Let `W` be a Weierstrass curve over a field `k`, and `O` a valuation subring of a field `K`.

## Main results

* `WeierstrassCurve.Affine.evalEval_modByMonic_polynomial`,
  `WeierstrassCurve.Affine.natDegree_modByMonic_polynomial_le`: modulo the Weierstrass polynomial
  (monic of degree `2` in `Y`), every `F ∈ k[X][Y]` agrees on the curve with a polynomial of
  `Y`-degree `≤ 1`.
* `WeierstrassCurve.Affine.norm_ne_zero`: for `a, b ∈ k[X]` not both zero, the norm
  `a² - a b (a₁X + a₃) - b² (X³ + a₂X² + a₄X + a₆)` of `a + b Y` is nonzero.
* `WeierstrassCurve.Affine.finite_setOf_evalEval_eq_zero`: a nonzero `p = a(X) + b(X) Y` vanishes
  at only finitely many `x`-coordinates of points of `W`.
* `ValuationSubring.exists_integral_scaling`: a finite family of polynomials in `K[X][Y]`, not all
  zero, can be scaled by a nonzero constant into `O[X][Y]` so that the reduction of some member
  modulo the maximal ideal of `O` is nonzero.
-/

@[expose] public noncomputable section

open Polynomial

open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine

variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

/-- Reduction modulo the Weierstrass polynomial does not change values on the curve. -/
theorem evalEval_modByMonic_polynomial (F : k[X][Y]) {x y : k} (h : W.Equation x y) :
    (F %ₘ W.polynomial).evalEval x y = F.evalEval x y := by
  have h1 := Polynomial.modByMonic_add_div F W.polynomial
  have h2 : W.polynomial.evalEval x y = 0 := h
  conv_rhs => rw [← h1]
  simp [Polynomial.evalEval, Polynomial.eval_add, Polynomial.eval_mul] at h2 ⊢
  simp [h2]

/-- The remainder modulo the Weierstrass polynomial has `Y`-degree `≤ 1`. -/
theorem natDegree_modByMonic_polynomial_le (F : k[X][Y]) :
    (F %ₘ W.polynomial).natDegree ≤ 1 := by
  have h := Polynomial.natDegree_modByMonic_lt F W.monic_polynomial
    (by intro h; have := W.natDegree_polynomial; rw [h] at this; simp at this)
  rw [W.natDegree_polynomial] at h
  omega

/-- For `a, b ∈ k[X]` not both zero, `a² - a b (a₁X + a₃) - b² (X³ + a₂X² + a₄X + a₆) ≠ 0`: the
norm of `a + b Y` on the curve does not vanish. -/
theorem norm_ne_zero (a b : k[X]) (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - a * b * (C W.a₁ * X + C W.a₃) -
      b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ≠ 0 := by
  intro hN
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by simpa using h
    simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, pow_eq_zero_iff] at hN
    exact ha hN
  have hf : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : k[X]).natDegree = 3 := by
    compute_degree!
  have hf0 : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : k[X]) ≠ 0 := by
    intro h0; rw [h0] at hf; simp at hf
  have hL : (C W.a₁ * X + C W.a₃ : k[X]).natDegree ≤ 1 := by compute_degree
  have hbf : (b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).natDegree
      = 2 * b.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hb) hf0, natDegree_pow, hf]
  by_cases ha : a = 0
  · subst ha
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self,
      zero_sub, neg_eq_zero, mul_eq_zero, pow_eq_zero_iff] at hN
    rcases hN with h | h
    · exact hb h
    · exact hf0 h
  have hab : (a * b * (C W.a₁ * X + C W.a₃)).natDegree ≤ a.natDegree + b.natDegree + 1 := by
    refine (natDegree_mul_le).trans ?_
    have := natDegree_mul_le (p := a) (q := b)
    omega
  have ha2 : (a ^ 2).natDegree = 2 * a.natDegree := by rw [natDegree_pow]
  have key : a ^ 2 = a * b * (C W.a₁ * X + C W.a₃) +
      b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    linear_combination hN
  rcases le_or_gt a.natDegree (b.natDegree + 1) with hd | hd
  · have e : b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
        a ^ 2 - a * b * (C W.a₁ * X + C W.a₃) := by linear_combination -hN
    have := natDegree_sub_le (a ^ 2) (a * b * (C W.a₁ * X + C W.a₃))
    rw [← e, hbf, ha2] at this
    have := max_le_iff.2 (⟨by omega, by omega⟩ : 2 * a.natDegree ≤ 2 * b.natDegree + 2 ∧
      (a * b * (C W.a₁ * X + C W.a₃)).natDegree ≤ 2 * b.natDegree + 2)
    omega
  · have := natDegree_add_le (a * b * (C W.a₁ * X + C W.a₃))
      (b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))
    rw [← key, ha2, hbf] at this
    have h3 : max (a * b * (C W.a₁ * X + C W.a₃)).natDegree (2 * b.natDegree + 3) <
        2 * a.natDegree := max_lt (by omega) (by omega)
    omega

/-- A nonzero polynomial of `Y`-degree `≤ 1` vanishes at only finitely many `x`-coordinates of
points of the curve. -/
theorem finite_setOf_evalEval_eq_zero {p : k[X][Y]} (hp : p ≠ 0) (hdeg : p.natDegree ≤ 1) :
    {x : k | ∃ y, W.Equation x y ∧ p.evalEval x y = 0}.Finite := by
  set a := p.coeff 0
  set b := p.coeff 1
  have hpe : p = C b * X + C a := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hp; rw [hpe, hc.1, hc.2]; simp
  refine (Polynomial.finite_setOfPred_isRoot (W.norm_ne_zero a b hab)).subset ?_
  rintro x ⟨y, hxy, h0⟩
  rw [hpe] at h0
  simp only [evalEval, eval_add, eval_mul, eval_C, eval_X] at h0
  have hE := (W.equation_iff' x y).1 hxy
  have hay : a.eval x = - (b.eval x * y) := by linear_combination h0
  simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  rw [hay]
  linear_combination (b.eval x)^2 * hE

end WeierstrassCurve.Affine

namespace ValuationSubring

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- For a finite family `F` of polynomials in `K[X][Y]`, not all zero, there are `c ≠ 0` in `K` and
`G i ∈ O[X][Y]` with `G i = c F i` for all `i`, such that the reduction of some `G i` modulo the
maximal ideal of `O` is nonzero. -/
theorem exists_integral_scaling {ι : Type*} [Finite ι] (F : ι → K[X][Y]) (hF : ∃ i, F i ≠ 0) :
    ∃ (c : K) (G : ι → O[X][Y]), c ≠ 0 ∧
      (∀ i, (G i).map (mapRingHom O.subtype) = C (C c) * F i) ∧
      ∃ i, (G i).map (mapRingHom (IsLocalRing.residue O)) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  set T : Finset K := Finset.univ.biUnion fun i => (F i).support.biUnion fun j =>
    ((F i).coeff j).support.image fun l => ((F i).coeff j).coeff l with hT
  have hmemT : ∀ i j l, ((F i).coeff j).coeff l ≠ 0 → ((F i).coeff j).coeff l ∈ T := by
    intro i j l h
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff]
    exact ⟨i, j, by
      intro h0; apply h; rw [h0]; simp, l, h, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hF
  have hne : ∃ j, (F i₀).coeff j ≠ 0 := by
    by_contra hc; push Not at hc; exact hi₀ (Polynomial.ext (by simpa using hc))
  obtain ⟨j₀, hj₀⟩ := hne
  have hne2 : ∃ l, ((F i₀).coeff j₀).coeff l ≠ 0 := by
    by_contra hc; push Not at hc; exact hj₀ (Polynomial.ext (by simpa using hc))
  obtain ⟨l₀, hl₀⟩ := hne2
  have hTne : T.Nonempty := ⟨_, hmemT _ _ _ hl₀⟩
  obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T O.valuation hTne
  have hm0 : m ≠ 0 := by
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff] at hmT
    obtain ⟨i, j, -, l, hl, rfl⟩ := hmT
    exact hl
  have hcoef : ∀ i j l, m⁻¹ * ((F i).coeff j).coeff l ∈ O := by
    intro i j l
    by_cases h : ((F i).coeff j).coeff l = 0
    · rw [h]; simp
    · apply O.mem_of_valuation_le_one
      rw [map_mul, map_inv₀]
      have := hmax _ (hmemT i j l h)
      have hv : O.valuation m ≠ 0 := by simpa using hm0
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv)]
      simpa using this
  have hlift : ∀ i, (C (C m⁻¹) * F i : K[X][Y]) ∈
      Polynomial.lifts (Polynomial.mapRingHom O.subtype) := by
    intro i
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_C_mul]
    have : (C m⁻¹ * (F i).coeff j : K[X]) ∈ Polynomial.lifts O.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro l
      rw [Polynomial.coeff_C_mul]
      exact ⟨⟨_, hcoef i j l⟩, rfl⟩
    exact (Polynomial.mem_lifts _).1 this |>.imp fun q hq => hq
  choose G hG using fun i => (Polynomial.mem_lifts _).1 (hlift i)
  obtain ⟨i₁, j₁, l₁, hm⟩ : ∃ i j l, ((F i).coeff j).coeff l = m := by
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff] at hmT
    obtain ⟨i, j, -, l, -, h⟩ := hmT
    exact ⟨i, j, l, h⟩
  refine ⟨m⁻¹, G, inv_ne_zero hm0, hG, i₁, ?_⟩
  intro h0
  have h1 : (((G i₁).coeff j₁).coeff l₁ : O) = 1 := by
    apply Subtype.ext
    have := congrArg (fun q : K[X][Y] => (q.coeff j₁).coeff l₁) (hG i₁)
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_C_mul] at this
    rw [hm, inv_mul_cancel₀ hm0] at this
    simpa using this
  have h2 := congrArg (fun q : (IsLocalRing.ResidueField O)[X][Y] => (q.coeff j₁).coeff l₁) h0
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, h1, map_one] at h2
  simp at h2

end ValuationSubring
