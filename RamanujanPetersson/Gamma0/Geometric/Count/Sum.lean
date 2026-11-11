module

public import RamanujanPetersson.Gamma0.Geometric.Count.Bij
public import RamanujanPetersson.EllipticSums

/-!
# The counting identity for the fine-moduli bijection

Let `E : T → WeierstrassCurve K` be a family of Tate normal forms as in `Phi_inj` and `Phi_surj`,
`N = N₀ M`, and `G` a function on Weierstrass curves invariant under changes of variables. Counting
both sides of the bijection `Phi`: the sum over the Weierstrass curves `W` over `K` with `Δ ≠ 0` of
`G(W)` times the number of points of order `N` on `W` equals `#VariableChange K` times the sum over
`t` of `G(E t)` times the number of points `P` of order `N` on `E t` with `M P = (0, 0)`.

## Main definitions

* `coeffsOfCurve`: the coefficient vector of a Weierstrass curve.
* `variableChangeEquiv`: `VariableChange K ≃ Kˣ × K × K × K`.

## Main results

* `card_variableChange`: there are `(q - 1) q³` changes of variables over a field with `q`
  elements.
* `natCard_point_pred`: points satisfying a predicate that excludes `0`, counted in coordinates.
* `sum_coords`: the counting identity above.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson

variable {K : Type*} [Field K] [DecidableEq K]

/-- The coefficient vector of a Weierstrass curve. -/
def coeffsOfCurve (W : WeierstrassCurve K) : Fin 5 → K := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

/-- `weierstrassOfCoeffs (coeffsOfCurve W) = W`. -/
theorem weierstrassOfCoeffs_coeffsOfCurve (W : WeierstrassCurve K) :
    weierstrassOfCoeffs (coeffsOfCurve W) = W := by
  cases W; rfl

/-- `coeffsOfCurve (weierstrassOfCoeffs a) = a`. -/
theorem coeffsOfCurve_weierstrassOfCoeffs (a : Fin 5 → K) :
    coeffsOfCurve (weierstrassOfCoeffs a) = a := by
  funext i; fin_cases i <;> rfl

/-- `VariableChange K ≃ Kˣ × K × K × K`. -/
def variableChangeEquiv : VariableChange K ≃ Kˣ × K × K × K where
  toFun C := (C.u, C.r, C.s, C.t)
  invFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩
  left_inv C := by cases C; rfl
  right_inv z := rfl

/-- Over a finite field the changes of variables form a finite type. -/
noncomputable instance [Fintype K] : Fintype (VariableChange K) :=
  Fintype.ofEquiv _ variableChangeEquiv.symm

/-- Over a field with `q` elements there are `(q - 1) q³` changes of variables. -/
theorem card_variableChange [Fintype K] :
    Fintype.card (VariableChange K) = variableChangeCard (Fintype.card K) := by
  rw [Fintype.card_congr variableChangeEquiv]
  simp [variableChangeCard, Fintype.card_prod, Fintype.card_units, pow_succ, mul_assoc]

/-- If a predicate `Pr` on the points of `W` excludes `0`, the points satisfying `Pr` are in
bijection with the pairs `(x, y)` such that `(x, y)` is a nonsingular point of `W` satisfying
`Pr`. -/
theorem natCard_point_pred (W : WeierstrassCurve K) (Pr : W.toAffine.Point → Prop)
    (hPr : ∀ P, Pr P → P ≠ 0) :
    Nat.card {P : W.toAffine.Point // Pr P} =
      Nat.card {xy : K × K // ∃ h : W.toAffine.Nonsingular xy.1 xy.2, Pr (Point.some xy.1 xy.2 h)} := by
  symm
  refine Nat.card_eq_of_bijective
    (fun xy => ⟨Point.some xy.1.1 xy.1.2 xy.2.choose, xy.2.choose_spec⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ e
    simp only [Subtype.mk.injEq, Point.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact absurd rfl (hPr _ hP)
    | some x y h => exact ⟨⟨(x, y), h, hP⟩, rfl⟩

variable {T : Type*} {N₀ M N : ℕ}

open Classical in
/-- Let `E` satisfy the hypotheses of `Phi_inj` and `Phi_surj` with `N = N₀ * M`, every `E t`
having `Δ ≠ 0`, and let `G` be invariant under changes of variables of curves with `Δ ≠ 0`. Then
the sum over coefficient vectors `a` with `Δ ≠ 0` of `G(W_a)` times the number of points of order
`N` on `W_a` is `#VariableChange K` times the sum over `t` of `G(E t)` times the number of points
`(x, y)` of order `N` on `E t` with `M • (x, y) = (0, 0)`. -/
theorem sum_coords [Fintype K] [Fintype T] (E : T → WeierstrassCurve K)
    (hΔ : ∀ t, (E t).Δ ≠ 0) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hinj : ∀ t t', E t = E t' → OrdAt (E t) N₀ 0 0 → t = t')
    (hsurj : ∀ a b, (tnf a b).Δ ≠ 0 → OrdAt (tnf a b) N₀ 0 0 → ∃ t, E t = tnf a b)
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    (G : WeierstrassCurve K → ℤ)
    (hG : ∀ (C : VariableChange K) (W : WeierstrassCurve K), W.Δ ≠ 0 → G (C • W) = G W) :
    ∑ a : Fin 5 → K, (if (weierstrassOfCoeffs a).Δ ≠ 0 then G (weierstrassOfCoeffs a) *
        ((Finset.univ.filter fun xy : K × K => OrdAt (weierstrassOfCoeffs a) N xy.1 xy.2).card : ℤ)
      else 0) =
    (Fintype.card (VariableChange K) : ℤ) * ∑ t : T, G (E t) *
      ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
  set S := (Finset.univ : Finset (VariableChange K × T × K × K)).filter (fun d => Dom E N M d)
    with hS
  set S' := (Finset.univ : Finset ((Fin 5 → K) × K × K)).filter
    (fun z => Tgt N (weierstrassOfCoeffs z.1, z.2)) with hS'
  have h1 : ∑ a : Fin 5 → K, (if (weierstrassOfCoeffs a).Δ ≠ 0 then G (weierstrassOfCoeffs a) *
        ((Finset.univ.filter fun xy : K × K => OrdAt (weierstrassOfCoeffs a) N xy.1 xy.2).card : ℤ)
      else 0) = ∑ z ∈ S', G (weierstrassOfCoeffs z.1) := by
    rw [hS', Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hΔa : (weierstrassOfCoeffs a).Δ ≠ 0
    · rw [ite_eq_left hΔa]
      simp only [Tgt, hΔa, true_and, ne_eq, not_false_eq_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right hΔa]
      simp only [Tgt, hΔa, false_and, ite_false, Finset.sum_const_zero]
  have h2 : (Fintype.card (VariableChange K) : ℤ) * ∑ t : T, G (E t) *
      ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) =
      ∑ d ∈ S, G (E d.2.1) := by
    have key : ∀ t : T, ∑ x : K, ∑ y : K, (if OrdAt (E t) N (x, y).1 (x, y).2 ∧
        MulAt (E t) M (x, y).1 (x, y).2 0 0 then G (E t) else 0) = G (E t) *
        ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
      intro t
      rw [← Fintype.sum_prod_type' (f := fun x y => if OrdAt (E t) N (x, y).1 (x, y).2 ∧
        MulAt (E t) M (x, y).1 (x, y).2 0 0 then G (E t) else 0), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hS, Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    have key' : ∀ (C : VariableChange K) (t : T), ∑ x : K, ∑ y : K,
        (if Dom E N M (C, t, x, y) then G (E t) else 0) =
        G (E t) * ((Finset.univ.filter fun xy : K × K =>
        OrdAt (E t) N xy.1 xy.2 ∧ MulAt (E t) M xy.1 xy.2 0 0).card : ℤ) := by
      intro C t
      rw [← key t]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        if_congr Iff.rfl rfl rfl
    simp only [key', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3' : ∑ z ∈ S', G (weierstrassOfCoeffs z.1) = ∑ d ∈ S, G (E d.2.1) := by
    symm
    refine Finset.sum_bij (fun d _ => (coeffsOfCurve (Phi E d).1, (Phi E d).2)) ?_ ?_ ?_ ?_
    · intro d hd
      have hd : Dom E N M d := by simpa [hS] using hd
      simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and,
        weierstrassOfCoeffs_coeffsOfCurve]
      exact Phi_tgt E hΔ N M hd
    · intro d hd d' hd' h
      have hd : Dom E N M d := by simpa [hS] using hd
      have hd' : Dom E N M d' := by simpa [hS] using hd'
      simp only [Prod.mk.injEq] at h
      refine Phi_inj E hE hinj h3 hM hN hd hd' ?_
      refine Prod.ext ?_ h.2
      have := congrArg weierstrassOfCoeffs h.1
      simpa only [weierstrassOfCoeffs_coeffsOfCurve] using this
    · intro z hz
      simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨d, hd, hdz⟩ := Phi_surj E hE hsurj h3 hM hN hz
      refine ⟨d, by simpa [hS] using hd, ?_⟩
      rw [hdz]
      simp [coeffsOfCurve_weierstrassOfCoeffs]
    · intro d hd
      have hd : Dom E N M d := by simpa [hS] using hd
      simp only [weierstrassOfCoeffs_coeffsOfCurve, Phi]
      rw [hG _ _ (hΔ _)]
  rw [h1, h2, h3']

end RamanujanPeterssonGeneral
