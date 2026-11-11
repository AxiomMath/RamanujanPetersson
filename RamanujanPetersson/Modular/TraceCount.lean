module

public import RamanujanPetersson.Modular.Basic

/-!
# Regrouping the short Weierstrass sum by the trace of Frobenius

`1 ≤ #W(F) ≤ 2q + 1` (each `x` gives at most two `y`), so `|a_W| ≤ q`, and a sum over the
nonsingular short Weierstrass curves of a function of `a_W` is a sum over `|t| ≤ 2q` weighted by
`traceCount F t`.

## Main results

* `abs_traceFrob_le`: `|a_W| ≤ q`.
* `shortSum_eq_sum_traceCount`: the short Weierstrass sum grouped by the trace of Frobenius.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

open Classical in
private lemma card_equation_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    #{p : F × F | W.toAffine.Equation p.1 p.2} ≤ 2 * Fintype.card F := by
  set S : Finset (F × F) := {p : F × F | W.toAffine.Equation p.1 p.2} with hS
  have h1 : #S ≤ 2 * #(S.image Prod.fst) := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    refine (Finset.card_le_card (t := {q, (q.1, -q.2 - W.a₁ * q.1 - W.a₃)}) ?_).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hr1, hr2⟩ := hr
    rw [hS, Finset.mem_filter] at hr1 hq
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).mp hr1.2
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).mp hq.2
    simp only [WeierstrassCurve.toAffine] at e1 e2
    have hx : r.1 = q.1 := hr2
    have : (r.2 - q.2) * (r.2 + q.2 + W.a₁ * q.1 + W.a₃) = 0 := by
      rw [hx] at e1; linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left; ext
      · exact hx
      · linear_combination h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; ext
      · exact hx
      · simp only; linear_combination h
  have h2 : #(S.image Prod.fst) ≤ Fintype.card F := Finset.card_le_univ _
  omega

open Classical in
private lemma natCard_point_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Fintype.card F + 1 := by
  let f : W.toAffine.Point → Option {p : F × F // W.toAffine.Equation p.1 p.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hf : Function.Injective f := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [f]
  have hfin : Finite W.toAffine.Point := Finite.of_injective f hf
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := W.toAffine.Point)).ne', ?_⟩
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option] at this
  have h3 : Fintype.card {p : F × F // W.toAffine.Equation p.1 p.2} =
      #{p : F × F | W.toAffine.Equation p.1 p.2} := Fintype.card_subtype _
  have := card_equation_le W
  omega

/-- The trivial bound `|a_W| ≤ q` for a Weierstrass curve `W` over a field with `q` elements. -/
theorem abs_traceFrob_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    |traceFrob W| ≤ Fintype.card F := by
  obtain ⟨h1, h2⟩ := natCard_point_le W
  unfold traceFrob
  rw [abs_le]
  constructor <;> omega

/-- The sum of `g (a_W)` over the nonsingular short Weierstrass curves `y² = x³ + ax + b` over `F`
is `∑_{|t| ≤ 2q} traceCount F t · g t`, where `q = #F`. -/
theorem shortSum_eq_sum_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : ℤ → ℤ) :
    ∑ x : F × F with 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0, g (traceFrob (shortW x.1 x.2)) =
      ∑ t ∈ Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F), (traceCount F t : ℤ) * g t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : F × F => traceFrob (shortW x.1 x.2))
    (t := Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g t)]
    · simp [traceCount, Finset.filter_filter]
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
  · intro x _
    have := abs_traceFrob_le (shortW x.1 x.2)
    rw [Finset.mem_Icc]
    have := abs_le.mp this
    constructor <;> omega

end RamanujanPetersson
