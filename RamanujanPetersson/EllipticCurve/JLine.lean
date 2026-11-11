module

public import RamanujanPetersson.EllipticSums
public import RamanujanPetersson.EllipticCurve.JLine.Main

/-!
# From all Weierstrass curves to the `j`-line

Over a finite field `F` with `q` elements, the variable-change group (order `(q-1)q³`) acts on the
elliptic Weierstrass curves with stabilizers `Aut(W)`. For `j ≠ 0, 1728` the curves with `j(W) = j`
form two orbits (`ofJ j` and its quadratic twist), each of size `(q-1)q³/2`, and the twist negates
the trace of Frobenius.

## Main results

* `ellSum_j_eq`: for `j ≠ 0, 1728` and an even function `g`, the sum of `g (traceFrob W)` over the
  elliptic curves with `jOf W = j` is `(q-1)q³ · g (traceFrob (ofJ j))`.
* `card_j_eq_zero_or_1728_le`: at most `2q⁴` elliptic curves have `c₄ = 0` or `c₆ = 0`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- In characteristic `≠ 2, 3`, for `j ≠ 0, 1728` and `g` even, the sum of `g (traceFrob W)` over
the elliptic `W` with `jOf W = j` is `(q-1)q³ · g (traceFrob (ofJ j))`, where `q = #F`. -/
theorem ellSum_j_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (j : F) (hj0 : j ≠ 0) (hj1728 : j ≠ 1728) (g : ℤ → ℤ)
    (hg : ∀ a, g (-a) = g a) :
    ellSum F (fun W => if jOf W = j then g (traceFrob W) else 0) =
      (variableChangeCard (Fintype.card F) : ℤ) * g (traceFrob (WeierstrassCurve.ofJ j)) :=
  ellSum_j_eq_aux h2 h3 j hj0 hj1728 g hg

/-- In characteristic `≠ 2, 3`, at most `2q⁴` elliptic Weierstrass curves over `F` have `c₄ = 0` or
`c₆ = 0`, where `q = #F`: `c₄` depends linearly on `a₄` and `c₆` linearly on `a₆`, with nonzero
coefficients. -/
theorem card_j_eq_zero_or_1728_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℕ) else 0) ≤
      2 * Fintype.card F ^ 4 := by
  classical
  have key : ∀ (P : (Fin 5 → F) → Prop) [DecidablePred P] (k : Fin 5),
      (∀ a b : Fin 5 → F, P a → P b → (∀ i, i ≠ k → a i = b i) → a = b) →
      (Finset.univ.filter P).card ≤ Fintype.card F ^ 4 := by
    intro P _ k hinj
    have : (Finset.univ.filter P).card ≤ (Finset.univ : Finset (Fin 4 → F)).card := by
      refine Finset.card_le_card_of_injOn (fun a i => a (k.succAbove i)) (by simp) ?_
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      refine hinj a b ha hb fun i hi => ?_
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun hab m
    simpa using this
  have h4 : (2 : F) * 24 ≠ 0 := by
    have : (2 : F) * 24 = 2 * 2 * 2 * 2 * 3 := by norm_num
    rw [this]; simp [h2, h3]
  have h6 : (2 : F) * 432 ≠ 0 := by
    have : (2 : F) * 432 = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 := by norm_num
    rw [this]; simp [h2, h3]
  have hc4 : (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₄ = 0).card
      ≤ Fintype.card F ^ 4 := by
    refine key _ 3 fun a b ha hb hab => ?_
    simp only [weierstrassOfCoeffs, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄] at ha hb
    have e0 := hab 0 (by decide)
    have e1 := hab 1 (by decide)
    have e2 := hab 2 (by decide)
    have e4 := hab 4 (by decide)
    rw [e0, e1, e2] at ha
    have : (2 * 24 : F) * (a 3 - b 3) = 0 := by linear_combination (-1 : F) * ha + hb
    have := (mul_eq_zero.mp this).resolve_left h4
    funext i
    fin_cases i <;> simp_all [sub_eq_zero]
  have hc6 : (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₆ = 0).card
      ≤ Fintype.card F ^ 4 := by
    refine key _ 4 fun a b ha hb hab => ?_
    simp only [weierstrassOfCoeffs, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at ha hb
    have e0 := hab 0 (by decide)
    have e1 := hab 1 (by decide)
    have e2 := hab 2 (by decide)
    have e3 := hab 3 (by decide)
    rw [e0, e1, e2, e3] at ha
    have : (2 * 432 : F) * (a 4 - b 4) = 0 := by linear_combination (-1 : F) * ha + hb
    have := (mul_eq_zero.mp this).resolve_left h6
    funext i
    fin_cases i <;> simp_all [sub_eq_zero]
  unfold ellSum
  calc _ ≤ ∑ a ∈ (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₄ = 0 ∨
          (weierstrassOfCoeffs a).c₆ = 0), 1 := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases h : (weierstrassOfCoeffs a).c₄ = 0 ∨ (weierstrassOfCoeffs a).c₆ = 0 <;> simp [h]
        split_ifs <;> simp
    _ = (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₄ = 0 ∨
          (weierstrassOfCoeffs a).c₆ = 0).card := by simp
    _ ≤ _ := by
        rw [Finset.filter_or]
        have := Finset.card_union_le
          (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₄ = 0)
          (Finset.univ.filter fun a : Fin 5 → F => (weierstrassOfCoeffs a).c₆ = 0)
        omega

end RamanujanPetersson
