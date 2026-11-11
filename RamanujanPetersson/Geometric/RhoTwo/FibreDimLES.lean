module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.ShortExactLongExactSequence

/-!
# Surjectivity on `H¹` from the orders of `H²`

For a short exact sequence `0 → F₁ → F₂ → F₃ → 0` of abelian sheaves with
`|H²(F₂)| = |H²(F₁)| · |H²(F₃)|` finite and `H³(F₁) = 0`, the map `H¹(F₂) → H¹(F₃)` is surjective.

## Main results

* `surjective_H_map_one_of_card`: the surjectivity of `H¹(F₂) → H¹(F₃)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w' w v u

namespace RamanujanPetersson

/-- `|G| = |ker φ| · |range φ|` for a homomorphism `φ : G →+ H`. -/
lemma card_eq_ker_mul_range {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) :
    Nat.card G = Nat.card φ.ker * Nat.card φ.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker, mul_comm]
  congr 1
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv


/-- Let `0 → F₁ → F₂ → F₃ → 0` be a short exact sequence of abelian sheaves with `|H²(F₁)| = a`,
`|H²(F₂)| = a b` (finite), `|H²(F₃)| = b`, `H³(F₁) = 0`. Then `H¹(F₂) → H¹(F₃)` is surjective. -/
theorem surjective_H_map_one_of_card {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) [Finite (Sheaf.H.{w'} S.X₂ 2)]
    (h₁ : Nat.card (Sheaf.H.{w'} S.X₁ 2) = a) (h₂ : Nat.card (Sheaf.H.{w'} S.X₂ 2) = a * b)
    (h₃ : Nat.card (Sheaf.H.{w'} S.X₃ 2) = b) (h₄ : Subsingleton (Sheaf.H.{w'} S.X₁ 3)) :
    Function.Surjective (Sheaf.H.map.{w'} S.g 1) := by
  have hfa : Finite (Sheaf.H.{w'} S.X₁ 2) := Nat.finite_of_card_ne_zero (by omega)
  have hfc : Finite (Sheaf.H.{w'} S.X₃ 2) := Nat.finite_of_card_ne_zero (by omega)
  open Stacks.Cohomology.GlobalLongExactSequence in
  have e1 := exact_map_map hS 2
  open Stacks.Cohomology.GlobalLongExactSequence in
  have e2 := exact_map_boundary hS 2
  open Stacks.Cohomology.GlobalLongExactSequence in
  have e3 := exact_boundary_map hS 1
  open Stacks.Cohomology.GlobalLongExactSequence in
  have e4 := exact_map_boundary hS 1
  have hsurj : Function.Surjective (Sheaf.H.map.{w'} S.g 2) := by
    intro y
    apply (e2 y).1
    exact Subsingleton.elim _ _
  have hr : (Sheaf.H.map.{w'} S.g 2).range = ⊤ := AddMonoidHom.range_eq_top.2 hsurj
  have c2 := card_eq_ker_mul_range (Sheaf.H.map.{w'} S.g 2)
  have hrc : Nat.card (Sheaf.H.map.{w'} S.g 2).range = b := by
    rw [← h₃]
    exact (Nat.card_congr ((AddEquiv.addSubgroupCongr hr).toEquiv.trans AddSubgroup.topEquiv.toEquiv))
  have hker : Nat.card (Sheaf.H.map.{w'} S.g 2).ker = a := by
    rw [h₂, hrc] at c2
    exact (Nat.eq_of_mul_eq_mul_right hb c2.symm)
  have hkr : (Sheaf.H.map.{w'} S.g 2).ker = (Sheaf.H.map.{w'} S.f 2).range := by
    ext x; exact e1 x
  have c1 := card_eq_ker_mul_range (Sheaf.H.map.{w'} S.f 2)
  rw [h₁, ← hkr, hker] at c1
  have hk1 : Nat.card (Sheaf.H.map.{w'} S.f 2).ker = 1 := by
    generalize Nat.card (Sheaf.H.map.{w'} S.f 2).ker = k at c1 ⊢
    nlinarith
  have hinj : Function.Injective (Sheaf.H.map.{w'} S.f 2) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hu : Nat.card (Sheaf.H.map.{w'} S.f 2).ker = 1 := hk1
    obtain ⟨hs⟩ := Nat.card_eq_one_iff_unique.1 hu |>.1 |> fun h => (⟨h⟩ : Nonempty (Subsingleton _))
    have : (⟨x, hx⟩ : (Sheaf.H.map.{w'} S.f 2).ker) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  intro y
  have hb0 : Stacks.Cohomology.GlobalLongExactSequence.boundary hS 1 y = 0 := by
    refine hinj ?_
    rw [map_zero]
    exact (e3 (Stacks.Cohomology.GlobalLongExactSequence.boundary hS 1 y)).2 ⟨y, rfl⟩
  exact (e4 y).1 hb0

end RamanujanPetersson
