module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# The image of a finite field in a bigger field is the set of solutions of `c^q = c`

For an embedding `ι : F → κ` of a finite field with `q` elements, every `c ∈ κ` with `c^q = c` is
in the image of `ι`. Consequently a Weierstrass curve `V` over `κ` fixed by the `q`-power Frobenius
`σ` (`V^σ = V`) is the base change of a curve over `F`.

## Main results

* `exists_eq_of_pow_eq_self`: `c^q = c` implies `c ∈ ι(F)`.
* `exists_model`: a curve with `V^σ = V` has a model over `F`.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open Polynomial

/-- For a ring map `ι : F → κ` from a finite field with `q` elements, every `c ∈ κ` with `c^q = c`
is `ι f` for some `f ∈ F`. -/
theorem exists_eq_of_pow_eq_self {F κ : Type*} [Field F] [Fintype F] [Field κ] (ι : F →+* κ)
    (c : κ) (hc : c ^ Fintype.card F = c) : ∃ f : F, ι f = c := by
  classical
  by_contra hne
  push Not at hne
  set m := Fintype.card F with hm
  have hm1 : 1 < m := Fintype.one_lt_card
  let P : κ[X] := X ^ m - X
  have hPdeg : P.natDegree = m := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hm1]
  have hP0 : P ≠ 0 := by
    intro h; rw [h] at hPdeg; simp at hPdeg; omega
  have hsub : insert c (Finset.univ.image ι) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨f, rfl⟩
    · simp [P, IsRoot, hc]
    · have : f ^ m = f := FiniteField.pow_card f
      simp [P, IsRoot, ← map_pow, this]
  have hcard : (insert c (Finset.univ.image ι)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ι.injective,
      Finset.card_univ]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨f, hf⟩ => hne f hf
  have := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ m := (Multiset.toFinset_card_le _).trans
    (hPdeg ▸ card_roots' P)
  omega

end RamanujanPetersson.PB

namespace RamanujanPetersson.PB

open WeierstrassCurve

/-- If `σ` is the `q`-power map of `κ` (`q = #F`) and the Weierstrass curve `V` over `κ` satisfies
`V^σ = V`, then `V = W₁ ⊗ κ` (base change along `ι : F → κ`) for some `W₁` over `F`. -/
theorem exists_model {F κ : Type*} [Field F] [Fintype F] [Field κ] (ι : F →+* κ)
    (σ : κ →+* κ) (hσ : ∀ x, σ x = x ^ Fintype.card F) (V : WeierstrassCurve κ)
    (hV : V.map σ = V) : ∃ W₁ : WeierstrassCurve F, W₁.map ι = V := by
  have h : ∀ c : κ, σ c = c → ∃ f : F, ι f = c := fun c hc =>
    exists_eq_of_pow_eq_self ι c (by rw [← hσ]; exact hc)
  obtain ⟨a1, h1⟩ := h V.a₁ (by simpa using congrArg WeierstrassCurve.a₁ hV)
  obtain ⟨a2, h2⟩ := h V.a₂ (by simpa using congrArg WeierstrassCurve.a₂ hV)
  obtain ⟨a3, h3⟩ := h V.a₃ (by simpa using congrArg WeierstrassCurve.a₃ hV)
  obtain ⟨a4, h4⟩ := h V.a₄ (by simpa using congrArg WeierstrassCurve.a₄ hV)
  obtain ⟨a6, h6⟩ := h V.a₆ (by simpa using congrArg WeierstrassCurve.a₆ hV)
  exact ⟨⟨a1, a2, a3, a4, a6⟩, WeierstrassCurve.ext h1 h2 h3 h4 h6⟩

end RamanujanPetersson.PB
