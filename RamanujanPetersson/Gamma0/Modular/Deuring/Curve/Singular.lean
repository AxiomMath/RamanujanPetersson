module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs

/-!
# At least `q⁴` singular Weierstrass equations

Over a finite field `F` with `q` elements, the map sending `(x₀, y₀, a₁, a₂)` to the translate of
`y² + a₁xy = x³ + a₂x²` by `(x₀, y₀)` is injective into `{a ∈ F⁵ : Δ = 0}`: `a₁` and `a₂ + 3x₀` are
read off the coefficients, and a singular Weierstrass cubic has only one singular point (the line
through two singular points would meet the cubic with multiplicity `≥ 4` and so lie on it, which is
impossible since the coefficients of `y²` and `x³` are `1`).

## Main results

* `card_singular_ge`: `q⁴ ≤ #{a ∈ F⁵ : Δ = 0}`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

private def singMap {F : Type*} [Field F] (x : F × F × F × F) : Fin 5 → F :=
  ![x.2.2.1, x.2.2.2, -2 * x.2.1 - x.2.2.1 * x.1,
    -3 * x.1 ^ 2 - 2 * x.2.2.2 * x.1 + x.2.2.1 * x.2.1,
    2 * x.1 ^ 3 + x.2.2.2 * x.1 ^ 2 - x.2.1 ^ 2 - x.2.2.1 * x.1 * x.2.1]

private lemma singMap_delta {F : Type*} [Field F] (x : F × F × F × F) :
    (weierstrassOfCoeffs (singMap x)).Δ = 0 := by
  simp only [weierstrassOfCoeffs, singMap, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp
  ring

private lemma singMap_injective {F : Type*} [Field F] : Function.Injective (singMap (F := F)) := by
  rintro ⟨x0, y0, a1, A2⟩ ⟨x1, y1, b1, B2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [singMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  subst h0 h1
  obtain ⟨u, rfl⟩ : ∃ u, x1 = x0 + u := ⟨x1 - x0, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, y1 = y0 + v := ⟨y1 - y0, by ring⟩
  have hA : -(a1 * u) - 2 * v = 0 := by linear_combination -h2
  have hB : -2 * A2 * u + a1 * v - 3 * u ^ 2 - 6 * u * x0 = 0 := by linear_combination -h3
  have hC : A2 * u ^ 2 + 2 * A2 * u * x0 - a1 * u * v - a1 * u * y0 - a1 * v * x0 + 2 * u ^ 3
      + 6 * u ^ 2 * x0 + 6 * u * x0 ^ 2 - v ^ 2 - 2 * v * y0 = 0 := by linear_combination -h4
  have hu3 : u ^ 3 = 0 := by
    linear_combination (-v - 2 * y0) * hA + (u + 2 * x0) * hB + 2 * hC
  have hu : u = 0 := pow_eq_zero_iff (by norm_num) |>.mp hu3
  subst hu
  have hv2 : v ^ 2 = 0 := by
    linear_combination (-1 : F) * hC - x0 * hB + y0 * hA
  have hv : v = 0 := pow_eq_zero_iff (by norm_num) |>.mp hv2
  subst hv
  simp

/-- Over a finite field `F`, at least `#F⁴` of the equations `a ∈ F⁵` have discriminant `0`. -/
theorem card_singular_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card F ^ 4 ≤ #{a : Fin 5 → F | (weierstrassOfCoeffs a).Δ = 0} := by
  classical
  calc Fintype.card F ^ 4 = Fintype.card (F × F × F × F) := by simp [Fintype.card_prod]; ring
    _ = (Finset.univ : Finset (F × F × F × F)).card := by simp
    _ = ((Finset.univ : Finset (F × F × F × F)).map ⟨singMap, singMap_injective⟩).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at ha
      obtain ⟨x, rfl⟩ := ha
      simp [singMap_delta]

end RamanujanPeterssonGeneral
