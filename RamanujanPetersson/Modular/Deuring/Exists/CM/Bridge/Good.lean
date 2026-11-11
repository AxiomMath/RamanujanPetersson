module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# Good points: affine points whose `x`-coordinate avoids a finite set

For an elliptic curve `E` over an algebraically closed field and a finite set `B` of
`x`-coordinates, all but finitely many points of `E` are affine points with `x ∉ B`. Two additive
maps on `E` that agree at these points agree everywhere.

## Main definitions

* `CM.Good`: the affine points of `E` whose `x`-coordinate is outside `B`.

## Main results

* `CM.finite_compl_good`: only finitely many points are not good.
* `CM.addMonoidHom_ext_of_good`: additive maps agreeing at the good points are equal.
* `CM.const_eq_zero_of_good`: an additive map constantly `c` at the good points has `c = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open WeierstrassCurve WeierstrassCurve.Affine

variable {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
  (E : WeierstrassCurve.Affine k) [E.IsElliptic]

/-- The affine points whose `x`-coordinate is outside `B`. -/
def Good (B : Set k) : Set E.Point := {P | ∃ x y h, P = .some x y h ∧ x ∉ B}

omit [DecidableEq k] in
/-- Over an algebraically closed field, every `x` is the abscissa of an affine point. -/
theorem exists_point_x (x : k) : ∃ y, E.Nonsingular x y := by
  open Polynomial in
  have hdeg : (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]).degree = 2 := by
    have h1 : (C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]).degree
        < (X ^ 2 : k[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    have : (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]) =
      X ^ 2 + (C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) := by ring
    rw [this, degree_add_eq_left_of_degree_lt, degree_X_pow]; · rfl
    rw [degree_X_pow]; exact_mod_cast (by simpa [degree_X_pow] using h1)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C (E.a₁ * x + E.a₃) * X -
      C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : k[X]) (by rw [hdeg]; norm_num)
  refine ⟨y, (equation_iff_nonsingular).mp ?_⟩
  rw [equation_iff]
  simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hy
  linear_combination hy

omit [DecidableEq k] in
/-- An elliptic curve over an algebraically closed field has infinitely many points. -/
theorem infinite_point : Infinite E.Point := by
  choose y hy using exists_point_x E
  have : Infinite k := IsAlgClosed.instInfinite
  refine Infinite.of_injective (fun x : k => (Point.some x (y x) (hy x) : E.Point)) ?_
  intro a b hab
  simp only [Point.some.injEq] at hab
  exact hab.1

omit [IsAlgClosed k] [DecidableEq k] [E.IsElliptic] in
/-- The affine points over a given `x` form a finite set (at most two points). -/
theorem finite_points_over (x : k) : {P : E.Point | ∃ y h, P = .some x y h}.Finite := by
  by_cases hne : {P : E.Point | ∃ y h, P = .some x y h}.Nonempty
  · obtain ⟨P₀, y₀, h₀, rfl⟩ := hne
    refine (Set.toFinite {(Point.some x y₀ h₀ : E.Point), -Point.some x y₀ h₀}).subset ?_
    rintro _ ⟨y, h, rfl⟩
    rcases Y_eq_of_X_eq h.1 h₀.1 rfl with rfl | hy
    · exact Or.inl rfl
    · right
      rw [Point.neg_some]
      simp only [hy]
      rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]; exact Set.finite_empty

omit [IsAlgClosed k] [DecidableEq k] [E.IsElliptic] in
/-- For a finite `B`, only finitely many points of `E` are not good. -/
theorem finite_compl_good {B : Set k} (hB : B.Finite) : (Good E B)ᶜ.Finite := by
  have : (Good E B)ᶜ ⊆ insert 0 (⋃ x ∈ B, {P : E.Point | ∃ y h, P = .some x y h}) := by
    intro P hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      simp only [Set.mem_iUnion]
      refine ⟨x, ?_, y, h, rfl⟩
      by_contra hx
      exact hP ⟨x, y, h, rfl, hx⟩
  refine Set.Finite.subset ?_ this
  exact (hB.biUnion fun x _ => finite_points_over E x).insert 0

/-- For a finite `B` and any point `P`, there is a good `Q` with `P + Q` good. -/
theorem exists_good_add {B : Set k} (hB : B.Finite) (P : E.Point) :
    ∃ Q ∈ Good E B, P + Q ∈ Good E B := by
  have := infinite_point E
  have h1 := finite_compl_good E hB
  have h2 : ((fun Q => P + Q) ⁻¹' (Good E B)ᶜ).Finite :=
    h1.preimage (fun a _ b _ h => add_left_cancel h)
  obtain ⟨Q, hQ⟩ := (h1.union h2).infinite_compl.nonempty
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, not_or, not_not] at hQ
  exact ⟨Q, hQ.1, hQ.2⟩

/-- For a finite `B`, two additive maps `E → E` agreeing on the good points are equal. -/
theorem addMonoidHom_ext_of_good {B : Set k} (hB : B.Finite) (g h : E.Point →+ E.Point)
    (H : ∀ P ∈ Good E B, g P = h P) : g = h := by
  ext P
  obtain ⟨Q, hQ, hPQ⟩ := exists_good_add E hB (-P)
  have h1 := H _ hQ
  have h2 := H _ hPQ
  rw [map_add, map_add, map_neg, map_neg] at h2
  have : g P = h P := by
    have := congrArg (fun z => z - 0) h2
    rw [h1] at h2
    simpa using h2
  exact this

/-- For a finite `B`, an additive map `E → E` that is constantly `c` on the good points has
`c = 0`. -/
theorem const_eq_zero_of_good {B : Set k} (hB : B.Finite) (g : E.Point →+ E.Point) (c : E.Point)
    (H : ∀ P ∈ Good E B, g P = c) : c = 0 := by
  have := infinite_point E
  obtain ⟨P, hP⟩ := (finite_compl_good E hB).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, not_not] at hP
  obtain ⟨Q, hQ, hPQ⟩ := exists_good_add E hB P
  have h1 := H _ hP
  have h2 := H _ hQ
  have h3 := H _ hPQ
  rw [map_add, h1, h2] at h3
  have : c + c = c := h3
  simpa using this

end RamanujanPetersson.CM
