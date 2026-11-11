module

public import RamanujanPetersson.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

/-!
# Points of `U` over `F_{p^N}` as ring homomorphisms

`t ↦ jLineEval t` is a bijection from `U(F_{p^N}) = {t ∈ F_{p^N} : t ≠ 0, 1728}` onto the ring
homomorphisms `F_p[T][1/(T (T - 1728))] → F_{p^N}`.

## Main results

* `jLineEval_injective`, `jLineEval_surjective`: `t ↦ jLineEval t` is bijective.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]

/-- `jLineEval t` sends `T` to `t`. -/
theorem jLineEval_X {N : ℕ} (t : JPoint (p := p) N) :
    jLineEval t (algebraMap (ZMod p)[X] (jLineRing p) Polynomial.X) = t.1 := by
  unfold jLineEval
  exact (IsLocalization.Away.lift_eq (S := jLineRing p) (jLineDisc p)
    (isUnit_jLineDisc_eval t) Polynomial.X).trans (by simp)

/-- `t ↦ jLineEval t` is injective. -/
theorem jLineEval_injective {N : ℕ} : Function.Injective (jLineEval (p := p) (N := N)) := by
  intro t t' h
  apply Subtype.ext
  rw [← jLineEval_X t, ← jLineEval_X t', h]

/-- Every ring homomorphism `F_p[T][1/(T (T - 1728))] → F_{p^N}` is `jLineEval t` for some
`t ∈ U(F_{p^N})`. -/
theorem jLineEval_surjective {N : ℕ} (φ : jLineRing p →+* GaloisField p N) :
    ∃ t : JPoint (p := p) N, jLineEval t = φ := by
  set x : jLineRing p := algebraMap (ZMod p)[X] (jLineRing p) Polynomial.X with hx
  have hu : IsUnit (φ (algebraMap (ZMod p)[X] (jLineRing p) (jLineDisc p))) :=
    (IsLocalization.Away.algebraMap_isUnit (jLineDisc p)).map φ
  have hu' : IsUnit (φ x * (φ x - 1728)) := by
    have : φ (algebraMap (ZMod p)[X] (jLineRing p) (jLineDisc p)) = φ x * (φ x - 1728) := by
      simp only [jLineDisc, map_mul, map_sub, map_ofNat]; rfl
    rwa [this] at hu
  have h0 : φ x ≠ 0 := fun h => by simp [h] at hu'
  have h1 : φ x ≠ 1728 := fun h => by simp [h] at hu'
  refine ⟨⟨φ x, h0, h1⟩, ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers (jLineDisc p)) ?_
  refine Polynomial.ringHom_ext' (RingHom.ext_zmod _ _) ?_
  have := jLineEval_X (⟨φ x, h0, h1⟩ : JPoint (p := p) N)
  simpa using this

end RamanujanPetersson
