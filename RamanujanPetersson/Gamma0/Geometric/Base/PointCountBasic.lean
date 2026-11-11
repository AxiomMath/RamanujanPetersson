module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

/-!
# The points of `U_g(F_{p^n})` as ring homomorphisms

The evaluation `baseEval t : F_p[T][1/g] → F_{p^n}` at `t ∈ BPoint g n` sends `T` to `t`, and
`t ↦ baseEval t` is a bijection from `BPoint g n` onto the ring homomorphisms
`F_p[T][1/g] → F_{p^n}`.

## Main results

* `baseEval_injective`: `t ↦ baseEval t` is injective.
* `baseEval_surjective`: every ring homomorphism `F_p[T][1/g] → F_{p^n}` is some `baseEval t`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}

/-- `baseEval t` sends `T` to `t`. -/
theorem baseEval_X {n : ℕ} (t : BPoint g n) :
    baseEval t (algebraMap (ZMod p)[X] (baseRing g) Polynomial.X) = t.1 := by
  unfold baseEval
  exact (IsLocalization.Away.lift_eq (S := baseRing g) g
    (isUnit_eval_bPoint t) Polynomial.X).trans (by simp)

/-- `t ↦ baseEval t` is injective. -/
theorem baseEval_injective {n : ℕ} : Function.Injective (baseEval (g := g) (n := n)) := by
  intro t t' h
  apply Subtype.ext
  rw [← baseEval_X t, ← baseEval_X t', h]

/-- Every ring homomorphism `F_p[T][1/g] → F_{p^n}` is `baseEval t` for some `t ∈ BPoint g n`. -/
theorem baseEval_surjective {n : ℕ} (φ : baseRing g →+* GaloisField p n) :
    ∃ t : BPoint g n, baseEval t = φ := by
  set x : baseRing g := algebraMap (ZMod p)[X] (baseRing g) Polynomial.X with hx
  have hu : IsUnit (φ (algebraMap (ZMod p)[X] (baseRing g) g)) :=
    (IsLocalization.Away.algebraMap_isUnit g).map φ
  have hu' : IsUnit (g.eval₂ (algebraMap (ZMod p) (GaloisField p n)) (φ x)) := by
    have : φ (algebraMap (ZMod p)[X] (baseRing g) g) =
        g.eval₂ (algebraMap (ZMod p) (GaloisField p n)) (φ x) := by
      have h := congrArg (fun f : (ZMod p)[X] →+* GaloisField p n => f g)
        (show φ.comp (algebraMap (ZMod p)[X] (baseRing g)) =
          Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p n)) (φ x) from
          Polynomial.ringHom_ext' (RingHom.ext_zmod _ _) (by simp [hx]))
      simpa using h
    rwa [this] at hu
  refine ⟨⟨φ x, hu'.ne_zero⟩, ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
  refine Polynomial.ringHom_ext' (RingHom.ext_zmod _ _) ?_
  have := baseEval_X (⟨φ x, hu'.ne_zero⟩ : BPoint g n)
  simpa using this

end RamanujanPeterssonGeneral
