module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FrobeniusSplitting.SplitPoints

/-!
# Fixed points of a power of a Frobenius element and points over a finite extension

Let `c` be Frobenius data at a closed point `x` with finite residue field `κ(x)` of a connected
scheme `X`, `A` a finite étale cover and `K ⊇ κ(x)` a finite field with `#κ(x) ^ m` elements. Then
the fixed points of `c.element ^ m` on the fibre of `A` at the base point are as many as the lifts
`Spec K ⟶ A` of `Spec K ⟶ Spec κ(x) ⟶ X`.

## Main definitions

* `fixedElementPowEquiv`: the fixed points of `c.element ^ m` at the base point correspond to the
  fixed points of `c.localElement ^ m` at the geometric point of `c`.
* `fixedLiftsEquiv`: the lifts with values in an algebraic closure `Ω ⊇ κ` fixed by the `m`-th
  power of the Frobenius correspond to the lifts with values in a field with `#κ ^ m` elements.

## Main results

* `natCard_fixed_element_pow`: the fixed points of `c.element ^ m` on the fibre of `A` are as many
  as the lifts `Spec K ⟶ A` of `Spec K ⟶ Spec κ(x) ⟶ X`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace RamanujanPeterssonGeneral

variable {X : Scheme.{u}} [ConnectedSpace X] {base : GeometricPoint X} {x : closedPoints X}

/-- A power of the local Frobenius element acts by precomposition with the spectrum of the
corresponding power of the arithmetic Frobenius. -/
theorem localElement_pow_smul_coe (c : FrobeniusData base x) (A : FiniteEtaleOver X) (m : ℕ)
    (q : (finiteEtaleFiberFunctor c.geometricPoint).obj A) :
    ((c.localElement ^ m • q : (finiteEtaleFiberFunctor c.geometricPoint).obj A)).1 =
      Spec.map (CommRingCat.ofHom ((c.frobenius ^ m : c.closure ≃ₐ[X.residueField x.1] c.closure) :
        c.closure →+* c.closure)) ≫ q.1 := by
  induction m generalizing q with
  | zero =>
    simp only [pow_zero, one_smul]
    have h : Spec.map (CommRingCat.ofHom ((1 : c.closure ≃ₐ[X.residueField x.1] c.closure) :
        c.closure →+* c.closure)) = 𝟙 (Spec (.of c.closure)) := by
      rw [← Spec.map_id]
      rfl
    rw [h]
    exact (Category.id_comp q.1).symm
  | succ m ih =>
    rw [pow_succ, mul_smul, ih]
    change _ ≫ ((c.localElement.asIso.app A).hom q).1 = _
    rw [FrobeniusData.localElement_app_apply]
    have h : Spec.map (CommRingCat.ofHom ((c.frobenius ^ m : c.closure ≃ₐ[X.residueField x.1]
        c.closure) : c.closure →+* c.closure)) ≫
        Spec.map (CommRingCat.ofHom (c.frobenius : c.closure →+* c.closure)) =
        Spec.map (CommRingCat.ofHom ((c.frobenius ^ (m + 1) : c.closure ≃ₐ[X.residueField x.1]
        c.closure) : c.closure →+* c.closure)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q.1) h)

/-- Transport along the path `c.path` identifies the fixed points of `c.element ^ m` on the fibre
of `A` at `base` with the fixed points of `c.localElement ^ m` on the fibre of `A` at
`c.geometricPoint`. -/
def fixedElementPowEquiv (c : FrobeniusData base x) (A : FiniteEtaleOver X) (m : ℕ) :
    {z : (finiteEtaleFiberFunctor base).obj A // c.element ^ m • z = z} ≃
      {q : (finiteEtaleFiberFunctor c.geometricPoint).obj A // c.localElement ^ m • q = q} :=
  (c.path.app A).toEquiv.symm.subtypeEquiv (fun z => by
    have h : c.element ^ m • z = c.path.hom.app A ((c.localElement ^ m).asIso.app A |>.hom
        (c.path.inv.app A z)) := by
      have := Stacks.FundamentalGroup.conjAut_app_apply_inv c.path (c.localElement ^ m) A z
      have he : c.element ^ m = etaleFundamentalGroupMulEquiv c.path (c.localElement ^ m) :=
        (map_pow (etaleFundamentalGroupMulEquiv c.path) _ _).symm
      rw [he]
      exact this
    have hz : z = c.path.hom.app A (c.path.inv.app A z) := by simp
    change c.element ^ m • z = z ↔ c.localElement ^ m • c.path.inv.app A z = c.path.inv.app A z
    rw [h]
    constructor
    · intro h1
      apply (c.path.app A).toEquiv.injective
      exact h1.trans hz
    · intro h1
      exact (congrArg (c.path.hom.app A) h1).trans hz.symm)

section Generic

variable {κ : Type u} [Field κ] [Fintype κ] {Ω : Type u} [Field Ω] [Algebra κ Ω]
  [Algebra.IsAlgebraic κ Ω]

/-- The `m`-th power of the arithmetic Frobenius is the `#κ ^ m`-th power map. -/
theorem frobeniusAlgEquivOfAlgebraic_pow_apply (m : ℕ) (a : Ω) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω ^ m : Ω ≃ₐ[κ] Ω) a =
      a ^ (Fintype.card κ ^ m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, AlgEquiv.mul_apply]
    have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω a = a ^ Fintype.card κ :=
      congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic κ Ω) a
    rw [ih, h1, ← pow_mul, ← pow_succ']

/-- For a morphism `j : Spec κ ⟶ X` from a finite field, an algebraically closed algebraic
extension `Ω` of `κ` and a finite extension `K` of `κ` with `#κ ^ m` elements, the lifts to `A` of
`Spec Ω ⟶ Spec κ ⟶ X` that are fixed by the `m`-th power of the arithmetic Frobenius of `Ω`
correspond to the lifts to `A` of `Spec K ⟶ Spec κ ⟶ X`. -/
def fixedLiftsEquiv (A : FiniteEtaleOver X) (j : Spec (.of κ) ⟶ X) [IsAlgClosed Ω] (m : ℕ)
    (K : Type u) [Field K] [Fintype K] [Algebra κ K] (hQ : Fintype.card K = Fintype.card κ ^ m) :
    {q : A.lifts (Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ j) //
      Spec.map (CommRingCat.ofHom
        ((FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω ^ m : Ω ≃ₐ[κ] Ω) : Ω →+* Ω)) ≫ q.1 =
          q.1} ≃
      A.lifts (Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ j) := by
  have : Module.Finite κ K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic κ K := Algebra.IsAlgebraic.of_finite _ _
  let ι : K →ₐ[κ] Ω := IsAlgClosed.lift
  set τ : Ω →ₐ[κ] Ω := (FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω ^ m : Ω ≃ₐ[κ] Ω).toAlgHom
    with hτdef
  have hj : ∀ a : K, τ (ι a) = ι a := fun a => by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω ^ m : Ω ≃ₐ[κ] Ω) (ι a) = ι a
    rw [frobeniusAlgEquivOfAlgebraic_pow_apply, ← hQ, ← map_pow, FiniteField.pow_card]
  have hτ : ∀ a : Ω, τ a = a → a ∈ Set.range ι := fun a ha => by
    have ha' : a ^ Fintype.card K = a := by
      rw [hQ, ← frobeniusAlgEquivOfAlgebraic_pow_apply]
      exact ha
    exact mem_range_of_pow_card_eq ι.toRingHom ha'
  have e2 : {q : A.lifts (Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ j) //
      Spec.map (CommRingCat.ofHom
        ((FiniteField.frobeniusAlgEquivOfAlgebraic κ Ω ^ m : Ω ≃ₐ[κ] Ω) : Ω →+* Ω)) ≫ q.1 =
          q.1} ≃
      {t : fieldValuedPoints (pullback.snd A.hom j) Ω //
        fieldValuedPointsPrecomp (pullback.snd A.hom j) τ t = t} :=
    (liftsEquivFieldValuedPoints A j Ω).subtypeEquiv (fun q => by
      constructor
      · intro h
        refine Subtype.ext (pullback.hom_ext ?_ ?_)
        · change (Spec.map _ ≫ pullback.lift q.1 _ _) ≫ pullback.fst A.hom j =
            pullback.lift q.1 _ _ ≫ pullback.fst A.hom j
          rw [Category.assoc, pullback.lift_fst]
          exact h
        · change (Spec.map _ ≫ pullback.lift q.1 _ _) ≫ pullback.snd A.hom j =
            pullback.lift q.1 _ _ ≫ pullback.snd A.hom j
          rw [Category.assoc, pullback.lift_snd, ← Spec.map_comp]
          congr 2
          ext a
          exact τ.commutes a
      · intro h
        have h1 := congrArg (fun t : fieldValuedPoints (pullback.snd A.hom j) Ω =>
          t.1 ≫ pullback.fst A.hom j) h
        change (Spec.map _ ≫ pullback.lift q.1 _ _) ≫ pullback.fst A.hom j =
            pullback.lift q.1 _ _ ≫ pullback.fst A.hom j at h1
        rw [Category.assoc, pullback.lift_fst] at h1
        exact h1)
  exact e2.trans ((fixedFieldValuedPointsEquiv (pullback.snd A.hom j) ι τ hj hτ).symm.trans
    (liftsEquivFieldValuedPoints A j K).symm)

end Generic

/-- **Fixed points of a power of a Frobenius element.** If `K ⊇ κ(x)` is a finite field with
`#κ(x) ^ m` elements, the fixed points of `c.element ^ m` on the fibre at the base point are as
many as the lifts `Spec K ⟶ A` of `Spec K ⟶ Spec κ(x) ⟶ X`. -/
theorem natCard_fixed_element_pow (c : FrobeniusData base x) (A : FiniteEtaleOver X) (m : ℕ)
    (K : Type u) [Field K] [Finite K] [Algebra (X.residueField x.1) K]
    (hK : Nat.card K = Nat.card (X.residueField x.1) ^ m) :
    Nat.card {z : (finiteEtaleFiberFunctor base).obj A // c.element ^ m • z = z} =
      Nat.card (A.lifts (Spec.map (CommRingCat.ofHom
        (algebraMap (X.residueField x.1) K)) ≫ X.fromSpecResidueField x.1)) := by
  have : Finite (X.residueField x.1) := c.finite_residueField
  let _ : Fintype (X.residueField x.1) := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  have hQ : Fintype.card K = Fintype.card (X.residueField x.1) ^ m := by
    rw [← Nat.card_eq_fintype_card, hK, Nat.card_eq_fintype_card]
  refine Nat.card_congr ((fixedElementPowEquiv c A m).trans ?_)
  refine Equiv.trans ?_ (fixedLiftsEquiv (κ := X.residueField x.1) (Ω := c.closure) A
    (X.fromSpecResidueField x.1) m K hQ)
  refine Equiv.subtypeEquiv
    ⟨fun q => ⟨q.1, q.2⟩, fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩ (fun q => ?_)
  have h := localElement_pow_smul_coe c A m q
  constructor
  · intro hq
    have := congrArg Subtype.val hq
    exact (h.symm.trans this)
  · intro hq
    exact Subtype.ext (h.trans hq)

end RamanujanPeterssonGeneral
