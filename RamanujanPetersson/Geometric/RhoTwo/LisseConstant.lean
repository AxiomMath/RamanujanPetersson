module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroDegreeZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseFiniteLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.ConstantSheafModuleDictionary
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.ConstantSheafModuleDictionaryEtaleSite

/-!
# The constant `ℓ`-adic sheaf: level zero of the flat model is locally constant of finite type

The levels of the constant `ℓ`-adic sheaf are finite locally constant; for an `ℓ`-adic sheaf whose
levels are finite locally constant, the levels of its torsion-free model are locally constant of
finite type as sheaves of `ℤ_ℓ`-modules on Mathlib's small étale site.

## Main results

* `isFiniteLocallyConstant_level_constantSystem`: the levels of the constant `ℓ`-adic sheaf are
  finite locally constant.
* `isFiniteTypeLocallyConstant_padicTower_torsionFreeModel_of_levels`: the levels of the
  torsion-free model are locally constant of finite type.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower AlgebraicGeometry
  AlgebraicGeometry.SmallEtale Stacks.ConstantSheaf Stacks.EtaleCohomology
  Stacks.EtaleCohomology.LAdicSheaf

universe u

namespace RamanujanPetersson

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {ℓ : ℕ}

variable [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
  ((smallEtaleBaseChange B f).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [Fact ℓ.Prime] [IsNoetherian X.1] [CompactSpace X.obj] [QuasiSeparatedSpace X.obj]

/-- The levels of the constant ℓ-adic sheaf are finite locally constant. -/
theorem isFiniteLocallyConstant_level_constantSystem (n : ℕ) :
    IsFiniteLocallyConstant (SmallEtale.topology B X.1 X.property)
      ((LAdicSheaf.constantSystem B X ℓ).level n) := by
  let E := SmallEtale.sheafEquiv B X.1 X.property (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
  let M := ModuleCat.of (ZMod (ℓ ^ (n + 1))) (ULift.{u + 1} (ZMod (ℓ ^ (n + 1))))
  haveI : Finite (ZMod (ℓ ^ (n + 1))) := inferInstance
  have h := isFiniteLocallyConstant_constantSheafModule B X (ZMod (ℓ ^ (n + 1))) M
  exact Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _
    ((E.unitIso.app ((LAdicSheaf.constantSystem B X ℓ).level n)) ≪≫
      E.inverse.mapIso (LAdicSheaf.etaleLevelConstantSystemIso B X ℓ n) ≪≫
      sheafEquivInverseConstantSheafModuleIso B X _ M).symm (hF := h)

/-- Level zero of the flat model of `F`, on underlying abelian sheaves, is finite locally constant
as soon as the levels of `F` are. -/
theorem isFiniteLocallyConstant_underlying_torsionFreeModel_of_levels
    (F : LAdicSheaf.{u, u + 1} B X ℓ)
    (hfin : ∀ m, IsFiniteLocallyConstant (SmallEtale.topology B X.1 X.property) (F.level m))
    (N n : ℕ) :
    IsFiniteLocallyConstant (SmallEtale.topology B X.1 X.property)
      (underlyingLAdicLevel B X ℓ (torsionFreeModel F N) n) := by
  let P := isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
    (SmallEtale.topology B X.1 X.property)
  have : P.IsWeakSerreClass :=
    SmallEtale.isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf B X.1 X.property
  have h : P (underlyingLAdicLevel B X ℓ F (N + n)) :=
    (isFiniteLocallyConstant_moduleSheaf_iff_forget₂ _ _ _).1 (hfin (N + n))
  have hc : P (cokernel ((ℓ ^ N) • 𝟙 (underlyingLAdicLevel B X ℓ F (N + n)))) :=
    P.prop_cokernel _ h h
  exact P.prop_of_iso (torsionFreeModelLevelIso F N n).symm (P.prop_kernel _ h hc)

/-- The levels of the torsion-free model are locally constant of finite type as sheaves of
`ℤ_ℓ`-modules on Mathlib's small étale site, as soon as the levels of `F` are finite locally
constant. -/
theorem isFiniteTypeLocallyConstant_padicTower_torsionFreeModel_of_levels
    (F : LAdicSheaf.{u, u + 1} B X ℓ)
    (hfin : ∀ m, IsFiniteLocallyConstant (SmallEtale.topology B X.1 X.property) (F.level m))
    (N n : ℕ) :
    IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] X.1.smallEtaleTopology
      (towerObj (LAdicSheaf.padicTower B X ℓ (torsionFreeModel F N)) n) := by
  let J := SmallEtale.topology B X.1 X.property
  letI hWn : ∀ V, HasWeakSheafify (J.over V) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
    fun V => ‹∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))› n X V
  haveI : J.HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) AddCommGrpCat.{u + 1}) :=
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} _ _
  haveI : ∀ V, (J.over V).HasSheafCompose
      (forget₂ (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) AddCommGrpCat.{u + 1}) := fun V =>
    Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} _ _
  have h₀ : IsFiniteLocallyConstant J ((torsionFreeModel F N).level n) :=
    (isFiniteLocallyConstant_moduleSheaf_iff_forget₂ _ _ _).2
      (isFiniteLocallyConstant_underlying_torsionFreeModel_of_levels F hfin N n)
  have h₁ : IsFiniteTypeLocallyConstant.{u + 1} (ZMod (ℓ ^ (n + 1))) J
      ((torsionFreeModel F N).level n) :=
    isFiniteTypeLocallyConstant_of_isFiniteLocallyConstant_forget.{u + 1, u, u + 1}
      J _ _ ((isFiniteLocallyConstant_moduleSheaf_iff_forget₂ _ _ _).1 h₀)
  have h₂ : IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] J
      (LAdicSheaf.padicLevel B X ℓ (torsionFreeModel F N) n) :=
    isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm.{u + 1}
      (PadicInt.toZModPow (n + 1)) J (fun E hE => by
        rw [ModuleCat.isFG_iff] at hE ⊢
        haveI hE' : Finite E := Module.finite_of_finite (ZMod (ℓ ^ (n + 1)))
        haveI : Finite ((ModuleCat.restrictScalars.{u + 1} (PadicInt.toZModPow (n + 1))).obj E) :=
          hE'
        exact Module.Finite.of_finite) _ h₁
  exact (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X ℤ_[ℓ] _).2 h₂

/-- A sheaf of `Λ`-modules killed by `n` has stalks killed by `n`. -/
theorem stalk_nsmul_eq_zero {Y : Scheme.{u}} {Λ : Type} [Ring Λ] (M : EtaleModules.{u, 0} Λ Y)
    (n : ℕ) (h : n • 𝟙 M = 0) (x : GeometricPoint Y)
    (a : (smallEtaleStalkAb x.hom).obj ((etaleModuleForget Λ Y).obj M)) : n • a = 0 := by
  have := congrArg (fun f => ((smallEtaleStalkAb x.hom).map ((etaleModuleForget Λ Y).map f)).hom a) h
  simpa using this

/-- Every geometric point of a scheme over `Spec F_p` has a residue field of characteristic `p`. -/
theorem ringChar_residueField_of_hom (p : ℕ) [Fact p.Prime] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of (ZMod p))) (x : GeometricPoint X) : ringChar x.residueField = p := by
  let φ : ZMod p →+* x.residueField := (Spec.preimage (x.hom ≫ g)).hom
  have h : ((p : ℕ) : x.residueField) = 0 := by
    rw [← map_natCast φ p, ZMod.natCast_self, map_zero]
  exact CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h

end RamanujanPetersson
