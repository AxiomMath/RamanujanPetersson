module

public import RamanujanPetersson.Gamma0.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimTower
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimGeom
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimFacts
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimSES
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.RationalCohomologyLevels

/-!
# The first cohomology of a fibre has dimension two

For a closed point `y` of `U_g` and a prime `ℓ ≠ p`, `H¹(E_ȳ, ℚ_ℓ)` has dimension `2` over `ℚ_ℓ`:
the geometric fibre is a smooth projective curve of genus one, so `H¹(E_ȳ, ℤ/n) ≅ (ℤ/n)²` for `n`
prime to `p` (Stacks Project, Tag 03RQ), and the transition maps of the inverse system
`H¹(E_ȳ, ℤ/ℓ^{m+1})` are surjective.

## Main results

* `finrank_rFibH1`: `dim H¹(E_ȳ, ℚ_ℓ) = 2` for `ℓ ≠ p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]
  (C : WeierstrassCurve (baseRing g)) [C.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For primes `ℓ ≠ p`, every power `ℓ ^ k` is a unit in a field of characteristic `p`. -/
theorem isUnit_pow_of_charP {K : Type} [Field K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [CharP K p] (h : ℓ ≠ p) (k : ℕ) : IsUnit ((ℓ ^ k : ℕ) : K) := by
  rw [isUnit_iff_ne_zero, Nat.cast_pow]
  refine pow_ne_zero _ fun h0 => h ?_
  rw [CharP.cast_eq_zero_iff K p] at h0
  exact ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h0).symm

/-- For a prime `ℓ ≠ p` and a closed point `y` of `U_g`, `H¹(E_ȳ, ℚ_ℓ) = rFibH1 C ℓ y` has
dimension `2` over `ℚ_[ℓ]`. -/
theorem finrank_rFibH1 [Fact (ℓ ≠ p)] (y : closedPoints (base g)) :
    Module.finrank ℚ_[ℓ] (rFibH1 C ℓ y) = 2 := by
  classical
  let K := AlgebraicClosure (rRes y)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (rRes y) K).injective p
  let Z := Stacks.Frobenius.fieldBaseChange (Over.mk (rFibHom C y)) K
  have hcurve := isCurve_geomFibreHom (C) y.1 K
  have hsm := smooth_geomFibreHom (C) y.1 K
  have hproj := isProjectiveVariety_geomFibreHom (C) y.1 K
  have hgen := genus_geomFibreHom (C) y.1 K
  haveI := Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale.{0, 0} Z
  haveI := IsGrothendieckAbelian.hasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1})
  have hfacts : ∀ (n : ℕ), IsUnit (n : K) →
      Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 1 ≃+ (Fin 2 → ZMod n)) ∧
      Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 2 ≃+ ZMod n) ∧
      ∀ q, 3 ≤ q → Subsingleton (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology
        AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod n)))) q) :=
    fun n hn => etaleH_constantZMod_genusOne K (geomFibreHom (C) y.1 K) hgen n hn
  let A := LAdicSheaf.geometricCompactlySupportedCohomologySystem (baseSite g) (rFibObj C y) ℓ
    (rFibHom C y) (CompactificationOf.ofProper _) K
    (LAdicSheaf.constantSystem (baseSite g) (rFibObj C y) ℓ) ((1 : ℕ) : ℤ)
  have hℓ : ℓ ≠ p := Fact.out
  have hunit : ∀ k : ℕ, IsUnit ((ℓ ^ k : ℕ) : K) := fun k => isUnit_pow_of_charP hℓ k
  have hunit1 : IsUnit ((ℓ : ℕ) : K) := by simpa using hunit 1
  have hcard2 : ∀ n : ℕ, IsUnit (n : K) → Nat.card (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology
      AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 2) = n := by
    intro n hn
    obtain ⟨e⟩ := (hfacts n hn).2.1
    have : NeZero n := ⟨fun h0 => by simp [h0] at hn⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have e : ∀ m : ℕ, A.obj (Opposite.op m) ≃+ (Fin 2 → ZMod (ℓ ^ (m + 1))) := fun m =>
    (Weil.geometricConstantLevelCohomologyAddEquiv (baseSite g) (rFibObj C y) ℓ (rFibHom C y) K 1
      m).trans (Classical.choice (hfacts (ℓ ^ (m + 1)) (hunit _)).1)
  have hT : ∀ m : ℕ, Function.Surjective (A.map (homOfLE (m.le_add_right 1)).op) := by
    intro m
    have hs := surjective_H_map_constant_zmodPow.{1, 0} (J := Z.smallEtaleTopology) ℓ m
      (hcard2 ℓ hunit1) (hcard2 _ (hunit _)) (hcard2 _ (hunit _))
      ((hfacts ℓ hunit1).2.2 3 le_rfl)
    intro z
    obtain ⟨d, hd⟩ := hs (Weil.geometricConstantLevelCohomologyAddEquiv (baseSite g)
      (rFibObj C y) ℓ (rFibHom C y) K 1 m z)
    refine ⟨(Weil.geometricConstantLevelCohomologyAddEquiv (baseSite g) (rFibObj C y) ℓ
      (rFibHom C y) K 1 (m + 1)).symm d, ?_⟩
    apply (Weil.geometricConstantLevelCohomologyAddEquiv (baseSite g) (rFibObj C y) ℓ
      (rFibHom C y) K 1 m).injective
    erw [Weil.geometricConstantLevelCohomologyAddEquiv_transition, AddEquiv.apply_symm_apply]
    exact hd
  exact finrank_rationalLimit_eq_two ℓ A e hT

end RamanujanPeterssonGeneral
