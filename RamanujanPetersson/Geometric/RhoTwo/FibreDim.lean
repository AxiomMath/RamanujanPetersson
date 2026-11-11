module

public import RamanujanPetersson.Geometric.RhoTwo.Fibre
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimTower
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimGeom
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimFacts
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimSES
public import RamanujanPetersson.Weil.AlgebraicGeometry.EtaleCohomology.Trace.RationalCohomologyLevels

/-!
# `dim H¹(E_ȳ, ℚ_ℓ) = 2`

For a closed point `y` of `U` and a prime `ℓ ≠ p`, `H¹(E_ȳ, ℚ_ℓ)` has dimension `2`. It is
`ℚ_ℓ ⊗ lim_m H¹(E_κ̄, ℤ/ℓ^{m+1})`. Since `E_κ̄` is a smooth projective curve of genus `1`,
`H¹(E_κ̄, ℤ/n) ≅ (ℤ/n)²` for `n` invertible in `κ̄` (Stacks, Tag 03RQ), and the transition maps
`H¹(ℤ/ℓ^{m+2}) → H¹(ℤ/ℓ^{m+1})` are surjective (by the long exact sequence, with `H⁰ = ℤ/ℓ^·` and
`H² = ℤ/ℓ^·`), so the limit is `ℤ_ℓ²`.

## Main results

* `finrank_jFibH1`: `dim H¹(E_ȳ, ℚ_ℓ) = 2`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- For primes `ℓ ≠ p`, `ℓ^k` is invertible in a field of characteristic `p`. -/
theorem isUnit_pow_of_charP {K : Type} [Field K] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [CharP K p] (h : ℓ ≠ p) (k : ℕ) : IsUnit ((ℓ ^ k : ℕ) : K) := by
  rw [isUnit_iff_ne_zero, Nat.cast_pow]
  refine pow_ne_zero _ fun h0 => h ?_
  rw [CharP.cast_eq_zero_iff K p] at h0
  exact ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h0).symm

/-- For a prime `ℓ ≠ p` and a closed point `y` of `U`, `dim_{ℚ_ℓ} H¹(E_ȳ, ℚ_ℓ) = 2`. -/
theorem finrank_jFibH1 [Fact (ℓ ≠ p)] (y : closedPoints (jLine p)) :
    Module.finrank ℚ_[ℓ] (jFibH1 ℓ y) = 2 := by
  classical
  let K := AlgebraicClosure (jRes y)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (jRes y) K).injective p
  let Z := Stacks.Frobenius.fieldBaseChange (Over.mk (jFibHom y)) K
  have hcurve := isCurve_geomFibreHom (jFamCurve p) y.1 K
  have hsm := smooth_geomFibreHom (jFamCurve p) y.1 K
  have hproj := isProjectiveVariety_geomFibreHom (jFamCurve p) y.1 K
  have hgen := genus_geomFibreHom (jFamCurve p) y.1 K
  haveI := Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale.{0, 0} Z
  haveI := IsGrothendieckAbelian.hasExt.{1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{1})
  have hfacts : ∀ (n : ℕ), IsUnit (n : K) →
      Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 1 ≃+ (Fin 2 → ZMod n)) ∧
      Nonempty (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{1}).obj
        (AddCommGrpCat.of (ULift.{1} (ZMod n)))) 2 ≃+ ZMod n) ∧
      ∀ q, 3 ≤ q → Subsingleton (Sheaf.H.{1} ((constantSheaf Z.smallEtaleTopology
        AddCommGrpCat.{1}).obj (AddCommGrpCat.of (ULift.{1} (ZMod n)))) q) :=
    fun n hn => etaleH_constantZMod_genusOne K (geomFibreHom (jFamCurve p) y.1 K) hgen n hn
  let A := LAdicSheaf.geometricCompactlySupportedCohomologySystem (jLineSite p) (jFibObj y) ℓ
    (jFibHom y) (CompactificationOf.ofProper _) K
    (LAdicSheaf.constantSystem (jLineSite p) (jFibObj y) ℓ) ((1 : ℕ) : ℤ)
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
    (Weil.geometricConstantLevelCohomologyAddEquiv (jLineSite p) (jFibObj y) ℓ (jFibHom y) K 1
      m).trans (Classical.choice (hfacts (ℓ ^ (m + 1)) (hunit _)).1)
  have hT : ∀ m : ℕ, Function.Surjective (A.map (homOfLE (m.le_add_right 1)).op) := by
    intro m
    have hs := surjective_H_map_constant_zmodPow.{1, 0} (J := Z.smallEtaleTopology) ℓ m
      (hcard2 ℓ hunit1) (hcard2 _ (hunit _)) (hcard2 _ (hunit _))
      ((hfacts ℓ hunit1).2.2 3 le_rfl)
    intro z
    obtain ⟨d, hd⟩ := hs (Weil.geometricConstantLevelCohomologyAddEquiv (jLineSite p)
      (jFibObj y) ℓ (jFibHom y) K 1 m z)
    refine ⟨(Weil.geometricConstantLevelCohomologyAddEquiv (jLineSite p) (jFibObj y) ℓ
      (jFibHom y) K 1 (m + 1)).symm d, ?_⟩
    apply (Weil.geometricConstantLevelCohomologyAddEquiv (jLineSite p) (jFibObj y) ℓ
      (jFibHom y) K 1 m).injective
    erw [Weil.geometricConstantLevelCohomologyAddEquiv_transition, AddEquiv.apply_symm_apply]
    exact hd
  exact finrank_rationalLimit_eq_two ℓ A e hT

end RamanujanPetersson
