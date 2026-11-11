/- Copied from newer Mathlib `Mathlib/RingTheory/LocalRing/ResidueField/Separable.lean`
   (Apache-2.0, Copyright (c) 2026 Xavier Roblot). -/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances

import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Ramification index one under separable residue fields

`Ideal.ramificationIdx_eq_one_iff_of_hasSeparableResidueFieldsAt`: when the residue field
extensions at `q` are separable (`Algebra.HasSeparableResidueFieldsAt`, defined in Mathlib), `q` has
ramification index one if and only if it is unramified. This is the statement of Mathlib's
`Ideal.ramificationIdx_eq_one_iff`, kept under the name the TauCeti files that import this module
use.
-/

@[expose] public section

open Ideal

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem ramificationIdx_eq_one_iff_of_hasSeparableResidueFieldsAt (q : Ideal S) [q.IsPrime]
    [Algebra.EssFiniteType R S] [Algebra.HasSeparableResidueFieldsAt R S (q.under R)] :
    q.ramificationIdx R = 1 ↔ Algebra.IsUnramifiedAt R q := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ramificationIdx_eq_one q R⟩
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff] at h
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have := Algebra.EssFiniteType.of_comp R Rp Sq
  suffices Algebra.FormallyUnramified Rp Sq from Algebra.FormallyUnramified.comp R Rp Sq
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
    ← Localization.AtPrime.map_eq_maximalIdeal, map_map, ← IsScalarTower.algebraMap_eq]
  exact ⟨Algebra.HasSeparableResidueFieldsAt.isSeparable' q, h⟩

end Ideal
