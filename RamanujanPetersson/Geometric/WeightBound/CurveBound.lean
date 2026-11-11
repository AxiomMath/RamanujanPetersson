module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBoundOfOpenAffineLine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroFirstProjectionProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFamilyNoPunctualSectionsCharNe

/-!
# Weil II for curves

Deligne's weight bound for curves (Weil II, 3.2.3), `WeilIICurveBound`, in universe `0`: first for
the affine curves with an open immersion into the affine line, then for all curves.

## Main results

* `weilIICurveBoundOpenAffineLine_zero`: the bound for open subsets of the affine line.
* `weilIICurveBound_zero`: the bound for curves.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology

namespace RamanujanPetersson

/-- The weight bound of Weil II for affine curves that are open in the affine line, in universe
`0`. -/
theorem weilIICurveBoundOpenAffineLine_zero : WeilIICurveBoundOpenAffineLine.{0} :=
  weilIICurveBoundOpenAffineLine_of_laumonInputs
    (laumonFibrePurityInput_of_absIrr' laumonFourierLineAbsIrrInput' laumonFourierLineLatticeInput)
    (laumonDegenerationFamilyInput_of_noPunctualSections
      (laumonFamilyNoPunctualSectionsInput'_of_levelZero'
        (laumonFamilyFlatLevelZeroVanishingInput'_of_firstProjection
          laumonFamilyFirstProjectionVanishingInput')))

/-- The weight bound of Weil II for curves (Deligne, Weil II 3.2.3), in universe `0`. -/
theorem weilIICurveBound_zero : WeilIICurveBound.{0} :=
  weilIICurveBound_of_openAffineLine weilIICurveBoundOpenAffineLine_zero

end RamanujanPetersson
