module

public import RamanujanPetersson.EllipticSums
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineBasicOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport

/-!
# The `j`-line `U = A¹ ∖ {0, 1728}` over `F_p`

## Main definitions

* `jLineRing p = F_p[T][1/(T (T - 1728))]`, `jLine p = Spec (jLineRing p)`, the structure morphism
  `jLineHom p : jLine p ⟶ Spec F_p`, the big étale site `jLineSite p` containing it, and
  `jLineObj p : (jLineSite p).Scheme`.
* `jLineBase p`: a geometric base point of `U`.
* `JPoint N`: the points `t ∈ F_{p^N}` of `U`, that is, `t ≠ 0, 1728`.
* `jLineClosed t`: the closed point of `U` below `t ∈ U(F_{p^N})` (the kernel of `T ↦ t`), and
  `jLineFrob t = Fr_y ^ (N / deg y)`, its Frobenius element in `π₁(U)`.

## Main results

* `connectedSpace_jLine`, `isNoetherian_jLine`: `U` is connected and Noetherian.
* `smoothOfRelativeDimension_jLineHom`, `locallyOfFiniteType_jLineHom`, `quasiCompact_jLineHom`,
  `isSeparated_jLineHom`: `U → Spec F_p` is smooth of relative dimension one, locally of finite
  type, quasi-compact and separated.
* `jLinePt_mem_closedPoints`: the point of `U` below `t ∈ U(F_{p^N})` is closed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable (p : ℕ) [Fact p.Prime]

/-- `T (T - 1728) ∈ F_p[T]`. -/
abbrev jLineDisc : (ZMod p)[X] := Polynomial.X * (Polynomial.X - 1728)

/-- `F_p[T][1/(T (T - 1728))]`. -/
abbrev jLineRing : Type := Localization.Away (jLineDisc p)

/-- `U = A¹ ∖ {0, 1728}` over `F_p`. -/
abbrev jLine : Scheme := Spec (.of (jLineRing p))

/-- The structure morphism `U ⟶ Spec F_p`. -/
abbrev jLineHom : jLine p ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (jLineRing p)))

/-- The big étale site containing `U`. -/
abbrev jLineSite : BigEtaleSite.{0} := BigEtaleSite.containing (jLine p)

/-- `U` as an object of `jLineSite p`. -/
abbrev jLineObj : (jLineSite p).Scheme := ⟨jLine p, BigEtaleSite.contains_containing _⟩

/-- `T (T - 1728) ≠ 0` in `F_p[T]`. -/
theorem jLineDisc_ne_zero : jLineDisc p ≠ 0 := by
  refine mul_ne_zero Polynomial.X_ne_zero ?_
  have : (1728 : (ZMod p)[X]) = C 1728 := (map_ofNat C 1728).symm
  rw [this]; exact Polynomial.X_sub_C_ne_zero _

/-- `F_p[T][1/(T (T - 1728))]` is a domain. -/
instance isDomain_jLineRing : IsDomain (jLineRing p) :=
  Stacks.GenericFiniteEtale.isDomain_away (ZMod p) (jLineDisc_ne_zero p)

/-- `U` is connected. -/
instance connectedSpace_jLine : ConnectedSpace (jLine p) := inferInstance

/-- `U` is Noetherian. -/
instance isNoetherian_jLine : IsNoetherian (jLine p) := inferInstance

/-- `U → Spec F_p` is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_jLineHom : SmoothOfRelativeDimension 1 (jLineHom p) :=
  Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_away (ZMod p) (jLineDisc p)

/-- `U → Spec F_p` is smooth. -/
instance smooth_jLineHom : Smooth (jLineHom p) := SmoothOfRelativeDimension.smooth 1 _

/-- `U → Spec F_p` is locally of finite type. -/
instance locallyOfFiniteType_jLineHom : LocallyOfFiniteType (jLineHom p) := inferInstance

/-- `U → Spec F_p` is quasi-compact. -/
instance quasiCompact_jLineHom : QuasiCompact (jLineHom p) := inferInstance

/-- `U → Spec F_p` is separated. -/
instance isSeparated_jLineHom : IsSeparated (jLineHom p) := inferInstance

/-- A geometric base point of `U`. -/
def jLineBase : GeometricPoint (jLine p) :=
  (jLine p).algClosedPoint (Classical.arbitrary _)

/-- `#F_p = p ^ 1`. -/
theorem jLine_card : Fintype.card (ZMod p) = p ^ 1 := by simp

variable {p}

/-- The points `t ∈ F_{p^N}` of `U`: `t ≠ 0, 1728`. -/
abbrev JPoint (N : ℕ) : Type := {t : GaloisField p N // t ≠ 0 ∧ t ≠ 1728}

/-- `t (t - 1728)` is a unit in `F_{p^N}` for `t ∈ U(F_{p^N})`. -/
theorem isUnit_jLineDisc_eval {N : ℕ} (t : JPoint (p := p) N) :
    IsUnit ((jLineDisc p).eval₂ (algebraMap (ZMod p) (GaloisField p N)) t.1) := by
  have h1 : (1728 : GaloisField p N) = algebraMap (ZMod p) (GaloisField p N) 1728 := (map_ofNat _ 1728).symm
  have h2 : t.1 - 1728 ≠ 0 := sub_ne_zero.2 t.2.2
  simp only [jLineDisc, eval₂_mul, eval₂_X, eval₂_sub]
  rw [show (1728 : (ZMod p)[X]) = C 1728 from (map_ofNat C 1728).symm, eval₂_C, ← h1]
  exact (isUnit_iff_ne_zero.2 (mul_ne_zero t.2.1 h2))

/-- The evaluation `F_p[T][1/(T (T-1728))] → F_{p^N}`, `T ↦ t`. -/
def jLineEval {N : ℕ} (t : JPoint (p := p) N) : jLineRing p →+* GaloisField p N :=
  IsLocalization.Away.lift (jLineDisc p)
    (g := Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p N)) t.1)
    (isUnit_jLineDisc_eval t)

/-- The point of `U` below `t ∈ U(F_{p^N})`: the kernel of `T ↦ t`. -/
def jLinePt {N : ℕ} (t : JPoint (p := p) N) : jLine p :=
  ⟨RingHom.ker (jLineEval t), RingHom.ker_isPrime _⟩

/-- The point of `U` below `t ∈ U(F_{p^N})` is closed. -/
theorem jLinePt_mem_closedPoints {N : ℕ} (t : JPoint (p := p) N) :
    jLinePt t ∈ closedPoints (jLine p) := by
  haveI : Finite (GaloisField p N) := inferInstance
  haveI : (RingHom.ker (jLineEval t)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (jLineEval t)).IsMaximal := by
    haveI : IsDomain (jLineRing p ⧸ RingHom.ker (jLineEval t)) :=
      Ideal.Quotient.isDomain _
    haveI : Finite (jLineRing p ⧸ RingHom.ker (jLineEval t)) :=
      Finite.of_injective _ (RingHom.kerLift_injective (jLineEval t))
    haveI := Fintype.ofFinite (jLineRing p ⧸ RingHom.ker (jLineEval t))
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal ⟨_, ‹_›⟩).2 hmax

/-- The closed point below `t ∈ U(F_{p^N})`. -/
def jLineClosed {N : ℕ} (t : JPoint (p := p) N) : closedPoints (jLine p) :=
  ⟨jLinePt t, jLinePt_mem_closedPoints t⟩

/-- The Frobenius element of `π₁(U)` at `t ∈ U(F_{p^N})`: `Fr_y ^ (N / deg y)`, where `y` is the
closed point below `t` and `Fr_y` its geometric Frobenius (`geometricFrobeniusFamily`). -/
def jLineFrob {N : ℕ} (t : JPoint (p := p) N) : EtaleFundamentalGroup (jLine p) (jLineBase p) :=
  geometricFrobeniusFamily (jLineHom p) (jLineBase p) (jLineClosed t) ^
    (N / residueDegree (jLineHom p) (jLinePt t))

end RamanujanPetersson
