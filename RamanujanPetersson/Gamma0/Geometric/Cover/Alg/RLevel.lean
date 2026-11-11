module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.FibreCount
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Points

/-!
# The level polynomials over `R = F_p[T][1/Δ]`

For `F = five` or `F = seven`, `N₀ ∣ N` and `p ∤ N`, with `M = N / N₀`: the polynomials
`F.levPhi M = Φ_M` and `F.levG m c = Φ_m - c ΨSq_m` over `R` are monic, the image of `Φ_M` in every
field is separable, `Φ_{M/ℓ} - c ΨSq_{M/ℓ}` divides `Φ_M` when `c` is the `x`-coordinate of
`ℓ' • (0, 0)`, and at `t ∈ U(F_{pⁿ})` the level count `F.levelCount N t` is the number of good
roots of `Φ_M` on the fibre.

## Main results

* `separable_map_levPhi`: `Φ_M` is separable at every field-valued point.
* `levG_dvd_levPhi`: `Φ_{M/ℓ} - c ΨSq_{M/ℓ}` divides `Φ_M` over `R`.
* `levelCount_eq_goodRoots`: the level count as a number of good roots.
* `exists_goodRoot_alg`: a good root exists at some field-valued point.
-/

@[expose] public noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] (F : TateFamily p) [Fact (F.disc ≠ 0)]

open TateFamily

/-- A field receiving `F_p[T][1/Δ]` has characteristic `p`. -/
theorem charP_of_ringHom {L : Type} [Field L] (ν : baseRing F.disc →+* L) : CharP L p :=
  charP_of_injective_ringHom (f := ν.comp (algebraMap (ZMod p) (baseRing F.disc)))
    (RingHom.injective _) p

/-- If `p ∤ N`, then `N ≠ 0` in every field receiving `F_p[T][1/Δ]`. -/
theorem cast_ne_zero_of_ringHom {L : Type} [Field L] (ν : baseRing F.disc →+* L) {N : ℕ}
    (hpN : ¬ p ∣ N) : (N : L) ≠ 0 := by
  haveI := charP_of_ringHom F ν
  intro h
  exact hpN ((CharP.cast_eq_zero_iff L p N).mp h)

/-- `F.levPhi M` is monic for `M ≠ 0`. -/
theorem levPhi_monic (M : ℕ) (hM : M ≠ 0) : (F.levPhi M).Monic := by
  simpa [TateFamily.levPhi] using F.curve.monic_Φ_sub_C_mul_ΨSq (M : ℤ) 0

/-- `F.levG m c` is monic. -/
theorem levG_monic (m : ℕ) (c : baseRing F.disc) : (F.levG m c).Monic :=
  F.curve.monic_Φ_sub_C_mul_ΨSq (m : ℤ) c

/-- The image of `F.levPhi M` under `ν` is the division polynomial `Φ_M` of the fibre at `ν`. -/
theorem map_levPhi {L : Type} [Field L] (ν : baseRing F.disc →+* L) (M : ℕ) :
    (F.levPhi M).map ν = (tnf (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b))).Φ (M : ℤ) := by
  rw [TateFamily.levPhi, ← WeierstrassCurve.map_Φ, F.curve_map_eq]
  rfl

/-- The image of `F.levG m c` under `ν` is `Φ_m - ν(c) ΨSq_m` for the fibre at `ν`. -/
theorem map_levG {L : Type} [Field L] (ν : baseRing F.disc →+* L) (m : ℕ) (c : baseRing F.disc) :
    (F.levG m c).map ν = (tnf (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b))).Φ (m : ℤ) -
      C (ν c) * (tnf (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b))).ΨSq (m : ℤ) := by
  rw [TateFamily.levG, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    ← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq, F.curve_map_eq]
  rfl

/-- For `F = five` or `F = seven`, `N₀` is prime. -/
theorem N₀_prime (hF : F = five ∨ F = seven) : F.N₀.Prime := by
  rcases hF with rfl | rfl <;> norm_num [five, seven]

/-- For `F = five` or `F = seven`, `N₀ ≠ 2`. -/
theorem N₀_ne_two (hF : F = five ∨ F = seven) : F.N₀ ≠ 2 := by
  rcases hF with rfl | rfl <;> norm_num [five, seven]

/-- For `F = five` or `F = seven`, `N₀ ∣ N` and `p ∤ N`, the image of `F.levPhi (N / N₀)` under
every ring homomorphism to a field is separable. -/
theorem separable_map_levPhi (hF : F = five ∨ F = seven) (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    {L : Type} [Field L] (ν : baseRing F.disc →+* L) :
    ((F.levPhi (N / F.N₀)).map ν).Separable := by
  classical
  rw [map_levPhi]
  exact separable_Φ_level _ _ (F.fibreAt_Δ ν) F.N₀ (N₀_prime F hF) (N₀_ne_two F hF)
    (F.addOrderOf_originAt hF ν) N hN (cast_ne_zero_of_ringHom F ν hpN)

/-- For `F = five` or `F = seven`, `N₀ ∣ N`, `p ∤ N`, `ℓ ∈ badPrimes N₀ N`, and `c` with
`ν c = x(ℓ' • (0, 0))` at every field-valued point `ν` (`ℓ' = invMod ℓ N₀`),
`F.levG (N / N₀ / ℓ) c` divides `F.levPhi (N / N₀)`. -/
theorem levG_dvd_levPhi (hF : F = five ∨ F = seven) (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    (ℓ : ℕ) (hℓ : ℓ ∈ badPrimes F.N₀ N) (c : baseRing F.disc)
    (hc : ∀ (L : Type) [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L),
      ν c = Point.xCoord (invMod ℓ F.N₀ • F.originAt ν)) :
    F.levG (N / F.N₀ / ℓ) c ∣ F.levPhi (N / F.N₀) := by
  classical
  have hmon := levG_monic F (N / F.N₀ / ℓ) c
  have hz : F.levPhi (N / F.N₀) %ₘ F.levG (N / F.N₀ / ℓ) c = 0 := by
    ext k
    rw [coeff_zero]
    by_contra hk
    obtain ⟨n, -, t, ht⟩ := exists_bPoint_baseEval_ne_zero _ hk
    apply ht
    have hdv : (F.levG (N / F.N₀ / ℓ) c).map (baseEval t) ∣ (F.levPhi (N / F.N₀)).map (baseEval t) := by
      rw [map_levG, map_levPhi]
      have := levG_dvd_Φ_level _ _ (F.fibreAt_Δ (baseEval t)) F.N₀ (N₀_prime F hF) (N₀_ne_two F hF)
        (F.addOrderOf_originAt hF (baseEval t)) N hN (cast_ne_zero_of_ringHom F (baseEval t) hpN)
        ℓ hℓ (baseEval t c) (hc _ (baseEval t))
      exact this
    have hmod := (modByMonic_eq_zero_iff_dvd (hmon.map (baseEval t))).mpr hdv
    rw [← map_modByMonic _ hmon] at hmod
    have := congrArg (fun q => q.coeff k) hmod
    simpa using this
  exact (modByMonic_eq_zero_iff_dvd hmon).mp hz

/-- `x ∈ L` is a root of `F.levPhi (N / N₀)` at which no `F.levG (N / N₀ / ℓ) (c ℓ)`,
`ℓ ∈ badPrimes N₀ N`, vanishes iff `x` is a good root of `Φ_M` for the fibre at `ν`. -/
theorem aeval_iff_goodRoot (N : ℕ) {L : Type} [Field L] (ν : baseRing F.disc →+* L)
    (c : ℕ → baseRing F.disc) (x : L) :
    (letI := ν.toAlgebra
     aeval x (F.levPhi (N / F.N₀)) = 0 ∧
       ∀ ℓ ∈ badPrimes F.N₀ N, aeval x (F.levG (N / F.N₀ / ℓ) (c ℓ)) ≠ 0) ↔
    GoodRoot (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b)) F.N₀ N (fun ℓ => ν (c ℓ)) x := by
  letI := ν.toAlgebra
  have hev : ∀ f : (baseRing F.disc)[X], aeval x f = eval x (f.map ν) := fun f => by
    rw [aeval_def, eval₂_eq_eval_map]; rfl
  unfold GoodRoot
  simp only [hev, map_levPhi, map_levG]

/-- For `F = five` or `F = seven`, `N₀ ∣ N` and `p ∤ N`, if `ν (c ℓ) = x(ℓ' • (0, 0))` at every
field-valued point `ν`, then `F.levelCount N t` is the number of good roots of `Φ_M` for the fibre
at `t`. -/
theorem levelCount_eq_goodRoots (hF : F = five ∨ F = seven) (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    {n : ℕ} (t : BPoint F.disc n) (c : ℕ → baseRing F.disc)
    (hc : ∀ ℓ ∈ badPrimes F.N₀ N, ∀ (L : Type) [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L),
      ν (c ℓ) = Point.xCoord (invMod ℓ F.N₀ • F.originAt ν)) :
    F.levelCount N t = Nat.card {x : GaloisField p n //
      GoodRoot (baseEval t (algebraMap _ _ F.a)) (baseEval t (algebraMap _ _ F.b)) F.N₀ N
        (fun ℓ => baseEval t (c ℓ)) x} := by
  classical
  have hev : ∀ f : (ZMod p)[X], baseEval t (algebraMap _ (baseRing F.disc) f) =
      f.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1 := fun f =>
    IsLocalization.Away.lift_eq _ _ f
  have key : ∀ (A B : GaloisField p n) (hA : baseEval t (algebraMap _ _ F.a) = A)
      (hB : baseEval t (algebraMap _ _ F.b) = B) (hΔ : (tnf A B).Δ ≠ 0),
      Nat.card {P : (tnf A B).toAffine.Point // addOrderOf P = N ∧ (N / F.N₀) • P = tnfOrigin A B hΔ} =
        Nat.card {x : GaloisField p n //
          GoodRoot (baseEval t (algebraMap _ _ F.a)) (baseEval t (algebraMap _ _ F.b)) F.N₀ N
            (fun ℓ => baseEval t (c ℓ)) x} := by
    intro A B hA hB hΔ
    subst hA hB
    exact card_levelPoints_eq_card_goodRoots _ _ hΔ F.N₀ (N₀_prime F hF) (N₀_ne_two F hF)
      (F.addOrderOf_originAt hF (baseEval t)) N hN (cast_ne_zero_of_ringHom F (baseEval t) hpN)
      (fun ℓ => baseEval t (c ℓ)) (fun ℓ hℓ => hc ℓ hℓ _ (baseEval t))
  have := key _ _ (hev F.a) (hev F.b) (F.fibre_Δ_ne_zero t)
  exact this

/-- Under the hypotheses of `levelCount_eq_goodRoots`, if `F_p[T][1/Δ]` is a domain, then some
field-valued point `ν` and some `x` give a good root of `Φ_M` for the fibre at `ν`. -/
theorem exists_goodRoot_alg (hF : F = five ∨ F = seven) [IsDomain (baseRing F.disc)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N) (c : ℕ → baseRing F.disc)
    (hc : ∀ ℓ ∈ badPrimes F.N₀ N, ∀ (L : Type) [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L),
      ν (c ℓ) = Point.xCoord (invMod ℓ F.N₀ • F.originAt ν)) :
    ∃ (L : Type) (_ : Field L) (ν : baseRing F.disc →+* L) (x : L),
      GoodRoot (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b)) F.N₀ N (fun ℓ => ν (c ℓ)) x := by
  classical
  letI : Field (FractionRing (baseRing F.disc)) := inferInstance
  let L := AlgebraicClosure (FractionRing (baseRing F.disc))
  let ν : baseRing F.disc →+* L := algebraMap _ _
  obtain ⟨x, hx⟩ := exists_goodRoot _ _ (F.fibreAt_Δ ν) F.N₀ (N₀_prime F hF) (N₀_ne_two F hF)
    (F.addOrderOf_originAt hF ν) N hN (cast_ne_zero_of_ringHom F ν hpN) (fun ℓ => ν (c ℓ))
  exact ⟨L, inferInstance, ν, x, hx⟩

end RamanujanPeterssonGeneral
