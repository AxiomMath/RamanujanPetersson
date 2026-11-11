module

public import RamanujanPetersson.EllipticCurve.Hasse.ProjHeight
public import RamanujanPetersson.EllipticCurve.Hasse.DoublingAux

/-!
# The map `σ` doubles the projective height

`shortSigma a b` is Mathlib's `WeierstrassCurve.addSubMap` for `y² = x³ + a x + b` (`b₂ = 0`,
`b₄ = 2a`, `b₆ = 4b`, `b₈ = -a²`): a quadratic map `F(T)³ → F(T)³` sending `(x₁x₂, x₁ + x₂, 1)` to
`(x₊x₋, x₊ + x₋, 1)`, where `x₁`, `x₂` are the `x`-coordinates of points `P`, `Q` and `x₊`, `x₋`
those of `P + Q`, `P - Q`. If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then `σ` doubles `projHeight`:
since `∑ⱼ cᵢⱼ(v) σⱼ(v) = Δ vᵢ⁴` with `Δ` a unit (`key_identity`), `σ` maps a primitive polynomial
vector to a primitive vector of twice its degree.

## Main definitions

* `shortSigma`: the addition-subtraction map for `y² = x³ + a x + b`.

## Main results

* `shortSigma_primitive`: `σ` maps a primitive polynomial vector `p` to a nonzero primitive vector
  with `maxDeg (σ p) = 2 * maxDeg p`.
* `projHeight_shortSigma`: `projHeight (σ v) = 2 * projHeight v` for `v ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

variable {F : Type*} [Field F]

/-- The addition-subtraction map for `y² = x³ + a x + b`: Mathlib's `WeierstrassCurve.addSubMap`
with `b₂ = 0`, `b₄ = 2a`, `b₆ = 4b`, `b₈ = -a²`. -/
def shortSigma {R : Type*} [CommRing R] (a b : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![v 0 ^ 2 - 2 * a * v 0 * v 2 - 4 * b * v 1 * v 2 + a ^ 2 * v 2 ^ 2,
    2 * v 1 * v 0 + 2 * a * v 1 * v 2 + 4 * b * v 2 ^ 2,
    v 1 ^ 2 - 4 * v 0 * v 2]

/-- `σ` is homogeneous of degree `2`: `shortSigma a b (l • v) = l ^ 2 • shortSigma a b v`. -/
theorem shortSigma_smul {R : Type*} [CommRing R] (a b l : R) (v : Fin 3 → R) :
    shortSigma a b (l • v) = (l ^ 2) • shortSigma a b v := by
  ext i
  fin_cases i <;> simp [shortSigma] <;> ring

/-- `σ` commutes with a ring homomorphism applied to the coefficients and to the vector. -/
lemma shortSigma_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R)
    (v : Fin 3 → R) :
    shortSigma (f a) (f b) (fun i => f (v i)) = fun j => f (shortSigma a b v j) := by
  ext j
  fin_cases j <;> simp [shortSigma, map_ofNat]

open Polynomial in
/-- Over `F[X]`, the `j`-th component of `σ` with constant coefficients is the quadratic form
`quadF C (sigF a b j)`. -/
lemma shortSigma_eq_quadF (a b : F) (v : Fin 3 → F[X]) (j : Fin 3) :
    shortSigma (C a) (C b) v j = quadF C (sigF a b j) v := by
  fin_cases j <;> simp [shortSigma, quadF, sigF, monoV, Fin.sum_univ_six, map_ofNat] <;> ring

open Polynomial in
/-- If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then `σ` maps a primitive vector `p` of polynomials
over `F` to a nonzero primitive vector with `maxDeg (σ p) = 2 * maxDeg p`. -/
lemma shortSigma_primitive (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (p : Fin 3 → F[X]) (hprim : ∀ g : F[X], (∀ i, g ∣ p i) → IsUnit g) :
    (∀ g : F[X], (∀ j, g ∣ shortSigma (C a) (C b) p j) → IsUnit g) ∧
      shortSigma (C a) (C b) p ≠ 0 ∧
      maxDeg (shortSigma (C a) (C b) p) = 2 * maxDeg p := by
  set Δ0 : F := -16 * (4 * a ^ 3 + 27 * b ^ 2) with hΔ0
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ0' : Δ0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h16) hΔ
  have hid : ∀ i, ∑ j, quadF C (kapF a b i j) p * shortSigma (C a) (C b) p j =
      C Δ0 * p i ^ 4 := by
    intro i
    have := key_identity (Polynomial.C : F →+* F[X]) a b p i
    simp only [← shortSigma_eq_quadF] at this
    exact this
  have hunit : IsUnit (C Δ0 : F[X]) := (isUnit_iff_ne_zero.mpr hΔ0').map C
  have hdvd : ∀ g : F[X], (∀ j, g ∣ shortSigma (C a) (C b) p j) → ∀ i, g ∣ p i ^ 4 := by
    intro g hg i
    have h1 : g ∣ C Δ0 * p i ^ 4 := by
      rw [← hid i]
      exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hg j) _
    exact (hunit.dvd_mul_left).mp h1
  have hp0 : p ≠ 0 := by
    intro h0
    have := hprim 0 (fun i => by simp [h0])
    exact not_isUnit_zero this
  have hnz : shortSigma (C a) (C b) p ≠ 0 := by
    intro h0
    apply hp0
    funext i
    have := hid i
    simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    have h' : p i ^ 4 = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd (by simpa using h) hΔ0'
      · exact h
    simpa using pow_eq_zero_iff (by norm_num) |>.mp h'
  refine ⟨?_, hnz, ?_⟩
  · intro g hg
    by_cases hg0 : g = 0
    · subst hg0
      exfalso
      apply hp0
      funext i
      have := hdvd 0 hg i
      simpa using this
    by_contra hnu
    obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    have hpr : Prime π := hπ.prime
    apply hπ.not_isUnit
    exact hprim π fun i => hpr.dvd_of_dvd_pow ((hπg.trans (hdvd g hg i)))
  · set m := maxDeg p with hm
    set M := maxDeg (shortSigma (C a) (C b) p) with hM
    have hpm : ∀ i, (p i).natDegree ≤ m := fun i =>
      Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
    have hσM : ∀ j, (shortSigma (C a) (C b) p j).natDegree ≤ M := fun j =>
      Finset.le_sup (f := fun i => (shortSigma (C a) (C b) p i).natDegree) (Finset.mem_univ j)
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      rw [shortSigma_eq_quadF]
      exact natDegree_quadF_le _ _ _ hpm
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
        Finset.univ_nonempty (fun i => (p i).natDegree)
      have h4 : (C Δ0 * p i ^ 4).natDegree = 4 * m := by
        rw [natDegree_C_mul hΔ0', natDegree_pow]
        have : (p i).natDegree = m := hi.symm
        rw [this]
      have hle : (∑ j, quadF C (kapF a b i j) p * shortSigma (C a) (C b) p j).natDegree ≤
          2 * m + M := by
        refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine natDegree_mul_le.trans ?_
        exact add_le_add (natDegree_quadF_le _ _ _ hpm) (hσM j)
      rw [hid i, h4] at hle
      omega

open Polynomial in
/-- If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then `σ` doubles the projective height of a nonzero
vector over `F(T)`. -/
theorem projHeight_shortSigma (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (v : Fin 3 → RatFunc F) (hv : v ≠ 0) :
    projHeight (shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b) v) =
      2 * projHeight v := by
  obtain ⟨p, ⟨l, hl, hvl⟩, hprim⟩ := exists_isProjRep v hv
  have hproj : IsProjRep v p := ⟨⟨l, hl, hvl⟩, hprim⟩
  obtain ⟨hprim', hnz, hdeg⟩ := shortSigma_primitive a b h2 hΔ p hprim
  set σp := shortSigma (C a) (C b) p with hσp
  set ι : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F) with hι
  have hA : ∀ x : F, algebraMap F (RatFunc F) x = ι (C x) := fun x => by
    rw [hι, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hv_eq : v = l • fun i => ι (p i) := funext hvl
  have hσ : shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b) v =
      (l ^ 2) • fun j => ι (σp j) := by
    rw [hv_eq, shortSigma_smul, hA, hA, shortSigma_map ι (C a) (C b) p]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hne : (fun j => ι (σp j)) ≠ 0 := by
    intro h0
    apply hnz
    funext j
    have := congrFun h0 j
    simpa using (map_eq_zero_iff ι (IsFractionRing.injective F[X] (RatFunc F))).mp this
  have hrep : IsProjRep (fun j => ι (σp j)) σp :=
    ⟨⟨1, one_ne_zero, fun j => (one_mul _).symm⟩, hprim'⟩
  rw [hσ, projHeight_smul _ hl2, projHeight_eq hne hrep, projHeight_eq hv hproj, hdeg]

end RamanujanPetersson.Hasse
