module

public import RamanujanPetersson.EllipticCurve.Hasse.ProjHeight

/-!
# Height of a pair of polynomials

For polynomials `N`, `D` not both zero, `projHeight ![N, D] = max (deg N) (deg D) - deg gcd(N, D)`,
the degree of the rational function `N / D`.

## Main results

* `projHeight_pair`: the formula above.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- For polynomials `N`, `D` not both zero, the projective height of `(N : D)` is
`max (deg N) (deg D) - deg gcd(N, D)`. -/
theorem projHeight_pair (N D : F[X]) (h : ¬(N = 0 ∧ D = 0)) :
    projHeight ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D] =
      max N.natDegree D.natDegree - (EuclideanDomain.gcd N D).natDegree := by
  set g := EuclideanDomain.gcd N D with hgdef
  have hg0 : g ≠ 0 := fun h0 => h (EuclideanDomain.gcd_eq_zero_iff.mp h0)
  obtain ⟨N', hN'⟩ := EuclideanDomain.gcd_dvd_left N D
  obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right N D
  rw [← hgdef] at hN' hD'
  have hbez : g = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D :=
    EuclideanDomain.gcd_eq_gcd_ab N D
  have hcop : IsCoprime N' D' := by
    refine ⟨EuclideanDomain.gcdA N D, EuclideanDomain.gcdB N D, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA N D * N' + EuclideanDomain.gcdB N D * D')
        = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D := by
          rw [hN', hD']; ring
      _ = g * 1 := by rw [← hbez, mul_one]
  have hv : ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D] ≠ 0 := by
    intro h0
    apply h
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
    exact ⟨(map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp h1,
      (map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp h2⟩
  have hrep : IsProjRep ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D]
      ![N', D'] := by
    refine ⟨⟨algebraMap F[X] (RatFunc F) g, RatFunc.algebraMap_ne_zero hg0, fun i => ?_⟩,
      fun x hx => hcop.isUnit_of_dvd' (hx 0) (hx 1)⟩
    fin_cases i
    · simp [hN']
    · simp [hD']
  rw [projHeight_eq hv hrep]
  have hN'D' : ¬(N' = 0 ∧ D' = 0) := by
    rintro ⟨h1, h2⟩
    apply h
    rw [hN', hD', h1, h2]; simp
  have hdeg : ∀ x : F[X], x ≠ 0 → (g * x).natDegree = g.natDegree + x.natDegree :=
    fun x hx => Polynomial.natDegree_mul hg0 hx
  have hmax : maxDeg ![N', D'] = max N'.natDegree D'.natDegree := by
    simp [maxDeg, Fin.univ_succ]
  rw [hmax, hN', hD']
  by_cases h1 : N' = 0
  · have h2 : D' ≠ 0 := fun h2 => hN'D' ⟨h1, h2⟩
    simp [h1, hdeg D' h2]
  · by_cases h2 : D' = 0
    · simp [h2, hdeg N' h1]
    · rw [hdeg N' h1, hdeg D' h2]
      omega

end RamanujanPetersson.Hasse
