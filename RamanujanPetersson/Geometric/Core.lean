module

public import RamanujanPetersson.Geometric.SymPow
public import RamanujanPetersson.Geometric.Compactification
public import RamanujanPetersson.Geometric.TraceFormulaClosed
public import RamanujanPetersson.Geometric.PointCount
public import RamanujanPetersson.Geometric.WeightBound
public import RamanujanPetersson.Geometric.RhoTwo
public import RamanujanPetersson.Geometric.Embedding
public import RamanujanPetersson.EllipticCurve.Hasse
public import RamanujanPetersson.EllipticCurve.SymTrace
public import RamanujanPetersson.Geometric.CoreLemmas.Frob
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeightsFromTraceGrowth

/-!
# The geometric identity before rescaling by `p⁵`

For a prime `p ≥ 5` there are multisets `L`, `M` of complex numbers, every element of `M` of norm
at most `p^(1/2)`, such that for all `n ≥ 1`
`∑_{j ∈ F_{pⁿ}, j ≠ 0, 1728} symTrace 10 (a(E_j)) pⁿ = p^(5n) (∑_{λ ∈ L} λⁿ - ∑_{μ ∈ M} μⁿ)`, where
`E_j = WeierstrassCurve.ofJ j` and `a(E)` is the trace of Frobenius. The multisets are the images
under an embedding `ℚ₂ → ℂ` of the Frobenius eigenvalues on `H⁰_c ⊕ H²_c` (for `L`) and `H¹_c` (for
`M`) of the `j`-line `U` with coefficients in the lisse sheaf of `ρ = (Sym¹⁰ ⊗ det⁻⁵) ∘ ρ₂`, where
`ρ₂` is the rank-two representation `R¹π_* ℚ₂` of the family `E_j`. At `t ∈ U(F_{p^N})`,
`charpoly ρ₂(Frob_t) = X² - a_t X + p^N`, so `tr ρ(Frob_t) = symTrace 10 a_t p^N / p^(5N)`, and by
Hasse's bound `a_t² ≤ 4p^N` the eigenvalues of `ρ(Frob_t)` have norm `1`; the bound on `M` is then
Weil II.

## Main results

* `exists_multisets_geometric`: the identity above.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

/-- For a prime `p ≥ 5`, there are multisets `L`, `M` of complex numbers with `‖γ‖ ≤ p^(1/2)` for
`γ ∈ M` such that for all `n ≥ 1`,
`∑_{j ∈ F_{pⁿ}, j ≠ 0, 1728} symTrace 10 (traceFrob (ofJ j)) pⁿ = p^(5n) (∑_L λⁿ - ∑_M μⁿ)`. -/
theorem exists_multisets_geometric (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∃ L M : Multiset ℂ, (∀ γ ∈ M, ‖γ‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2)) ∧
      ∀ n, 1 ≤ n →
        ((∑ j : GaloisField p n with j ≠ 0 ∧ j ≠ 1728,
            symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) (p ^ n) : ℤ) : ℂ) =
          (p : ℂ) ^ (5 * n) * ((L.map (· ^ n)).sum - (M.map (· ^ n)).sum) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hℓ : 2 ≠ p := by have := hp.out.two_le; omega
  obtain ⟨j⟩ := nonempty_jLineCompactification (p := p)
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex 2
  obtain ⟨ρ₂, hρ₂c, hρ₂⟩ := exists_rhoTwo hp5 2 hℓ
  obtain ⟨σ, hσc, hσ⟩ := exists_symTenRep ℚ_[2]
  let ρ := σ.comp ρ₂
  have hρc : Continuous ρ := hσc.comp hρ₂c
  have hfd : ∀ i : ℤ, FiniteDimensional ℚ_[2]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jLineObj p) 2
        (jLineHom p) j (AlgebraicClosure (ZMod p))
        (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρc) i) :=
    fun i => LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
      (jLineSite p) 2 (AlgebraicClosure (ZMod p)) p 1 (jLine_card p) hℓ (jLineObj p) (jLineHom p) j _ i
  have hHasse : ∀ (N : ℕ), 1 ≤ N → ∀ t : JPoint (p := p) N,
      traceFrob (WeierstrassCurve.ofJ t.1) ^ 2 ≤ 4 * ((p ^ N : ℕ) : ℤ) := by
    intro N hN t
    have hc : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : GaloisField p N) ≠ 0 := fun m hm hmp h0 => by
      rw [CharP.cast_eq_zero_iff (GaloisField p N) p] at h0
      exact absurd (Nat.le_of_dvd hm h0) (by omega)
    have h := traceFrob_sq_le (by simpa using hc 2 (by norm_num) (by omega))
      (by simpa using hc 3 (by norm_num) (by omega)) (WeierstrassCurve.ofJ t.1)
    rwa [Fintype.card_eq_nat_card, GaloisField.card p N (by omega)] at h
  have hgrp : ∀ (N : ℕ), 1 ≤ N → ∀ t : JPoint (p := p) N,
      ((ρ₂ (jLineFrob t) : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]).charpoly =
        Polynomial.X ^ 2 - C (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[2]) * Polynomial.X +
          C (((p ^ N : ℕ) : ℤ) : ℚ_[2]) := by
    intro N hN t
    rw [hρ₂ N hN t]; simp
  have hpt : ∀ (N : ℕ), 1 ≤ N → ∀ t : JPoint (p := p) N,
      ι (((ρ (jLineFrob t) : GL (Fin 11) ℚ_[2]) : Matrix (Fin 11) (Fin 11) ℚ_[2]).trace) *
        (p : ℂ) ^ (5 * N) = (symTrace 10 (traceFrob (WeierstrassCurve.ofJ t.1)) (p ^ N) : ℂ) := by
    intro N hN t
    have h := trace_mul_pow_eq_symTrace ι
      ((ρ₂ (jLineFrob t) : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2])
      ((σ (ρ₂ (jLineFrob t)) : GL (Fin 11) ℚ_[2]) : Matrix (Fin 11) (Fin 11) ℚ_[2])
      (traceFrob (WeierstrassCurve.ofJ t.1)) (p ^ N) (by positivity)
      (by simpa using hgrp N hN t) (fun α β h => hσ _ ι α β h)
    have e : (p : ℂ) ^ (5 * N) = ((p ^ N : ℕ) : ℂ) ^ 5 := by push_cast; ring
    rw [e]; exact h
  have hunit : ∀ (y : closedPoints (jLine p)) (z : ℂ),
      (((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin 11) ℚ_[2]) :
        Matrix (Fin 11) (Fin 11) ℚ_[2]).charpoly.map ι).IsRoot z → ‖z‖ = 1 := by
    intro y z hz
    obtain ⟨h1, t, ht⟩ := exists_jPoint_jLineClosed_eq y
    have hfr : jLineFrob t = geometricFrobeniusFamily (jLineHom p) (jLineBase p) y := by
      have e : jLinePt t = y.1 := congrArg Subtype.val ht
      unfold jLineFrob
      rw [e, ht, Nat.div_self h1, pow_one]
    rw [← hfr] at hz
    exact norm_eq_one_of_root ι _ _ _ _ (by positivity) (hHasse _ h1 t)
      (by simpa using hgrp _ h1 t) (fun α β h => hσ _ ι α β h) z hz
  have hnorm := fun (z : ℂ) (hz : _) =>
    jLine_weightBound_one (p := p) 2 hℓ j ρ hρc ι hunit z hz
  let Fr := fun i : ℤ => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p)
    (jLineObj p) 2 (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
    (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρc) i
  let R : ℤ → Multiset ℂ := fun i => ((LinearMap.charpoly (Fr i).hom).map ι).roots
  refine ⟨R 0 + R 2, R 1, fun γ hγ => ?_, fun n hn => ?_⟩
  · refine hnorm γ ?_
    exact Polynomial.isRoot_of_mem_roots hγ
  · have hTF := jLine_traceFormula_closed (p := p) 2 hℓ j ρ hρc n hn
    have hPT := sum_jPoint_eq_finsum_closedPoints (p := p) (M := ℚ_[2])
      (fun g => ((ρ g : GL (Fin 11) ℚ_[2]) : Matrix (Fin 11) (Fin 11) ℚ_[2]).trace) n hn
    have hsum : ∑ t : JPoint (p := p) n,
        ((ρ (jLineFrob t) : GL (Fin 11) ℚ_[2]) : Matrix (Fin 11) (Fin 11) ℚ_[2]).trace =
        ∑ i ∈ Finset.range 3, (-1 : ℚ_[2]) ^ i * LinearMap.trace ℚ_[2] _ ((Fr (i : ℤ)).hom ^ n) := by
      rw [hPT, ← hTF]
      refine finsum_congr fun y => finsum_congr fun _ => ?_
      rw [Rat.smul_def, map_pow, Units.val_pow_eq_pow_val]
      simp
    have hL : ((∑ j : GaloisField p n with j ≠ 0 ∧ j ≠ 1728,
            symTrace 10 (traceFrob (WeierstrassCurve.ofJ j)) (p ^ n) : ℤ) : ℂ) =
        ∑ t : JPoint (p := p) n, (symTrace 10 (traceFrob (WeierstrassCurve.ofJ t.1)) (p ^ n) : ℂ) := by
      push_cast
      exact Finset.sum_subtype _ (fun x => by simp [Finset.mem_filter])
        (fun x => (symTrace 10 (traceFrob (WeierstrassCurve.ofJ x)) (p ^ n) : ℂ))
    rw [hL]
    have h2 : ∑ t : JPoint (p := p) n, (symTrace 10 (traceFrob (WeierstrassCurve.ofJ t.1)) (p ^ n) : ℂ) =
        (p : ℂ) ^ (5 * n) * ι (∑ t : JPoint (p := p) n,
          ((ρ (jLineFrob t) : GL (Fin 11) ℚ_[2]) : Matrix (Fin 11) (Fin 11) ℚ_[2]).trace) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hpt n hn t, mul_comm]
    rw [h2, hsum]
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_neg, map_one,
      map_pow, zero_add]
    have e : ∀ i : ℤ, ι (LinearMap.trace ℚ_[2] _ ((Fr i).hom ^ n)) = ((R i).map (· ^ n)).sum :=
      fun i => map_trace_pow_eq_sum_roots_map_pow ι _ n
    have e0 := e ((0 : ℕ) : ℤ)
    have e1 := e ((1 : ℕ) : ℤ)
    have e2 := e ((2 : ℕ) : ℤ)
    simp only [Nat.cast_ofNat] at e2 ⊢
    rw [e0, e1, e2, Multiset.map_add, Multiset.sum_add]
    ring_nf

end RamanujanPetersson
