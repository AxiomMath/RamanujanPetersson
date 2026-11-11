module

public import RamanujanPetersson.Nebentypus.ParityGeometricCore
public import RamanujanPetersson.Gamma0.Geometric.Base.Compactification
public import RamanujanPetersson.Gamma0.Geometric.Base.TraceFormula
public import RamanujanPetersson.Gamma0.Geometric.Base.TopDegree
public import RamanujanPetersson.Gamma0.Geometric.Core.Frob
public import RamanujanPetersson.Geometric.Embedding

/-!
# The level-`N` point count as a difference of power sums, for every `w`

Let `F` be the family of Tate normal forms over `U = Spec F_p[T][1/Δ]` with `N₀ = 5` or `7`, and
let `N₀ ∣ N` with `p ∤ N`. The representation `Sym^w ρ₂ ⊗ π_N` of `π₁(U)` has Frobenius trace
`symTrace w a_t pⁿ · levelCount N t` at `t ∈ U(F_{pⁿ})` and is pointwise mixed of weight `≤ w`. The
Grothendieck–Lefschetz trace formula on `U` writes
`∑_{t ∈ U(F_{pⁿ})} symTrace w a_t pⁿ · levelCount N t` as `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`, where `M`
consists of the Frobenius eigenvalues on `H¹_c` and `L` of those on `H⁰_c` and `H²_c`. By Weil II
every `γ ∈ M` has `‖γ‖ ≤ p^((w+1)/2)`, and for `w = 0`, `p` is a Frobenius eigenvalue on `H²_c`.

## Main results

* `exists_multisets_parityFamily`: the identity above, with `‖γ‖ ≤ ramanujanRadius p (w + 2)` for
  `γ ∈ M` and `bigMain p (w + 2) ≤ L`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
  Stacks.EtaleCohomology

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson
open RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- There are multisets `L` and `M` with `‖γ‖ ≤ ramanujanRadius p (w + 2)` for `γ ∈ M`,
`bigMain p (w + 2) ≤ L`, and, for every `n ≥ 1`,
`∑_{t ∈ U(F_{pⁿ})} symTrace w a_t pⁿ · levelCount N t = ∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`, where
`a_t = traceFrob (F.fibre t)`. -/
theorem exists_multisets_parityFamily
    (F : TateFamily p) (hF : F = five ∨ F = seven)
    [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    (w : ℕ) :
    ∃ L M : Multiset ℂ,
      (∀ γ ∈ M,
        ‖γ‖ ≤ ramanujanRadius p ((w : ℤ) + 2)) ∧
      bigMain p ((w : ℤ) + 2) ≤ L ∧
      ∀ n : ℕ, 1 ≤ n →
        (∑ t : BPoint F.disc n,
          (symTrace w (traceFrob (F.fibre t)) (p ^ n) : ℂ) *
            (F.levelCount N t : ℂ)) =
          (L.map (· ^ n)).sum - (M.map (· ^ n)).sum := by
  obtain ⟨ℓ, hℓprime, hℓ⟩ :
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
    by_cases hp2 : p = 2
    · exact ⟨3, by norm_num, by omega⟩
    · exact ⟨2, Nat.prime_two, fun h => hp2 h.symm⟩
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  obtain ⟨j⟩ := nonempty_baseCompactification F.disc
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex ℓ
  obtain ⟨d, ρ₂, ρ, hρ₂, hρ, hdet, htrace, hmixed,
      hfix, hpure⟩ :=
    exists_parityFamilyTensor F hF N hN hpN ℓ hℓ ι w
  have hreal : IsIotaRealizable
      (baseHom F.disc) (basePoint F.disc) ι ρ :=
    isIotaRealizable_parityTensor
      (baseHom F.disc) (basePoint F.disc) ι
      ρ₂ ρ hρ₂ hρ w
      (fun y =>
        (p : ℝ) ^
          (residueDegree (baseHom F.disc) y.1 * w))
      (fun _ => pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
      hdet hpure
  have hfd : ∀ i : ℤ, FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
        (baseSite F.disc) (baseObj F.disc) ℓ
        (baseHom F.disc) j (AlgebraicClosure (ZMod p))
        (LAdicSheaf.representationSheaf
          (baseSite F.disc) (baseObj F.disc)
          (basePoint F.disc) ρ hρ) i) :=
    fun i =>
      LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
        (baseSite F.disc) ℓ (AlgebraicClosure (ZMod p))
        p 1 (base_card (p := p)) hℓ (baseObj F.disc)
        (baseHom F.disc) j _ i
  haveI := hfd 1
  haveI := hfd 2
  have hnorm := fun (z : ℂ) (hz : _) =>
    base_weightBound_succ (g := F.disc) ℓ hℓ j
      ρ hρ ι w hmixed hreal z hz
  let Fr := fun i : ℤ =>
    LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (baseSite F.disc) (baseObj F.disc) ℓ
      (baseHom F.disc) j (AlgebraicClosure (ZMod p))
      p 1 (base_card (p := p))
      (LAdicSheaf.representationSheaf
        (baseSite F.disc) (baseObj F.disc)
        (basePoint F.disc) ρ hρ) i
  let R : ℤ → Multiset ℂ := fun i =>
    ((LinearMap.charpoly (Fr i).hom).map ι).roots
  refine ⟨R 0 + R 2, R 1, ?_, ?_, fun n hn => ?_⟩
  · intro γ hγ
    have hg := hnorm γ (Polynomial.isRoot_of_mem_roots hγ)
    unfold ramanujanRadius
    convert hg using 1 <;> push_cast <;> ring
  · unfold bigMain
    split_ifs with hw2
    · have hw0 : w = 0 := by omega
      obtain ⟨v, hv, hvρ⟩ := hfix hw0
      have hroot := base_isRoot_charpoly_two
        (g := F.disc) ℓ hℓ j ρ hρ ι v hv hvρ
      have hmem : (p : ℂ) ∈ R 2 := by
        refine (Polynomial.mem_roots ?_).2 hroot
        exact ((LinearMap.charpoly_monic _).map ι).ne_zero
      exact Multiset.singleton_le.2
        (Multiset.mem_add.2 (Or.inr hmem))
    · exact Multiset.zero_le _
  · have hTF := base_traceFormula_closed
      (g := F.disc) ℓ hℓ j ρ hρ n hn
    have hPT := sum_bPoint_eq_finsum_closedPoints
      (g := F.disc) (M := ℚ_[ℓ])
      (fun g =>
        ((ρ g : GL (Fin d) ℚ_[ℓ]) :
          Matrix (Fin d) (Fin d) ℚ_[ℓ]).trace) n hn
    have hsum :
        ∑ t : BPoint F.disc n,
            ((ρ (baseFrob t) : GL (Fin d) ℚ_[ℓ]) :
              Matrix (Fin d) (Fin d) ℚ_[ℓ]).trace =
          ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
            LinearMap.trace ℚ_[ℓ] _ ((Fr (i : ℤ)).hom ^ n) := by
      rw [hPT, ← hTF]
      refine finsum_congr fun y => finsum_congr fun _ => ?_
      rw [Rat.smul_def, map_pow, Units.val_pow_eq_pow_val]
      simp
    have hlocal :
        (∑ t : BPoint F.disc n,
          (symTrace w (traceFrob (F.fibre t)) (p ^ n) : ℂ) *
            (F.levelCount N t : ℂ)) =
        ι (∑ t : BPoint F.disc n,
          ((ρ (baseFrob t) : GL (Fin d) ℚ_[ℓ]) :
            Matrix (Fin d) (Fin d) ℚ_[ℓ]).trace) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => (htrace n hn t).symm
    rw [hlocal, hsum]
    have key := map_alternating_sum_eq ι n
      (fun i : ℕ =>
        LinearMap.trace ℚ_[ℓ] _ ((Fr (i : ℤ)).hom ^ n))
      _ (fun i => R (i : ℤ)) rfl
      (fun i => map_trace_pow_eq_sum_roots_map_pow ι _ n)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at key
    rw [key]

end RamanujanPeterssonNebentypus
