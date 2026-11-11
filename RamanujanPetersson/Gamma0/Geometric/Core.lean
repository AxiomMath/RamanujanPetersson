module

public import RamanujanPetersson.Gamma0.Geometric.Base.Compactification
public import RamanujanPetersson.Gamma0.Geometric.Base.PointCount
public import RamanujanPetersson.Gamma0.Geometric.Base.TraceFormula
public import RamanujanPetersson.Gamma0.Geometric.Base.WeightBound
public import RamanujanPetersson.Gamma0.Geometric.Base.TopDegree
public import RamanujanPetersson.Gamma0.Geometric.Family
public import RamanujanPetersson.Gamma0.Geometric.Hasse
public import RamanujanPetersson.Gamma0.Geometric.RhoTwo
public import RamanujanPetersson.Gamma0.Geometric.SymPow
public import RamanujanPetersson.Gamma0.Geometric.Tensor
public import RamanujanPetersson.Gamma0.Geometric.Perm
public import RamanujanPetersson.Gamma0.Geometric.Cover.Fixed
public import RamanujanPetersson.Gamma0.Geometric.Cover.Level
public import RamanujanPetersson.Gamma0.Geometric.Core.Frob
public import RamanujanPetersson.Geometric.Embedding

/-!
# Weil II on `U = Y₁(N₀)` for `Sym^{k-2} ρ₂ ⊗ det^{-(k-2)/2} ⊗ π_N`

Let `F` be the family of Tate normal forms over `U = Spec F_p[T][1/Δ]` with `N₀ = 5` or `7`, let
`N₀ ∣ N` with `p ∤ N`, and let `k ≥ 2` be even, `k - 2 = 2m`. For a prime `ℓ ≠ p`, let `ρ₂` be the
`ℓ`-adic representation of `π₁(U)` attached to the family (`exists_rhoTwo_of_curve`), `σ` the
representation `Sym^{2m} ⊗ det^{-m}` (`exists_symPowRep`), `π` the permutation representation of
the finite étale cover of `U` counting the points of level `N` (`exists_levelCover`,
`exists_permRep`), and `ρ = (σ ∘ ρ₂) ⊗ π` (`exists_tensorRep`). At `t ∈ U(F_q)`,
`ι (tr ρ(Frob_t)) · q^m = symTrace (2m) a_t q · levelCount N t`, and all Frobenius eigenvalues of
`ρ` have absolute value `1`. The trace formula and Weil II on `U` then write
`∑_{t ∈ U(F_{pⁿ})} symTr k pⁿ a_t · levelCount N t` as `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`, where `M`
consists of `p^m` times the Frobenius eigenvalues on `H¹_c` and `L` of `p^m` times those on `H⁰_c`
and `H²_c`; for `k = 2`, `p` is a Frobenius eigenvalue on `H²_c` (`base_isRoot_charpoly_two`).

## Main results

* `exists_multisets_family`: the sum over `U(F_{pⁿ})` as a difference of power sums, with
  `‖γ‖ ≤ ramanujanRadius p k` for `γ ∈ M` and `bigMain p k ≤ L`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- For `F = five` or `F = seven`, `N₀ ∣ N`, `p ∤ N` and even `k ≥ 2`, there are multisets `L`, `M`
of complex numbers with `‖γ‖ ≤ ramanujanRadius p k` for `γ ∈ M` and `bigMain p k ≤ L` such that,
for every `n ≥ 1`, the sum over `t ∈ BPoint F.disc n` of
`symTr k (p ^ n) (traceFrob (F.fibre t)) * F.levelCount N t` is `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`. -/
theorem exists_multisets_family (F : TateFamily p) (hF : F = five ∨ F = seven) [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N) (k : ℤ) (hk : 2 ≤ k) (hke : Even k) :
    ∃ L M : Multiset ℂ, (∀ γ ∈ M, ‖γ‖ ≤ ramanujanRadius p k) ∧ bigMain p k ≤ L ∧
      ∀ n : ℕ, 1 ≤ n →
        (((∑ t : BPoint F.disc n,
            symTr k (p ^ n) (traceFrob (F.fibre t)) * (F.levelCount N t : ℤ) : ℤ)) : ℂ) =
          (L.map (· ^ n)).sum - (M.map (· ^ n)).sum := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ℓ, hℓprime, hℓ⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
    by_cases h : p = 2
    · exact ⟨3, by norm_num, by omega⟩
    · exact ⟨2, Nat.prime_two, fun h' => h h'.symm⟩
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  obtain ⟨j⟩ := nonempty_baseCompactification F.disc
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex ℓ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 2 = 2 * m := by
    obtain ⟨r, hr⟩ := hke
    exact ⟨(r - 1).toNat, by omega⟩
  have hsymtr : ∀ (q : ℕ) (a : ℤ), symTr k q a = symTrace (2 * m) a q := by
    intro q a
    unfold symTr
    have : (k - 2).toNat = 2 * m := by omega
    rw [this]
  obtain ⟨ρ₂, hρ₂c, hρ₂⟩ := exists_rhoTwo_of_curve F.curve ℓ hℓ
  obtain ⟨σ, hσc, hσ0, hσ⟩ := exists_symPowRep ℚ_[ℓ] m
  obtain ⟨Y, hYne, hYcnt⟩ := exists_levelCover F hF N hN hpN
  obtain ⟨r, π, hπc, hπtr, hπu, hπfix⟩ := exists_permRep Y ℓ
  let ρ₁ : EtaleFundamentalGroup (base F.disc) (basePoint F.disc) →* GL (Fin (2 * m + 1)) ℚ_[ℓ] :=
    σ.comp ρ₂
  have hρ₁c : Continuous ρ₁ := hσc.comp hρ₂c
  obtain ⟨ρ, hρc, hρtr, hρu, hρfix⟩ := exists_tensorRep ρ₁ π hρ₁c hπc
  have hfd : ∀ i : ℤ, FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (baseSite F.disc) (baseObj F.disc) ℓ
        (baseHom F.disc) j (AlgebraicClosure (ZMod p))
        (LAdicSheaf.representationSheaf (baseSite F.disc) (baseObj F.disc) (basePoint F.disc) ρ hρc) i) :=
    fun i => LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology
      (baseSite F.disc) ℓ (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p)) hℓ (baseObj F.disc)
      (baseHom F.disc) j _ i
  have hHasse : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      traceFrob (F.fibre t) ^ 2 ≤ 4 * ((p ^ n : ℕ) : ℤ) := by
    intro n hn t
    have h := traceFrob_sq_le_card (F.fibre t)
    rwa [Fintype.card_eq_nat_card, GaloisField.card p n (by omega)] at h
  have hgrp : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      ((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly =
        Polynomial.X ^ 2 - C (traceFrob (F.fibre t) : ℚ_[ℓ]) * Polynomial.X +
          C (((p ^ n : ℕ) : ℤ) : ℚ_[ℓ]) := by
    intro n hn t
    rw [hρ₂ n hn t, F.curve_map_baseEval t]; simp
  have hpt : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      ι (((ρ (baseFrob t) : GL (Fin ((2 * m + 1) * r)) ℚ_[ℓ]) :
        Matrix (Fin ((2 * m + 1) * r)) (Fin ((2 * m + 1) * r)) ℚ_[ℓ]).trace) *
        ((p ^ n : ℕ) : ℂ) ^ m =
      (symTrace (2 * m) (traceFrob (F.fibre t)) (p ^ n) : ℂ) * (F.levelCount N t : ℂ) := by
    intro n hn t
    have h := trace_mul_pow_eq_symTrace_gen ι m
      ((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
      ((σ (ρ₂ (baseFrob t)) : GL (Fin (2 * m + 1)) ℚ_[ℓ]) :
        Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ_[ℓ])
      (traceFrob (F.fibre t)) (p ^ n) (pow_pos hp0 n)
      (by simpa using hgrp n hn t) (fun α β h => hσ _ ι α β h)
    have hc : (Nat.card {z : (finiteEtaleFiberFunctor (basePoint F.disc)).obj Y //
        baseFrob t • z = z} : ℚ_[ℓ]) = (F.levelCount N t : ℚ_[ℓ]) := by
      rw [natCard_fixed_baseFrob Y hn t, hYcnt n hn t]
    rw [hρtr, map_mul, hπtr, hc, map_natCast]
    have h' : ι ((ρ₁ (baseFrob t) : GL (Fin (2 * m + 1)) ℚ_[ℓ]) :
        Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ_[ℓ]).trace * ((p ^ n : ℕ) : ℂ) ^ m =
        (symTrace (2 * m) (traceFrob (F.fibre t)) (p ^ n) : ℂ) := h
    rw [mul_right_comm, h']
  have hunit : ∀ (y : closedPoints (base F.disc)) (z : ℂ),
      (((ρ (geometricFrobeniusFamily (baseHom F.disc) (basePoint F.disc) y) :
        GL (Fin ((2 * m + 1) * r)) ℚ_[ℓ]) :
        Matrix (Fin ((2 * m + 1) * r)) (Fin ((2 * m + 1) * r)) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
        ‖z‖ = 1 := by
    intro y z hz
    obtain ⟨h1, t, ht⟩ := exists_bPoint_baseClosed_eq y
    have hfr : baseFrob t = geometricFrobeniusFamily (baseHom F.disc) (basePoint F.disc) y := by
      have e : basePt t = y.1 := congrArg Subtype.val ht
      unfold baseFrob
      rw [e, ht, Nat.div_self h1, pow_one]
    rw [← hfr] at hz
    refine hρu (baseFrob t) ι ?_ (hπu (baseFrob t) ι) z hz
    exact fun z hz => norm_eq_one_of_root_gen ι m _ _ (traceFrob (F.fibre t)) (p ^ _)
      (pow_pos hp0 _) (hHasse _ h1 t) (by simpa using hgrp _ h1 t) (fun α β h => hσ _ ι α β h) z hz
  haveI := hfd 1
  haveI := hfd 2
  have hnorm := fun (z : ℂ) (hz : _) =>
    base_weightBound_one (g := F.disc) ℓ hℓ j ρ hρc ι hunit z hz
  let Fr := fun i : ℤ => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (baseSite F.disc)
    (baseObj F.disc) ℓ (baseHom F.disc) j (AlgebraicClosure (ZMod p)) p 1 (base_card (p := p))
    (LAdicSheaf.representationSheaf (baseSite F.disc) (baseObj F.disc) (basePoint F.disc) ρ hρc) i
  let R : ℤ → Multiset ℂ := fun i => ((LinearMap.charpoly (Fr i).hom).map ι).roots
  have hkR : (k : ℝ) = 2 * m + 2 := by exact_mod_cast (by omega : k = 2 * m + 2)
  refine ⟨(R 0 + R 2).map ((p : ℂ) ^ m * ·), (R 1).map ((p : ℂ) ^ m * ·), ?_, ?_, fun n hn => ?_⟩
  · intro γ hγ
    obtain ⟨δ, hδ, rfl⟩ := Multiset.mem_map.1 hγ
    have hδ' := hnorm δ (Polynomial.isRoot_of_mem_roots hδ)
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    calc (p : ℝ) ^ m * ‖δ‖ ≤ (p : ℝ) ^ m * (p : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hδ' (pow_nonneg hp0'.le m)
      _ = ramanujanRadius p k := by
          unfold ramanujanRadius
          rw [← Real.rpow_natCast, ← Real.rpow_add hp0', hkR]
          congr 1; ring
  · unfold bigMain
    split_ifs with h2
    · have hm0 : m = 0 := by omega
      have hid : (Multiset.map (fun x => (p : ℂ) ^ m * x) (R 0 + R 2)) = R 0 + R 2 := by
        rw [show (p : ℂ) ^ m = 1 by simp [hm0]]; simp
      rw [hid]
      have hv₁ : (fun _ : Fin (2 * m + 1) => (1 : ℚ_[ℓ])) ≠ 0 := fun h =>
        one_ne_zero (congrFun h ⟨0, by omega⟩)
      have hv₁ρ : ∀ g, Matrix.vecMul (fun _ : Fin (2 * m + 1) => (1 : ℚ_[ℓ]))
          ((ρ₁ g : GL (Fin (2 * m + 1)) ℚ_[ℓ]) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ_[ℓ]) =
          fun _ => 1 := by
        intro g
        have : (ρ₁ g : GL (Fin (2 * m + 1)) ℚ_[ℓ]) = 1 := hσ0 hm0 _
        rw [this]; simp
      obtain ⟨v₂, hv₂, hv₂ρ⟩ := hπfix hYne
      obtain ⟨w, hw, hwρ⟩ := hρfix _ v₂ hv₁ hv₂ hv₁ρ hv₂ρ
      have hroot := base_isRoot_charpoly_two (g := F.disc) ℓ hℓ j ρ hρc ι w hw hwρ
      have hmem : (p : ℂ) ∈ R 2 := by
        refine (Polynomial.mem_roots ?_).2 hroot
        exact ((LinearMap.charpoly_monic _).map ι).ne_zero
      exact Multiset.singleton_le.2 (Multiset.mem_add.2 (Or.inr hmem))
    · exact Multiset.zero_le _
  · have hTF := base_traceFormula_closed (g := F.disc) ℓ hℓ j ρ hρc n hn
    have hPT := sum_bPoint_eq_finsum_closedPoints (g := F.disc) (M := ℚ_[ℓ])
      (fun g => ((ρ g : GL (Fin ((2 * m + 1) * r)) ℚ_[ℓ]) :
        Matrix (Fin ((2 * m + 1) * r)) (Fin ((2 * m + 1) * r)) ℚ_[ℓ]).trace) n hn
    have hsum : ∑ t : BPoint F.disc n,
        ((ρ (baseFrob t) : GL (Fin ((2 * m + 1) * r)) ℚ_[ℓ]) :
          Matrix (Fin ((2 * m + 1) * r)) (Fin ((2 * m + 1) * r)) ℚ_[ℓ]).trace =
        ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] _ ((Fr (i : ℤ)).hom ^ n) := by
      rw [hPT, ← hTF]
      refine finsum_congr fun y => finsum_congr fun _ => ?_
      rw [Rat.smul_def, map_pow, Units.val_pow_eq_pow_val]
      simp
    have h2 : (((∑ t : BPoint F.disc n,
            symTr k (p ^ n) (traceFrob (F.fibre t)) * (F.levelCount N t : ℤ) : ℤ)) : ℂ) =
        ((p ^ n : ℕ) : ℂ) ^ m * ι (∑ t : BPoint F.disc n,
          ((ρ (baseFrob t) : GL (Fin ((2 * m + 1) * r)) ℚ_[ℓ]) :
            Matrix (Fin ((2 * m + 1) * r)) (Fin ((2 * m + 1) * r)) ℚ_[ℓ]).trace) := by
      rw [map_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      have := hpt n hn t
      rw [hsymtr]
      push_cast at this ⊢
      rw [← this, mul_comm]
    rw [h2, hsum]
    have key := map_alternating_sum_eq ι n
      (fun i : ℕ => LinearMap.trace ℚ_[ℓ] _ ((Fr (i : ℤ)).hom ^ n)) _ (fun i => R (i : ℤ)) rfl
      (fun i => map_trace_pow_eq_sum_roots_map_pow ι _ n)
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at key
    rw [key, sum_map_pow_map_mul_left, sum_map_pow_map_mul_left]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm n m]
    ring

end RamanujanPeterssonGeneral
