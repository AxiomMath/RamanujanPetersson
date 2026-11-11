module

public import RamanujanPetersson.Geometric.SymPow

/-!
# The representation `Sym^{2m} ⊗ det^{-m}` of `GL₂`

For a topological field `K` and `m : ℕ`, the twisted symmetric power `g ↦ det(g)^{-m} Sym^{2m}(g)`
is a continuous homomorphism `GL₂(K) → GL_{2m+1}(K)`, trivial for `m = 0`. If the characteristic
polynomial of `g` has roots `α, β` (after a ring homomorphism `K → ℂ`), then that of its image has
roots `α^i β^{2m-i} / (αβ)^m` for `0 ≤ i ≤ 2m`.

## Main results

* `exists_symPowRep`: the representation `Sym^{2m} ⊗ det^{-m}` and its eigenvalues.
-/

@[expose] public section

open Polynomial Matrix

namespace RamanujanPeterssonGeneral

/-- For a topological field `K` and `m : ℕ`, there is a continuous homomorphism
`σ : GL (Fin 2) K →* GL (Fin (2 * m + 1)) K`, trivial when `m = 0`, such that whenever
`φ : K →+* ℂ` maps the characteristic polynomial of `g` to `(X - α) (X - β)`, it maps that of `σ g`
to `∏_{i=0}^{2m} (X - α ^ i β ^ (2m - i) / (α β) ^ m)`. -/
theorem exists_symPowRep (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K] (m : ℕ) :
    ∃ σ : GL (Fin 2) K →* GL (Fin (2 * m + 1)) K, Continuous σ ∧
      (m = 0 → ∀ g, σ g = 1) ∧
      ∀ (g : GL (Fin 2) K) (φ : K →+* ℂ) (α β : ℂ),
        (g : Matrix (Fin 2) (Fin 2) K).charpoly.map φ = (X - C α) * (X - C β) →
        ((σ g : GL (Fin (2 * m + 1)) K) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K).charpoly.map φ =
          ∏ i ∈ Finset.range (2 * m + 1), (X - C (α ^ i * β ^ (2 * m - i) / (α * β) ^ m)) := by
  classical
  let u : GL (Fin 2) K → Kˣ := fun g => ((Matrix.GeneralLinearGroup.det g)⁻¹) ^ m
  have hu : ∀ g h, u (g * h) = u g * u h := by
    intro g h; simp [u, mul_pow, mul_inv, mul_comm]
  let σ0 : GL (Fin 2) K →* Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
    { toFun := fun g => ((u g : Kˣ) : K) • RamanujanPetersson.SymPow.symPowMatrix (2 * m) (g : Matrix (Fin 2) (Fin 2) K)
      map_one' := by simp [u, RamanujanPetersson.SymPow.symPowMatrix_one]
      map_mul' := by
        intro g h
        simp only [hu, Units.val_mul, Units.val_mul, RamanujanPetersson.SymPow.symPowMatrix_mul]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  have hσ0 : ∀ g, σ0 g = ((u g : Kˣ) : K) • RamanujanPetersson.SymPow.symPowMatrix (2 * m) (g : Matrix (Fin 2) (Fin 2) K) :=
    fun _ => rfl
  refine ⟨σ0.toHomUnits, ?_, ?_, ?_⟩
  · have hdet : Continuous (fun g : GL (Fin 2) K => Matrix.GeneralLinearGroup.det g) := by
      rw [Units.continuous_iff]
      refine ⟨?_, ?_⟩
      · have : Continuous fun g : GL (Fin 2) K => ((g : Matrix (Fin 2) (Fin 2) K)).det :=
          Continuous.matrix_det Units.continuous_val
        have e : (Units.val ∘ fun g : GL (Fin 2) K => Matrix.GeneralLinearGroup.det g) =
            fun g : GL (Fin 2) K => ((g : Matrix (Fin 2) (Fin 2) K)).det := funext fun g => by simp
        rw [e]; exact this
      · have : Continuous fun g : GL (Fin 2) K => (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det :=
          Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
        simpa using this
    have hu_c : Continuous u := (hdet.inv).pow m
    have hσ0c : Continuous σ0 := by
      have : Continuous fun g : GL (Fin 2) K =>
          ((u g : Kˣ) : K) • RamanujanPetersson.SymPow.symPowMatrix (2 * m) (g : Matrix (Fin 2) (Fin 2) K) :=
        (Units.continuous_val.comp hu_c).smul
          ((RamanujanPetersson.SymPow.continuous_symPowMatrix (2 * m)).comp Units.continuous_val)
      exact this
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact hσ0c
    · have := hσ0c.comp (continuous_inv (G := GL (Fin 2) K))
      convert this using 1
      funext g
      simp [← map_inv]
  · rintro rfl g
    ext i j
    have h0 : RamanujanPetersson.SymPow.symPowMatrix 0 (g : Matrix (Fin 2) (Fin 2) K) = 1 := by
      ext a b
      fin_cases a; fin_cases b
      simp [RamanujanPetersson.SymPow.symPowMatrix, RamanujanPetersson.SymPow.monoP, RamanujanPetersson.SymPow.expo]
    simp [hσ0, u, h0]
  · intro g φ α β hcp
    have hcp' : ((g : Matrix (Fin 2) (Fin 2) K).map φ).charpoly = (X - C α) * (X - C β) := by
      rw [Matrix.charpoly_map]; exact hcp
    have hdet : φ (g : Matrix (Fin 2) (Fin 2) K).det = α * β := by
      have h1 := Matrix.det_eq_sign_charpoly_coeff ((g : Matrix (Fin 2) (Fin 2) K).map φ)
      rw [hcp'] at h1
      have h2 := RingHom.map_det φ (g : Matrix (Fin 2) (Fin 2) K)
      rw [RingHom.mapMatrix_apply] at h2
      rw [h2, h1]
      simp [Polynomial.mul_coeff_zero]
    have hc : φ ((u g : Kˣ) : K) = ((α * β)⁻¹) ^ m := by
      simp only [u, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀]
      rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]
    rw [MonoidHom.coe_toHomUnits, hσ0, ← Matrix.charpoly_map]
    have hmap : ((((u g : Kˣ) : K)) • RamanujanPetersson.SymPow.symPowMatrix (2 * m) (g : Matrix (Fin 2) (Fin 2) K)).map φ =
        φ ((u g : Kˣ) : K) • RamanujanPetersson.SymPow.symPowMatrix (2 * m) ((g : Matrix (Fin 2) (Fin 2) K).map φ) := by
      rw [RamanujanPetersson.SymPow.symPowMatrix_map]; ext i j; simp
    rw [hmap, RamanujanPetersson.SymPow.charpoly_smul_symPow (2 * m) _ α β _ hcp', hc]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    rw [div_eq_mul_inv, ← inv_pow]; ring


end RamanujanPeterssonGeneral
