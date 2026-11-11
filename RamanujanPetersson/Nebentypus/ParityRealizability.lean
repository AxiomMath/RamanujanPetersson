module

public import RamanujanPetersson.Nebentypus.ParityRealizabilityAlg

/-!
# `ι`-realizability of a representation with pure Frobenius eigenvalues

Let `X` be a connected scheme of finite type over a finite field, `ρ₂` and `ρ` continuous
representations of `π₁(X, x̄)` of ranks `2` and `d`, and `q_y > 0` for every closed point `y`. If
`ι` of `det ρ₂(F_y) ^ w` is `q_y` and every Frobenius eigenvalue `z` of `ρ` at `y`, read along `ι`,
has `‖z‖² = q_y`, then `ρ` is `ι`-realizable: the twist of the contragredient of `ρ` by
`det ρ₂ ^ w` has the complex conjugate Frobenius eigenvalues, so the characteristic polynomials of
the direct sum have real coefficients.

## Main definitions

* `determinantPowCharacter ρ₂ w`: the character `g ↦ det (ρ₂ g) ^ w`.

## Main results

* `continuous_determinantPowCharacter`, `continuous_characterTwist`: continuity of
  `determinantPowCharacter ρ₂ w` and of a character twist.
* `isIotaRealizable_parityTensor`: the realizability criterion above.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix Polynomial Stacks.EtaleCohomology

universe u

namespace RamanujanPeterssonNebentypus

/-- The character `g ↦ det (ρ₂ g) ^ w` of a rank-two representation `ρ₂`. -/
def determinantPowCharacter
    {G K : Type*} [Group G] [Field K]
    (ρ₂ : G →* GL (Fin 2) K) (w : ℕ) : G →* Kˣ :=
  (powMonoidHom w).comp (Matrix.GeneralLinearGroup.det.comp ρ₂)

/-- If `ρ₂` is continuous, so is `determinantPowCharacter ρ₂ w`. -/
theorem continuous_determinantPowCharacter
    {G K : Type*} [Group G] [TopologicalSpace G]
    [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (ρ₂ : G →* GL (Fin 2) K) (hρ₂ : Continuous ρ₂) (w : ℕ) :
    Continuous (determinantPowCharacter ρ₂ w) := by
  have hdet : Continuous
      (fun g : GL (Fin 2) K => Matrix.GeneralLinearGroup.det g) := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have h : Continuous fun g : GL (Fin 2) K =>
          ((g : Matrix (Fin 2) (Fin 2) K)).det :=
        Continuous.matrix_det Units.continuous_val
      change Continuous fun g : GL (Fin 2) K =>
        ((Matrix.GeneralLinearGroup.det g : Kˣ) : K)
      simpa only [Matrix.GeneralLinearGroup.val_det_apply] using h
    · have h : Continuous fun g : GL (Fin 2) K =>
      (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det :=
        Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
      change Continuous fun g : GL (Fin 2) K =>
        (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K)
      have heq :
          (fun g : GL (Fin 2) K =>
            (((g⁻¹ : GL (Fin 2) K) :
              Matrix (Fin 2) (Fin 2) K)).det) =
          (fun g : GL (Fin 2) K =>
            (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K)) := by
        funext g
        calc
          (((g⁻¹ : GL (Fin 2) K) :
              Matrix (Fin 2) (Fin 2) K)).det =
              ((Matrix.GeneralLinearGroup.det (g⁻¹) : Kˣ) : K) :=
            (Matrix.GeneralLinearGroup.val_det_apply (g⁻¹)).symm
          _ = (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K) := by
            rw [map_inv]
      rw [← heq]
      exact h
  exact (hdet.comp hρ₂).pow w

/-- If `ρ` and `χ` are continuous, so is the twist `characterTwist ρ χ`. -/
theorem continuous_characterTwist
    {G K : Type*} [Group G] [TopologicalSpace G]
    [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    {d : ℕ} (ρ : G →* GL (Fin d) K) (χ : G →* Kˣ)
    (hρ : Continuous ρ) (hχ : Continuous χ) :
    Continuous (characterTwist ρ χ) := by
  have hv : Continuous fun g =>
      ((characterTwist ρ χ g : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K) := by
    simp only [characterTwist_val]
    exact (Units.continuous_val.comp hχ).smul
      (Units.continuous_val.comp hρ)
  rw [Units.continuous_iff]
  refine ⟨hv, ?_⟩
  have hρi : Continuous fun g =>
      (((ρ g)⁻¹ : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K) :=
    Units.continuous_val.comp (continuous_inv.comp hρ)
  have hχi : Continuous fun g => (((χ g)⁻¹ : Kˣ) : K) :=
    Units.continuous_val.comp (continuous_inv.comp hχ)
  have hi := hχi.smul hρi
  convert hi using 1
  funext g
  show (((characterTwist ρ χ g)⁻¹ : GL (Fin d) K) :
      Matrix (Fin d) (Fin d) K) =
    (((χ g)⁻¹ : Kˣ) : K) •
      (((ρ g)⁻¹ : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K)
  show (((ρ g * Units.map
      (Matrix.scalar (Fin d) : K →+* Matrix (Fin d) (Fin d) K).toMonoidHom
        (χ g))⁻¹ : GL (Fin d) K) :
          Matrix (Fin d) (Fin d) K) = _
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Matrix.scalar_apply,
    Matrix.smul_eq_diagonal_mul]

/-- Let `ρ₂ : π₁(X, x̄) →* GL₂(K)` and `ρ : π₁(X, x̄) →* GL_d(K)` be continuous, and `qF y > 0` for
every closed point `y`. If `ι` of `determinantPowCharacter ρ₂ w` at the Frobenius `F_y` is `qF y`,
and every root `z` of the characteristic polynomial of `ρ(F_y)`, mapped by `ι`, has
`‖z‖ ^ 2 = qF y`, then `ρ` is `ι`-realizable. -/
theorem isIotaRealizable_parityTensor
    {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (x : GeometricPoint X)
    {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (ι : K →+* ℂ) {d : ℕ}
    (ρ₂ : EtaleFundamentalGroup X x →* GL (Fin 2) K)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin d) K)
    (hρ₂ : Continuous ρ₂) (hρ : Continuous ρ) (w : ℕ)
    (qF : closedPoints X → ℝ)
    (hqF : ∀ y, 0 < qF y)
    (hdet : ∀ y,
      ι ((((determinantPowCharacter ρ₂ w)
        (geometricFrobeniusFamily f x y) : Kˣ) : K)) = (qF y : ℂ))
    (hpure : ∀ (y : closedPoints X) (z : ℂ),
      (((ρ (geometricFrobeniusFamily f x y) : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K).charpoly.map ι).IsRoot z →
      ‖z‖ ^ 2 = qF y) :
    IsIotaRealizable f x ι ρ := by
  let δ := determinantPowCharacter ρ₂ w
  let ρ' := characterTwist (contragredient ρ) δ
  have hδ : Continuous δ :=
    continuous_determinantPowCharacter ρ₂ hρ₂ w
  have hρ' : Continuous ρ' :=
    continuous_characterTwist (contragredient ρ) δ
      (continuous_contragredient hρ) hδ
  refine ⟨d, ρ', hρ', ?_⟩
  intro y n
  let g := geometricFrobeniusFamily f x y
  let P : K[X] := (((ρ g : GL (Fin d) K) :
    Matrix (Fin d) (Fin d) K).charpoly)
  let M : Multiset ℂ := (P.map ι).roots
  have hP : P.Monic := Matrix.charpoly_monic _
  have hPm : (P.map ι).Monic := hP.map ι
  have hsplit : (M.map fun z => Polynomial.X - C z).prod = P.map ι :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPm
      IsAlgClosed.card_roots_eq_natDegree
  have hM0 : ∀ z ∈ M, z ≠ 0 := by
    intro z hz
    exact ne_zero_of_mem_roots_charpoly_map ι (ρ g) hz
  have hcontra :
      (((contragredient ρ g : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K).charpoly.map ι).roots =
          M.map (fun z => z⁻¹) := by
    rw [charpoly_contragredient, ← dualCharpoly_map, ← hsplit,
      dualCharpoly_prod_X_sub_C M hM0]
    rw [show M.map (fun z => Polynomial.X - C z⁻¹) =
        (M.map (fun z => z⁻¹)).map
          (fun z => Polynomial.X - C z) by
      rw [Multiset.map_map]
      rfl]
    rw [roots_multiset_prod_X_sub_C]
  have hroots :
      ((((ρ' g : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K).charpoly.map ι).roots) =
          M.map (starRingEnd ℂ) := by
    rw [show ((ρ' g : GL (Fin d) K) :
        Matrix (Fin d) (Fin d) K) =
          (δ g : K) • ((contragredient ρ g : GL (Fin d) K) :
            Matrix (Fin d) (Fin d) K) by
      exact characterTwist_val (contragredient ρ) δ g]
    rw [roots_charpoly_map_smul ι (Units.ne_zero (δ g)), hcontra,
      Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z hz
    simp only [Function.comp_apply]
    rw [show ι (δ g : K) = (qF y : ℂ) by
      simpa only [δ, g] using hdet y]
    exact scaled_inv_eq_conj z (qF y) (hqF y)
      (hpure y z ((mem_roots hPm.ne_zero).1 hz))
  apply coeff_mul_mem_range_ofReal_of_roots_eq_map_conj ι hP
    (Matrix.charpoly_monic _)
  simpa only [P, M, ρ', g] using hroots

end RamanujanPeterssonNebentypus
