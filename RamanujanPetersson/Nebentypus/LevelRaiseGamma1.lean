module

public import RamanujanPetersson.Nebentypus.BranchBasic
public import RamanujanPetersson.Gamma0.Reductions.LevelRaise

/-!
# Raising the level of a cusp form with nebentypus

For `N ∣ M`, a cusp form for `Γ₁(N)` is a cusp form for `Γ₁(M)`, and a cusp form of nebentypus `χ`
mod `N` is a cusp form of nebentypus `DirichletCharacter.changeLevel hNM χ` mod `M`. The underlying
function, and hence every Fourier coefficient, is unchanged.

## Main definitions

* `restrictCFGamma1`: a cusp form for `Γ₁(N)` as a cusp form for `Γ₁(M)`, for `N ∣ M`.
* `restrictNebentypusCuspForm`: a cusp form of nebentypus `χ` mod `N` as a cusp form of nebentypus
  `DirichletCharacter.changeLevel hNM χ` mod `M`.

## Main results

* `Gamma1_le_of_dvd`: `Γ₁(M) ≤ Γ₁(N)` when `N ∣ M`.
* `isHeckeEigenformAtχ_restrict`: at a prime `p` coprime to `M`, the `T_p`-eigenform relation with
  eigenvalue `c` passes from `f` to its restriction to level `M`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open CongruenceSubgroup ModularForm
open RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm

private theorem zmod_intCast_eq_of_dvd {N M : ℕ} (hNM : N ∣ M)
    {a b : ℤ} (h : (a : ZMod M) = (b : ZMod M)) :
    (a : ZMod N) = (b : ZMod N) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact (Int.natCast_dvd_natCast.mpr hNM).trans h

/-- If `N ∣ M`, then `Γ₁(M) ≤ Γ₁(N)`. -/
theorem Gamma1_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    Gamma1 M ≤ Gamma1 N := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  constructor
  · have hM : ((A 0 0 : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      simpa only [Int.cast_one] using hA.1
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_one] using hN
  constructor
  · have hM : ((A 1 1 : ℤ) : ZMod M) = ((1 : ℤ) : ZMod M) := by
      simpa only [Int.cast_one] using hA.2.1
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_one] using hN
  · have hM : ((A 1 0 : ℤ) : ZMod M) = ((0 : ℤ) : ZMod M) := by
      simpa only [Int.cast_zero] using hA.2.2
    have hN := zmod_intCast_eq_of_dvd hNM hM
    simpa only [Int.cast_zero] using hN

/-- If `N ∣ M`, the image of `Γ₁(M)` in `GL (Fin 2) ℝ` is contained in that of `Γ₁(N)`. -/
theorem Gamma1_mapGL_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ≤
      (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, Gamma1_le_of_dvd hNM hA, rfl⟩

/-- For `N ∣ M`, a cusp form `f` for `Γ₁(N)` regarded as a cusp form for `Γ₁(M)`: the same
function. -/
def restrictCFGamma1 {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) : CuspForm (Gamma1 M) k :=
  restrictCF (Gamma1_mapGL_le_of_dvd hNM) f

/-- `restrictCFGamma1 hNM f` and `f` agree at every point of the upper half-plane. -/
@[simp] theorem restrictCFGamma1_apply {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (z : UpperHalfPlane) :
    restrictCFGamma1 hNM f z = f z := rfl

/-- `f` and its restriction `restrictCFGamma1 hNM f` have the same `n`-th `q`-expansion
coefficient. -/
@[simp] theorem coeff_restrictCFGamma1 {N M : ℕ} (hNM : N ∣ M) {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (n : ℕ) :
    coeff (restrictCFGamma1 hNM f) n = coeff f n := rfl

private theorem lower_right_isCoprime_level {M : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ Gamma0 M) : IsCoprime (A 1 1 : ℤ) (M : ℤ) := by
  have hMc : (M : ℤ) ∣ (A 1 0 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (Gamma0_mem.mp hA)
  obtain ⟨r, hr⟩ := hMc
  have hcd : IsCoprime (A 1 0 : ℤ) (A 1 1 : ℤ) :=
    ModularGroup.bottom_row_coprime A
  rcases hcd with ⟨a, b, hab⟩
  refine (show IsCoprime (M : ℤ) (A 1 1 : ℤ) from ⟨a * r, b, ?_⟩).symm
  rw [hr] at hab
  linear_combination hab

private theorem Gamma0_le_of_dvd {N M : ℕ} (hNM : N ∣ M) :
    Gamma0 M ≤ Gamma0 N := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  have hM : (M : ℤ) ∣ (A 1 0 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hA
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
    ((Int.natCast_dvd_natCast.mpr hNM).trans hM)

/-- For `N ∣ M`, a cusp form `f` of weight `k` for `Γ₁(N)` with nebentypus `χ`, regarded as a cusp
form for `Γ₁(M)` with nebentypus `DirichletCharacter.changeLevel hNM χ`: the same function. -/
def restrictNebentypusCuspForm {N M : ℕ} [NeZero M] (hNM : N ∣ M)
    {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) :
    NebentypusCuspForm M k (DirichletCharacter.changeLevel hNM χ) where
  toCuspForm := restrictCFGamma1 hNM f.toCuspForm
  nebentypus := by
    intro A hA
    have hold := f.nebentypus A (Gamma0_le_of_dvd hNM hA)
    have hcop : IsCoprime (A 1 1 : ℤ) (M : ℤ) :=
      lower_right_isCoprime_level A hA
    have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hNM hcop
    rw [hχ]
    exact hold

/-- `f` and its restriction `restrictNebentypusCuspForm hNM f` have the same `n`-th `q`-expansion
coefficient. -/
@[simp] theorem coeffχ_restrictNebentypusCuspForm {N M : ℕ} [NeZero M]
    (hNM : N ∣ M) {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (n : ℕ) :
    coeffχ (restrictNebentypusCuspForm hNM f) n = coeffχ f n := rfl

/-- If `p` is coprime to `M` and `f` is a `T_p`-eigenform with eigenvalue `c`, then so is
`restrictNebentypusCuspForm hNM f`. -/
theorem isHeckeEigenformAtχ_restrict {N M : ℕ} [NeZero M]
    (hNM : N ∣ M) {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N k χ) (p : ℕ) (c : ℂ)
    (hpM : p.Coprime M) (he : IsHeckeEigenformAtχ f p c) :
    IsHeckeEigenformAtχ (restrictNebentypusCuspForm hNM f) p c := by
  have hcopZ : IsCoprime (p : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hpM
  have hχ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hNM hcopZ
  have hχNat :
      (DirichletCharacter.changeLevel hNM χ) (p : ZMod M) =
        χ (p : ZMod N) := by
    exact_mod_cast hχ
  intro n
  simp only [coeffχ_restrictNebentypusCuspForm]
  rw [hχNat]
  exact he n

end RamanujanPeterssonNebentypus
