module

public import RamanujanPetersson.Nebentypus.NebentypusParity
public import RamanujanPetersson.Nebentypus.ParityModularSide
public import RamanujanPetersson.Nebentypus.ParityGeometricComparison
public import RamanujanPetersson.Nebentypus.NebentypusAssembly

/-!
# The nebentypus bound at a sufficiently large level

Let `N ≥ 5` with `5 ∣ N` or `7 ∣ N`, let `k ≥ 2`, and let `f` be a cusp form of weight `k`, level
`N` and character `χ` with `a₁(f) = 1`. If `f` is a Hecke eigenform at a prime `p ∤ N`, then
`‖a_p(f)‖ ≤ 2 p^((k-1)/2)`.

## Main results

* `norm_coeffχ_le_of_five_le`: the bound `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` at such a level `N`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open CongruenceSubgroup ModularForm
open RamanujanPetersson
open RamanujanPeterssonGeneral

/-- **Ramanujan–Petersson bound with character, large level.** Let `N ≥ 5` with `5 ∣ N` or `7 ∣ N`,
`k ≥ 2`, and `f` a cusp form of weight `k`, level `N` and character `χ` with `a₁(f) = 1`. If `f` is
a Hecke eigenform at the prime `p ∤ N`, then `‖a_p(f)‖ ≤ 2 p^((k-1)/2)`. -/
theorem norm_coeffχ_le_of_five_le
    (N : ℕ) [NeZero N]
    (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N)
    (k : ℤ) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ N)
    (f : NebentypusCuspForm N k χ)
    (h1 : coeffχ f 1 = 1)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (c : ℂ) (he : IsHeckeEigenformAtχ f p c) :
    ‖coeffχ f p‖ ≤ 2 * ramanujanRadius p k := by
  obtain ⟨w, rfl⟩ :
      ∃ w : ℕ, k = (w : ℤ) + 2 :=
    ⟨(k - 2).toNat, by omega⟩
  have hf0 : f.toCuspForm ≠ 0 := by
    intro hf
    have hz : coeffχ f 1 = 0 := by
      unfold coeffχ RamanujanPeterssonNebentypus.coeff
      rw [hf]
      simp [UpperHalfPlane.qExpansion_zero]
    rw [h1] at hz
    exact one_ne_zero hz
  have hχ :
      χ (-1) = centralScalar w :=
    character_neg_one_eq_centralScalar w f hf0
  obtain ⟨V, _, _, _, Tp, D, hcomm, hV,
      Cmod, dmod, hCmod, hmod⟩ :=
    modular_side_parity N hN hN0 w p hpN
  obtain ⟨v, hv, hTv, hDv⟩ :=
    hV χ hχ f c hf0 he
  obtain ⟨L, M, hM, hL, hgeomExact⟩ :=
    geometric_side_parity N hN0 w p hpN
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd
      (Fact.out : p.Prime)).2 hpN
  have hr :
      0 ≤ ramanujanRadius p ((w : ℤ) + 2) := by
    unfold ramanujanRadius
    positivity
  let oriented : ℕ → ℂ := fun n =>
    (ellSumLevel (GaloisField p n) N
      (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
        (variableChangeCard (p ^ n) : ℂ)
  have hgeom : ∀ n, 1 ≤ n →
      ‖oriented n -
          ((L.map (· ^ n)).sum -
            (M.map (· ^ n)).sum)‖ ≤
        (0 : ℝ) * (n + 1) ^ (0 : ℕ) *
          ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    intro n hn
    dsimp only [oriented]
    rw [hgeomExact n hn, sub_self, norm_zero]
    simp
  have hc :=
    norm_nebentypus_eigenvalue_le_of_powerSum_comparison
      χ Tp D hcomm p hcop ((w : ℤ) + 2) c
      v hv hTv hDv oriented
      (bigMain p ((w : ℤ) + 2)) L M
      Cmod 0
      (ramanujanRadius p ((w : ℤ) + 2))
      dmod 0 hCmod (by norm_num) hr
      hL hM hmod hgeom
  have hcp : c = coeffχ f p :=
    eigenvalue_eq_coeffχ h1 (Fact.out : p.Prime) he
  rwa [hcp] at hc

end RamanujanPeterssonNebentypus
