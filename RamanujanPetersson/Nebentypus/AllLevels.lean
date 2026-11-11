module

public import RamanujanPetersson.Nebentypus.FixedLevel
public import RamanujanPetersson.Nebentypus.LevelRaiseGamma1

/-!
# The nebentypus bound at every level

For a cusp form `f` of weight `k ≥ 2`, level `N` and character `χ` with `a₁(f) = 1` that is a Hecke
eigenform at every prime `p ∤ N`: `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`. This removes
the hypotheses `5 ≤ N` and `5 ∣ N ∨ 7 ∣ N` of `norm_coeffχ_le_of_five_le`.

## Main results

* `norm_coeffχ_le`: `‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open CongruenceSubgroup ModularForm
open RamanujanPeterssonGeneral

/-- **Ramanujan–Petersson bound with character.** Let `f` be a cusp form of weight `k ≥ 2`, level
`N` and character `χ` with `a₁(f) = 1` that is a Hecke eigenform at every prime `p ∤ N`. Then
`‖a_p(f)‖ ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`. -/
theorem norm_coeffχ_le
    (N : ℕ) [NeZero N]
    (k : ℤ) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ N)
    (f : NebentypusCuspForm N k χ)
    (h1 : coeffχ f 1 = 1)
    (heigen : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ c : ℂ, IsHeckeEigenformAtχ f p c) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ‖coeffχ f p‖ ≤
        2 * ramanujanRadius p k := by
  intro p hp hpN
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨ℓ, hℓ5, hℓp, hℓprime, hℓ57⟩ :
      ∃ ℓ : ℕ, 5 ≤ ℓ ∧ ℓ ≠ p ∧ ℓ.Prime ∧
        (ℓ = 5 ∨ ℓ = 7) := by
    by_cases h5 : p = 5
    · exact
        ⟨7, by norm_num, by omega, by decide, Or.inr rfl⟩
    · exact
        ⟨5, le_rfl, fun h => h5 h.symm,
          Nat.prime_five, Or.inl rfl⟩
  have hNpos : 0 < N :=
    Nat.pos_of_ne_zero (NeZero.ne N)
  haveI : NeZero (N * ℓ) :=
    ⟨by
      have := hℓprime.pos
      positivity⟩
  have hNM : N ∣ N * ℓ := ⟨ℓ, rfl⟩
  let g :=
    restrictNebentypusCuspForm hNM f
  have hpℓ : ¬ p ∣ ℓ := fun h =>
    hℓp
      ((Nat.prime_dvd_prime_iff_eq hp hℓprime).mp h).symm
  have hpM : ¬ p ∣ N * ℓ := fun h => by
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hpN h
    · exact hpℓ h
  have hcopM : p.Coprime (N * ℓ) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 hpM
  have hlarge : 5 ≤ N * ℓ := by
    nlinarith
  obtain ⟨c, hc⟩ := heigen p hp hpN
  have hg1 : coeffχ g 1 = 1 := by
    rw [show g =
      restrictNebentypusCuspForm hNM f from rfl,
      coeffχ_restrictNebentypusCuspForm]
    exact h1
  have hgc : IsHeckeEigenformAtχ g p c := by
    rw [show g =
      restrictNebentypusCuspForm hNM f from rfl]
    exact isHeckeEigenformAtχ_restrict
      hNM f p c hcopM hc
  have hb :=
    norm_coeffχ_le_of_five_le
      (N * ℓ) hlarge
      (by
        rcases hℓ57 with rfl | rfl <;> simp)
      k hk
      (DirichletCharacter.changeLevel hNM χ)
      g hg1 p hpM c hgc
  rw [show g =
    restrictNebentypusCuspForm hNM f from rfl,
    coeffχ_restrictNebentypusCuspForm] at hb
  exact hb

end RamanujanPeterssonNebentypus
