module

public import RamanujanPetersson.Gamma0.Defs

/-!
# Raising the level of a cusp form on `Γ₀(N)`

For `N ∣ M`, `Γ₀(M) ≤ Γ₀(N)`, so a cusp form on `Γ₀(N)` is a cusp form on `Γ₀(M)` with the same
`q`-expansion coefficients.

## Main definitions

* `restrictCF h F`: a cusp form for `Γ`, as a cusp form for a subgroup `Γ' ≤ Γ`.

## Main results

* `exists_restrict`: a cusp form on `Γ₀(N)` has the same coefficients as a cusp form on `Γ₀(M)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open CongruenceSubgroup

/-- A cusp form `F` for `Γ`, as a cusp form for a subgroup `Γ' ≤ Γ` (the same function). -/
def restrictCF {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ) (F : CuspForm Γ k) :
    CuspForm Γ' k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)

/-- For `N ∣ M` with `M ≠ 0`, every cusp form `f` of weight `k` on `Γ₀(N)` has a cusp form `g` of
weight `k` on `Γ₀(M)` with `coeff g n = coeff f n` for all `n`. -/
theorem exists_restrict {N M : ℕ} [NeZero M] (hNM : N ∣ M) {k : ℤ} (f : CuspForm (Gamma0 N) k) :
    ∃ g : CuspForm (Gamma0 M) k, ∀ n, coeff g n = coeff f n := by
  have hle : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨A, ?_, rfl⟩
    rw [SetLike.mem_coe, Gamma0_mem] at hA ⊢
    have hM : (M : ℤ) ∣ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hA
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((Int.natCast_dvd_natCast.mpr hNM).trans hM)
  exact ⟨restrictCF hle f, fun n => rfl⟩

end RamanujanPeterssonGeneral
