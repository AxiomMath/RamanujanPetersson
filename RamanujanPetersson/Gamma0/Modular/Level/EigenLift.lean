module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs

/-!
# Lifting primitive vectors to `SL₂(ℤ)`

A vector `x ∈ (ZMod N)²` of additive order `N` is the bottom row mod `N` of a matrix in `SL₂(ℤ)`,
so the bottom row of `liftSL N x` is `x` mod `N`. Two matrices of `SL₂(ℤ)` whose bottom rows are
proportional mod `N` differ by an element of `Γ₀(N)`. For a cusp form `f` on `Γ₀(N)` and `x` of
additive order `N`, the families `famF N k f` and `eichFam N w f` take the same value at `-x` as at
`x`.

## Main results

* `exists_lift_row`: a vector of additive order `N` in `(ZMod N)²` is the bottom row mod `N` of
  some `γ ∈ SL₂(ℤ)`.
* `liftSL_row`: for such `x`, the bottom row of `liftSL N x` is `x` mod `N`.
* `mul_inv_mem_Gamma0`: if the bottom row of `γ'` is `u` times that of `γ` mod `N`, then
  `γ' * γ⁻¹ ∈ Γ₀(N)`.
* `famF_neg`, `eichFam_neg`: `famF N k f (-x) = famF N k f x` and
  `eichFam N w f (-x) = eichFam N w f x` for `x` of additive order `N`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral.An4

open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm

/-- Every `x : PVec N` of additive order `N` is the bottom row mod `N` of some `γ ∈ SL₂(ℤ)`. -/
theorem exists_lift_row (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set c : ℕ := if (x 0).val = 0 then N else (x 0).val with hc
  set d₀ : ℕ := (x 1).val with hd₀
  have hcpos : 0 < c := by
    rw [hc]; split_ifs with h
    · exact hN
    · omega
  have hcc : ((c : ℕ) : ZMod N) = x 0 := by
    rw [hc]; split_ifs with h
    · rw [ZMod.natCast_self]
      have : x 0 = 0 := by simpa [ZMod.val_eq_zero] using h
      exact this.symm
    · exact ZMod.natCast_zmod_val _
  have hdd : ((d₀ : ℕ) : ZMod N) = x 1 := ZMod.natCast_zmod_val _
  have key : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ d₀ → ¬ p ∣ N := by
    intro p hp hpc hpd hpN
    have h0 : (N / p) • x = 0 := by
      ext i
      fin_cases i
      · obtain ⟨k, hk⟩ := hpc
        have : ((N / p : ℕ) : ZMod N) * x 0 = 0 := by
          rw [← hcc, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          refine ⟨k, ?_⟩
          rw [hk]
          obtain ⟨m, hm⟩ := hpN
          rw [hm, Nat.mul_div_cancel_left _ hp.pos]
          ring
        simpa [nsmul_eq_mul] using this
      · obtain ⟨k, hk⟩ := hpd
        have : ((N / p : ℕ) : ZMod N) * x 1 = 0 := by
          rw [← hdd, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          refine ⟨k, ?_⟩
          rw [hk]
          obtain ⟨m, hm⟩ := hpN
          rw [hm, Nat.mul_div_cancel_left _ hp.pos]
          ring
        simpa [nsmul_eq_mul] using this
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hx] at hdvd
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos) hdvd
    have : N / p < N := Nat.div_lt_self hN hp.one_lt
    omega
  classical
  set t : ℕ := ∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ d₀), p with ht
  set d : ℕ := d₀ + t * N with hd
  have hcop : Nat.Coprime c d := by
    refine Nat.coprime_of_dvd fun p hp hpc hpd => ?_
    by_cases hpd₀ : p ∣ d₀
    · have h1 : p ∣ t * N := (Nat.dvd_add_right hpd₀).mp hpd
      rcases hp.dvd_mul.mp h1 with h2 | h2
      · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h2
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp hq).1)).mp hpq
        exact (Finset.mem_filter.mp hq).2 (this ▸ hpd₀)
      · exact key p hp hpc hpd₀ h2
    · have hmem : p ∈ c.primeFactors.filter (fun p => ¬ p ∣ d₀) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpc, hcpos.ne'⟩, hpd₀⟩
      have h1 : p ∣ t := Finset.dvd_prod_of_mem _ hmem
      exact hpd₀ ((Nat.dvd_add_left (h1.mul_right N)).mp hpd)
  have hcopZ : IsCoprime (c : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨g, hg0, hg1⟩ := hcopZ.exists_SL2_row 1
  refine ⟨g, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hg0]; simpa using hcc
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hg1, hd]
    push_cast
    rw [hdd]
    simp

/-- For `x` of additive order `N`, the bottom row of `liftSL N x` is `x` mod `N`. -/
theorem liftSL_row (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    (fun i => ((liftSL N x 1 i : ℤ) : ZMod N)) = x :=
  Classical.epsilon_spec (p := fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x)
    (exists_lift_row N x hx)

/-- If the bottom row of `γ'` is `u` times the bottom row of `γ` mod `N`, then `γ' * γ⁻¹ ∈ Γ₀(N)`.
-/
theorem mul_inv_mem_Gamma0 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) : γ' * γ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem]
  have : (γ' * γ⁻¹) 1 0 = γ' 1 0 * γ 1 1 - γ' 1 1 * γ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  rw [this]
  push_cast
  rw [h0, h1]
  ring

/-- For `x` of additive order `N` and a cusp form `f` on `Γ₀(N)`,
`famF N k f (-x) z = famF N k f x z`. -/
theorem famF_neg (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (x : PVec N)
    (hx : addOrderOf x = N) (z : ℂ) : famF N k f (-x) z = famF N k f x z := by
  unfold famF
  split_ifs with h
  · have hx' : addOrderOf (-x) = N := by rw [addOrderOf_neg]; exact hx
    have r1 := liftSL_row N x hx
    have r2 := liftSL_row N (-x) hx'
    have hmem : liftSL N (-x) * (liftSL N x)⁻¹ ∈ Gamma0 N := by
      refine mul_inv_mem_Gamma0 N _ _ (-1) ?_ ?_
      · have := congrFun r2 0
        have h' := congrFun r1 0
        rw [this, h']; simp
      · have := congrFun r2 1
        have h' := congrFun r1 1
        rw [this, h']; simp
    have hinv : (⇑f ∣[k] (liftSL N (-x) * (liftSL N x)⁻¹)) = ⇑f :=
      SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ _)
        (Subgroup.mem_map_of_mem _ hmem)
    have : liftSL N (-x) = (liftSL N (-x) * (liftSL N x)⁻¹) * liftSL N x := by group
    conv_lhs => rw [this, SlashAction.slash_mul, hinv]
  · rfl

/-- For `x` of additive order `N`, `eichFam N w f (-x) = eichFam N w f x`. -/
theorem eichFam_neg (N : ℕ) [NeZero N] (w : ℕ) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) : eichFam N w f (-x) = eichFam N w f x := by
  unfold eichFam
  have : famF N ((w : ℤ) + 2) f (-x) = famF N ((w : ℤ) + 2) f x :=
    funext (famF_neg N _ f x hx)
  rw [this]

end RamanujanPeterssonGeneral.An4
