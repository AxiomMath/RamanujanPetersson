module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs

/-!
# Lifting primitive vectors to `SL₂(ℤ)`

A vector `x ∈ (ℤ/N)²` of additive order `N` is the bottom row mod `N` of some `γ ∈ SL₂(ℤ)`, so
`liftSL N x` has bottom row `x` mod `N`; matrices with the same bottom row mod `N` act identically
on cusp forms for `Γ₀(N)`.

## Main results

* `isCoprime_exists_int_lifts_an1`: coprime residues modulo `d` lift to coprime integers.
* `exists_lift_an1`: a primitive vector `x ∈ (ℤ/N)²` is the bottom row of some `γ ∈ SL₂(ℤ)` mod
  `N`.
* `liftSL_row_an1`: `liftSL N x` has bottom row `x` mod `N`.
* `slash_eq_of_row_an1`: matrices with the same bottom row mod `N` act identically on
  `Γ₀(N)`-forms.

(Surjectivity proof adapted from TauCeti `IsCoprime.exists_int_lifts` /
`SpecialLinearGroup.map_intCast_zmod_surjective`, Apache-2.0.)
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma isCoprime_emod_an1 {d : ℕ} {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _

/-- Coprime residues modulo `d` lift to coprime integers. -/
theorem isCoprime_exists_int_lifts_an1 {d : ℕ} {a c : ZMod d} (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    exact ⟨a₁, d, rfl, by simp, ((ZMod.coe_int_isUnit_iff_isCoprime a₁ d).mp hunit).symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle))
      (isCoprime_emod_an1 hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]

/-- A vector of order `N` in `(ℤ/N)²` has coprime coordinates. -/
theorem isCoprime_of_addOrderOf_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    IsCoprime (x 0) (x 1) := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x 0)
  obtain ⟨c, hc⟩ := ZMod.intCast_surjective (x 1)
  set m := Int.gcd a c with hm
  set d := Nat.gcd m N with hd
  have hdN : d ∣ N := Nat.gcd_dvd_right _ _
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hda : (d : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_left a c)
  have hdc : (d : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.gcd_dvd_right a c)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN hNpos
  have hsmul : (N / d) • x = 0 := by
    have key : ∀ b : ℤ, (d : ℤ) ∣ b → ((N / d : ℕ) • ((b : ℤ) : ZMod N)) = 0 := by
      intro b hb
      obtain ⟨b', rfl⟩ := hb
      obtain ⟨N', hN'⟩ := hdN
      have : N / d = N' := by rw [hN']; exact Nat.mul_div_cancel_left _ hdpos
      rw [this, nsmul_eq_mul]
      have : ((N' : ℕ) : ZMod N) * (((d * b' : ℤ)) : ZMod N) = ((N : ℤ) * b' : ℤ) := by
        push_cast; rw [hN']; push_cast; ring
      rw [this]
      have : ((N : ℤ) : ZMod N) = 0 := by simp
      push_cast at this ⊢
      simp
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply]
      rw [← ha]; exact key a hda
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply]
      rw [← hc]; exact key c hdc
  have hdiv : N ∣ N / d := by
    have := addOrderOf_dvd_of_nsmul_eq_zero hsmul
    rwa [hx] at this
  have hd1 : d = 1 := by
    have hle : N / d ≤ N := Nat.div_le_self _ _
    have hpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdN) hdpos
    have heq : N / d = N := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
    have := Nat.div_mul_cancel hdN
    rw [heq] at this
    nlinarith
  have hcop : IsCoprime (m : ℤ) (N : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact hd1
  obtain ⟨s, t, hst⟩ := hcop
  have hbez : (m : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := Int.gcd_eq_gcd_ab a c
  refine ⟨(s * Int.gcdA a c : ℤ), (s * Int.gcdB a c : ℤ), ?_⟩
  have h1 : (s * Int.gcdA a c) * a + (s * Int.gcdB a c) * c + t * N = 1 := by
    rw [← hst, hbez]; ring
  have h2 := congrArg (fun z : ℤ => (z : ZMod N)) h1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at h2
  rw [← ha, ← hc]
  push_cast
  linear_combination h2

/-- A vector `x ∈ (ZMod N)²` of additive order `N` is the bottom row mod `N` of some `γ ∈ SL₂(ℤ)`.
-/
theorem exists_lift_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
  obtain ⟨a₀, c₀, ha, hc, hcop⟩ := isCoprime_exists_int_lifts_an1 (isCoprime_of_addOrderOf_an1 hx)
  obtain ⟨τ, h0, h1⟩ := (hcop.symm.neg_right).exists_SL2_col (0 : Fin 2)
  refine ⟨τ⁻¹, ?_⟩
  funext i
  fin_cases i
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h1, ← ha]
  · simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h0, ← hc]

/-- `liftSL N x` has bottom row `x` mod `N`, for primitive `x`. -/
theorem liftSL_row_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    (fun i => ((liftSL N x 1 i : ℤ) : ZMod N)) = x :=
  Classical.epsilon_spec (p := fun γ : SL(2, ℤ) => (fun i => ((γ 1 i : ℤ) : ZMod N)) = x)
    (exists_lift_an1 hx)

/-- Matrices with the same bottom row mod `N` act in the same way on forms for `Γ₀(N)`. -/
theorem slash_eq_of_row_an1 {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (A B : SL(2, ℤ))
    (h : ∀ i, ((A 1 i : ℤ) : ZMod N) = ((B 1 i : ℤ) : ZMod N)) :
    (⇑f ∣[k] A) = ⇑f ∣[k] B := by
  have hmem : A * B⁻¹ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    push_cast
    rw [h0, h1]
    ring
  have hA : A = (A * B⁻¹) * B := by group
  conv_lhs => rw [hA]
  rw [SlashAction.slash_mul]
  congr 1
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hmem)

end RamanujanPeterssonGeneral
