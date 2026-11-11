module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs

/-!
# Lifting primitive vectors to `SL₂(ℤ)`

Every `x ∈ (ℤ/N)²` of additive order `N` is the bottom row of some `γ ∈ SL₂(ℤ)` mod `N`; hence
`liftSL N x` has bottom row `x` mod `N`.

## Main results

* `exists_coprime_lift_an3`: `x` lifts to a pair of coprime integers.
* `liftSL_spec_an3`: the bottom row of `liftSL N x` reduces to `x` mod `N`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson CongruenceSubgroup
open scoped MatrixGroups ModularForm

/-- Every `x ∈ (ZMod N)²` of additive order `N` lifts to a pair `(c, d)` of coprime integers:
`c ≡ x 0` and `d ≡ x 1` mod `N`. -/
theorem exists_coprime_lift_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set a' : ℕ := (x 0).val + N with ha'
  set b' : ℕ := (x 1).val with hb'
  have ha'c : ((a' : ℕ) : ZMod N) = x 0 := by simp [ha']
  have hb'c : ((b' : ℕ) : ZMod N) = x 1 := by simp [hb']
  have ha0 : a' ≠ 0 := by omega
  have hprim : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b' → q ∣ N → False := by
    intro q hq hqa hqb hqN
    obtain ⟨m, hm⟩ := hqN
    have hq2 := hq.two_le
    have hmN : m < N := by
      rcases Nat.eq_zero_or_pos m with h | h
      · omega
      · nlinarith
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have : m • x = 0 := by
      funext i
      obtain ⟨k0, hk0⟩ := hqa
      obtain ⟨k1, hk1⟩ := hqb
      fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← ha'c, hk0]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k0) = (q * m) * k0 := by ring
          _ = 0 := by simp [this]
      · simp only [Fin.mk_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
        rw [← hb'c, hk1]
        push_cast
        have : ((q * m : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
        push_cast at this
        calc (m : ZMod N) * (q * k1) = (q * m) * k1 := by ring
          _ = 0 := by simp [this]
    have h1 : addOrderOf x ∣ m := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hx] at h1
    exact absurd (Nat.le_of_dvd hm0 h1) (by omega)
  classical
  set S : Finset ℕ := a'.primeFactors.filter (fun q => ¬ q ∣ b') with hS
  set t : ℕ := ∏ q ∈ S, q with ht
  have hcop : Nat.Coprime a' (b' + t * N) := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqd
    by_cases hqb : q ∣ b'
    · have hqtN : q ∣ t * N := (Nat.dvd_add_right hqb).mp hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqtN with h | h
      · obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp h
        have hsp : s.Prime := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hs).1)
        have := (Nat.prime_dvd_prime_iff_eq hq hsp).mp hqs
        subst this
        exact (Finset.mem_filter.mp hs).2 hqb
      · exact hprim q hq hqa hqb h
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqa, ha0⟩, hqb⟩
      have hqt : q ∣ t := Finset.dvd_prod_of_mem _ hqS
      exact hqb ((Nat.dvd_add_left (Dvd.dvd.mul_right hqt N)).mp hqd)
  refine ⟨(a' : ℤ), ((b' + t * N : ℕ) : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, ?_, ?_⟩
  · simpa using ha'c
  · push_cast
    simp [hb'c.symm, ZMod.natCast_self]

/-- For `x ∈ (ZMod N)²` of additive order `N`, the bottom row of `liftSL N x` reduces to `x` mod
`N`. -/
theorem liftSL_spec_an3 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) (i : Fin 2) :
    (((liftSL N x) 1 i : ℤ) : ZMod N) = x i := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_an3 N x hx
  obtain ⟨γ, h0, h1⟩ := hcd.exists_SL2_row 1
  have : ∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = x := by
    refine ⟨γ, ?_⟩
    funext j
    fin_cases j
    · simpa [h0] using hc
    · simpa [h1] using hd
  have := Classical.epsilon_spec this
  exact congrFun this i

end RamanujanPeterssonGeneral
