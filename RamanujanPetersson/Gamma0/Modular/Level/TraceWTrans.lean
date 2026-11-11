module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Transitivity of `SL₂(ℤ)` on primitive vectors mod `N`

Every primitive vector `x ∈ (ZMod N)²` (of additive order `N`) is `(0, 1) · g` for some
`g ∈ SL₂(ℤ)`: its entries lift to coprime integers `c`, `d`, which form the bottom row of a matrix
in `SL₂(ℤ)`.

## Main results

* `gcd_eq_one_of_addOrderOf_trw`: the entries of a primitive vector are coprime to each other and
  `N`.
* `exists_coprime_lift_trw`: a primitive vector lifts to a pair of coprime integers.
* `exists_sl2_rowAct_trw`: a primitive vector is `(0, 1) · g` for some `g ∈ SL₂(ℤ)`.
* `addOrderOf_zero_one_trw`: `(0, 1)` is primitive.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- If `g ∣ N` and `g` divides the representative `y.val` of `y ∈ ZMod N`, then
`(N / g) • y = 0`. -/
theorem smul_div_eq_zero_trw (N : ℕ) [NeZero N] (g : ℕ) (hN : g ∣ N) (y : ZMod N) (hy : g ∣ y.val) :
    (N / g) • y = 0 := by
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨a, ha⟩ := hy
  obtain ⟨n, hn⟩ := hN
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hn; exact absurd hn (NeZero.ne N)
    · exact h
  rw [ha, hn, Nat.mul_div_cancel_left _ hg]
  exact ⟨a, by ring⟩

/-- If `x ∈ (ZMod N)²` has additive order `N`, then `gcd(x₀, gcd(x₁, N)) = 1`, for the
representatives `x₀, x₁ ∈ [0, N)` of the entries. -/
theorem gcd_eq_one_of_addOrderOf_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    Nat.gcd (x 0).val (Nat.gcd (x 1).val N) = 1 := by
  set g := Nat.gcd (x 0).val (Nat.gcd (x 1).val N) with hg
  have h0 : g ∣ (x 0).val := Nat.gcd_dvd_left _ _
  have h1 : g ∣ (x 1).val := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hN : g ∣ N := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hN (Nat.pos_of_ne_zero (NeZero.ne N))
  have key : (N / g) • x = 0 := by
    funext i
    fin_cases i
    · exact smul_div_eq_zero_trw N g hN _ h0
    · exact smul_div_eq_zero_trw N g hN _ h1
  have hdvd : N ∣ N / g := by
    have := addOrderOf_dvd_of_nsmul_eq_zero key
    rwa [hx] at this
  have hle : N / g ≤ N := Nat.div_le_self _ _
  have hpos : 0 < N / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hN) hgpos
  have heq : N / g = N := le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  by_contra hne
  have : 2 ≤ g := by omega
  have : N / g < N := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) this
  omega

/-- If `gcd a (gcd b d) = 1` and `d ≠ 0`, some `p` makes `a * p + b` coprime to `d`. -/
theorem exists_coprime_mul_add_trw (a b d : ℕ) (hd : d ≠ 0)
    (h : Nat.gcd a (Nat.gcd b d) = 1) : ∃ p, Nat.Coprime (a * p + b) d := by
  refine ⟨∏ q ∈ d.primeFactors with ¬ q ∣ b, q, ?_⟩
  refine Nat.coprime_of_dvd fun q hq hqab hqd => ?_
  have hqd' : q ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqd, hd⟩
  by_cases hqb : q ∣ b
  · have hqa : q ∣ a * (∏ q ∈ d.primeFactors with ¬ q ∣ b, q) := (Nat.dvd_add_left hqb).1 hqab
    have hq1 : ¬ q ∣ a := fun hqa' =>
      hq.one_lt.ne' (Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hqa' (Nat.dvd_gcd hqb hqd)))
    rcases (Nat.Prime.dvd_mul hq).1 hqa with h1 | h1
    · exact hq1 h1
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 h1
      have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1)).1 hqr
      subst this
      exact (Finset.mem_filter.1 hr).2 hqb
  · have hqp : q ∣ ∏ q ∈ d.primeFactors with ¬ q ∣ b, q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hqd', hqb⟩)
    exact hqb ((Nat.dvd_add_right (Dvd.dvd.mul_left hqp a)).1 hqab)

/-- A vector `x ∈ (ZMod N)²` of additive order `N` lifts to coprime integers `c`, `d` with `c ≡ x₀`
and `d ≡ x₁` mod `N`. -/
theorem exists_coprime_lift_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hg := gcd_eq_one_of_addOrderOf_trw N x hx
  by_cases hb : (x 1).val = 0
  · refine ⟨((x 0).val : ℕ), N, ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      rw [hb] at hg
      simpa using hg
    · simp
    · have : x 1 = 0 := (ZMod.val_eq_zero _).1 hb
      simp [this]
  · obtain ⟨p, hp⟩ := exists_coprime_mul_add_trw
      (a := N) (b := (x 0).val) (d := (x 1).val) hb
      (by simpa [Nat.gcd_comm, Nat.gcd_assoc, Nat.gcd_left_comm] using hg)
    refine ⟨((N * p + (x 0).val : ℕ) : ℤ), ((x 1).val : ℕ), ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact hp
    · simp
    · simp

/-- Every `x ∈ (ZMod N)²` of additive order `N` is `(0, 1) · g` for some `g ∈ SL₂(ℤ)`. -/
theorem exists_sl2_rowAct_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, rowAct N ![0, 1] (g : Mat2) = x := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_trw N x hx
  obtain ⟨u, v, huv⟩ := hcd
  refine ⟨⟨!![v, -u; c, d], by simp [Matrix.det_fin_two]; linarith⟩, ?_⟩
  ext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc, hd]

/-- `(0, 1) ∈ (ZMod N)²` has additive order `N`. -/
theorem addOrderOf_zero_one_trw (N : ℕ) [NeZero N] : addOrderOf (![0, 1] : PVec N) = N := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    funext i
    fin_cases i <;> simp
  · have h := addOrderOf_nsmul_eq_zero (![0, 1] : PVec N)
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1
    simpa [ZMod.natCast_eq_zero_iff] using h1

end RamanujanPeterssonGeneral
