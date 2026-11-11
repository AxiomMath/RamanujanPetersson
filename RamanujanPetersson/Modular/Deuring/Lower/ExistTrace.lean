module

public import RamanujanPetersson.Modular.Deuring.Lower.SS3Exist
public import RamanujanPetersson.Modular.Deuring.Lower.Generic
public import RamanujanPetersson.Modular.Deuring.Lower.Twist
public import RamanujanPetersson.Modular.Deuring.Lower.Special

/-!
# Supersingular curves with trace exactly `2s` over a field of order `s²`

Let `F` be a finite field of characteristic `p ≥ 5` and order `pⁿ = s²`, `n ≥ 1` even. For every
nonsingular curve `y² = x³ + ax + b` over `F` whose `j`-invariant is supersingular, some
nonsingular short Weierstrass curve over `F` with the same `j`-invariant has trace of Frobenius
exactly `2s`.

## Main results

* `SS3.fix_sign`: a curve of trace `±2s` has a twist with the same `j`-invariant and trace `2s`.
* `SS3.trace_zero_of_ss_prime_field`: a supersingular curve over `ZMod p`, `p ≥ 5`, has trace `0`.
* `SS3.exists_model_with_trace`: the existence statement above.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS3

/-- If the nonsingular curve `shortW x.1 x.2` has trace of Frobenius `2s` or `-2s`, then some
nonsingular `shortW y.1 y.2` with the same `jShort` has trace exactly `2s`. -/
theorem fix_sign {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (s : ℤ)
    (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (ht : traceFrob (shortW x.1 x.2) = 2 * s ∨ traceFrob (shortW x.1 x.2) = -(2 * s)) :
    ∃ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧ jShort y.1 y.2 = jShort x.1 x.2 ∧
      traceFrob (shortW y.1 y.2) = 2 * s := by
  classical
  rcases ht with ht | ht
  · exact ⟨x, hx, rfl, ht⟩
  · obtain ⟨y, hy, hyj, hyt⟩ := exists_quadratic_twist h2 x.1 x.2 hx
    exact ⟨y, hy, hyj, by rw [hyt, ht]; ring⟩

/-- For a prime `p ≥ 5`, a nonsingular curve `y² = x³ + Ax + B` over `ZMod p` whose `j`-invariant
is supersingular (in an algebraically closed field `K` of characteristic `p`) has trace of
Frobenius `0`. -/
theorem trace_zero_of_ss_prime_field (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (A B : ZMod p)
    (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (K : Type*) [Field K] [IsAlgClosed K] [CharP K p]
    [Algebra (ZMod p) K]
    (hj : jShort (algebraMap (ZMod p) K A) (algebraMap (ZMod p) K B) ∈
      RamanujanPetersson.supersingularJ p K) :
    traceFrob (shortW A B) = 0 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hdvd := dvd_trace_of_jShort_mem (F := ZMod p) p 1 (by simp) le_rfl hp2 A B hAB K hj
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h20))
  have : (shortW A B).IsElliptic := shortW_isElliptic h2 A B hAB
  have : ExpChar (ZMod p) p := ExpChar.prime hp.out
  have hss : (shortW A B).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have := (WeierstrassCurve.isSupersingular_iff_frobeniusTrace_eq_zero p (shortW A B)
    (by simp) hp5).1 hss
  rw [traceFrob_eq_frobeniusTrace]; exact this

/-- Let `F` be a finite field of characteristic `p ≥ 5` with `#F = pⁿ = s²`, `n ≥ 1` even. If the
`j`-invariant of the nonsingular curve `y² = x³ + ax + b` is supersingular (in an algebraically
closed extension `K` of `F`), some nonsingular `shortW x.1 x.2` with the same `jShort` has trace of
Frobenius exactly `2s`. -/
theorem exists_model_with_trace {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (n : ℕ)
    (hcard : Fintype.card F = p ^ n) (hn : Even n) (hn1 : 1 ≤ n) (s : ℤ)
    (hq : (Fintype.card F : ℤ) = s ^ 2) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p]
    (hj : jShort (algebraMap F K a) (algebraMap F K b) ∈ RamanujanPetersson.supersingularJ p K) :
    ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ jShort x.1 x.2 = jShort a b ∧
      traceFrob (shortW x.1 x.2) = 2 * s := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff F p 3).1 h30))
  obtain ⟨m, hm⟩ := hn
  have hm0 : m ≠ 0 := by omega
  have hcard2 : Fintype.card F = p ^ (2 * m) := by rw [hcard, hm]; ring_nf
  have hsr : s = (p : ℤ) ^ m ∨ s = -((p : ℤ) ^ m) := by
    have : s ^ 2 = ((p : ℤ) ^ m) ^ 2 := by
      rw [← hq, hcard2]; push_cast; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have htr : ∀ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 →
      (traceFrob (shortW x.1 x.2) = 2 * (p : ℤ) ^ m ∨
        traceFrob (shortW x.1 x.2) = -(2 * (p : ℤ) ^ m)) →
      ∃ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧ jShort y.1 y.2 = jShort x.1 x.2 ∧
        traceFrob (shortW y.1 y.2) = 2 * s := by
    intro x hx ht
    apply fix_sign h2 s x hx
    rcases hsr with rfl | rfl
    · exact ht
    · rcases ht with ht | ht
      · right; rw [ht]; ring
      · left; rw [ht]; ring
  have n3p : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 3).1 h30))
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h20))
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have hfin : Module.finrank (ZMod p) F = 2 * m := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [hcard2, ZMod.card] at this
    exact (Nat.pow_right_injective hp.out.two_le this).symm
  have hpm : ∀ x : F × F, (traceFrob (shortW x.1 x.2) = 2 * (-(p : ℤ)) ^ m) →
      (traceFrob (shortW x.1 x.2) = 2 * (p : ℤ) ^ m ∨
        traceFrob (shortW x.1 x.2) = -(2 * (p : ℤ) ^ m)) := by
    intro x hx
    rcases Nat.even_or_odd m with he | ho
    · left; rw [hx, he.neg_pow]
    · right; rw [hx, ho.neg_pow]; ring
  have n27F : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have n4F : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  by_cases ha : a = 0
  · have hj0 : jShort (algebraMap (ZMod p) K 0) (algebraMap (ZMod p) K 1) ∈
        RamanujanPetersson.supersingularJ p K := by
      have : jShort (algebraMap (ZMod p) K 0) (algebraMap (ZMod p) K 1) =
          jShort (algebraMap F K a) (algebraMap F K b) := by simp [jShort, ha]
      rw [this]; exact hj
    have hAB : 4 * (0 : ZMod p) ^ 3 + 27 * 1 ^ 2 ≠ 0 := by
      simp only [ne_eq]; norm_num
      intro h0
      have : (27 : ZMod p) = 3 ^ 3 := by norm_num
      rw [this] at h0
      exact pow_ne_zero 3 n3p h0
    have htr0 := trace_zero_of_ss_prime_field p hp5 0 1 hAB K hj0
    have hext := traceFrob_ext_of_trace_zero p 0 1 hAB h2p htr0 F m hfin
    simp only [map_zero, map_one] at hext
    obtain ⟨y, hy, hyj, hyt⟩ := htr (0, 1) (by simpa using n27F) (hpm (0, 1) hext)
    exact ⟨y, hy, by rw [hyj]; simp [jShort, ha], hyt⟩
  by_cases hb : b = 0
  · have hj0 : jShort (algebraMap (ZMod p) K 1) (algebraMap (ZMod p) K 0) ∈
        RamanujanPetersson.supersingularJ p K := by
      have : jShort (algebraMap (ZMod p) K 1) (algebraMap (ZMod p) K 0) =
          jShort (algebraMap F K a) (algebraMap F K b) := by
        have hfa : algebraMap F K a ≠ 0 := by simpa using ha
        have h4K : (4 : K) ≠ 0 := by
          have := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).2 n4F
          rwa [map_ofNat (algebraMap F K) 4] at this
        rw [hb, map_zero, map_zero, map_one, jShort_b_zero h4K _ (by simp), jShort_b_zero h4K _ hfa]
      rw [this]; exact hj
    have hAB : 4 * (1 : ZMod p) ^ 3 + 27 * 0 ^ 2 ≠ 0 := by
      norm_num
      intro h0
      have : (4 : ZMod p) = 2 ^ 2 := by norm_num
      rw [this] at h0
      exact pow_ne_zero 2 h2p h0
    have htr0 := trace_zero_of_ss_prime_field p hp5 1 0 hAB K hj0
    have hext := traceFrob_ext_of_trace_zero p 1 0 hAB h2p htr0 F m hfin
    simp only [map_zero, map_one] at hext
    obtain ⟨y, hy, hyj, hyt⟩ := htr (1, 0) (by simpa using n4F) (hpm (1, 0) hext)
    refine ⟨y, hy, ?_, hyt⟩
    rw [hyj, hb, jShort_b_zero n4F _ one_ne_zero, jShort_b_zero n4F _ ha]
  · have hdvd := dvd_trace_of_jShort_mem p n hcard hn1 hp2 a b h K hj
    have hgen := trace_eq_pm_of_ss_generic p h2 h3 m hm0 hcard2 a b ha hb h hdvd
    obtain ⟨y, hy, hyj, hyt⟩ := htr (a, b) h hgen
    exact ⟨y, hy, hyj, hyt⟩

end RamanujanPetersson.SS3
