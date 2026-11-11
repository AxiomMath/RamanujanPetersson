module

public import RamanujanPetersson.Modular.Deuring.Lower.SS3Exist
public import RamanujanPetersson.Modular.Deuring.Lower.SSjRange
public import RamanujanPetersson.Modular.Deuring.Lower.ExistTrace
public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Mass

/-!
# The lower bound for `traceCount t` when `t² = 4q`

For a prime `p ≥ 5`, `q = pⁿ` and `t² = 4q`,
`(q - 1)/2 · hurwitzP p 0 ≤ traceCount (GaloisField p n) t`. Here `hurwitzP p 0 = (p - 1)/12` is
the Eichler–Deuring mass `∑ 1/jAutIndex(j)` over the supersingular `j`-invariants `j`.

## Main results

* `two_mul_jAutIndex_eq`: `2 · jAutIndex (j(a, b))` is `6`, `4` or `2` according as `a = 0`,
  `b = 0` or neither.
* `traceCount_ge_of_sq_eq_four_mul`: the lower bound above.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset SS3



/-- For a ring homomorphism `f : F →+* K` of fields with `2 ≠ 0`, `3 ≠ 0` in `K` and
`4 (f a)³ + 27 (f b)² ≠ 0`, `2 * jAutIndex (jShort (f a) (f b))` is `6` if `a = 0`, `4` if `a ≠ 0`
and `b = 0`, and `2` otherwise. -/
theorem two_mul_jAutIndex_eq {F K : Type*} [Field F] [DecidableEq F] [Field K] [DecidableEq K]
    (f : F →+* K) (h2K : (2 : K) ≠ 0) (h3K : (3 : K) ≠ 0) (a b : F)
    (hnK : 4 * f a ^ 3 + 27 * f b ^ 2 ≠ 0) :
    2 * RamanujanPetersson.jAutIndex (jShort (f a) (f b)) =
      (if a = 0 then 6 else if b = 0 then 4 else 2) := by
  have hfi : Function.Injective f := f.injective
  have n2 : (1728 : K) ≠ 0 := by
    have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2K) (pow_ne_zero _ h3K)
  simp only [RamanujanPetersson.jAutIndex]
  by_cases ha : a = 0
  · have : jShort (f a) (f b) = 0 := (jShort_eq_zero_iff h2K h3K _ _ hnK).2 (by simp [ha])
    simp only [this]; simp [ha]
  · have hna : jShort (f a) (f b) ≠ 0 := fun h0 =>
      ha (hfi (by simpa using (jShort_eq_zero_iff h2K h3K _ _ hnK).1 h0))
    by_cases hb : b = 0
    · have : jShort (f a) (f b) = 1728 := (jShort_eq_1728_iff h2K h3K _ _ hnK).2 (by simp [hb])
      simp only [this]; simp [ha, hb, n2]
    · have hnb : jShort (f a) (f b) ≠ 1728 := fun h0 =>
        hb (hfi (by simpa using (jShort_eq_1728_iff h2K h3K _ _ hnK).1 h0))
      simp [hna, hnb, ha, hb]

/-- For a prime `p ≥ 5`, `n ≥ 1` and `t² = 4pⁿ`,
`(pⁿ - 1)/2 · hurwitzP p 0 ≤ traceCount (GaloisField p n) t`. -/
theorem traceCount_ge_of_sq_eq_four_mul (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 = 4 * (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p 0 ≤ (traceCount (GaloisField p n) t : ℚ) := by
  classical
  have hp : (p : ℕ).Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  obtain ⟨s, rfl⟩ : (2 : ℤ) ∣ t := by
    have : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p : ℤ) ^ n, by rw [ht]; ring⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  have hs : s ^ 2 = (p : ℤ) ^ n := by nlinarith
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  have hq : (Fintype.card (GaloisField p n) : ℤ) = s ^ 2 := by rw [hcard, hs]; push_cast; rfl
  have hn_even : Even n := by
    have h1 : s.natAbs ^ 2 = p ^ n := by
      have := congrArg Int.natAbs hs
      simpa [Int.natAbs_pow] using this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (show s.natAbs ∣ p ^ n from
      h1 ▸ Dvd.intro_left _ (pow_two _).symm)
    rw [hk, ← pow_mul] at h1
    have := Nat.pow_right_injective hp.two_le h1
    exact ⟨k, by omega⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h20))
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      ((CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h30))
  set F := GaloisField p n with hF
  let K := AlgebraicClosure F
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have h3K : (3 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h3
    rwa [map_ofNat f 3] at this
  let S : Finset K :=
    (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset).image RamanujanPetersson.legendreJ
  have hS : ∀ j, j ∈ S ↔ j ∈ RamanujanPetersson.supersingularJ p K := by
    intro j
    rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K]
    simp [S]
  have hsum := RamanujanPetersson.sum_inv_jAutIndex_supersingularJ p hp5 K S hS
  have key : ∀ j ∈ S, ∃ x : F × F, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW x.1 x.2) = 2 * s ∧ jShort (f x.1) (f x.2) = j := by
    intro j hj
    have hjss := (hS j).1 hj
    obtain ⟨j0, rfl⟩ := ssJ_mem_range p hp5 n hcard hn_even K j hjss
    obtain ⟨⟨a, b⟩, hab, hj0⟩ := exists_model_of_j h2 h3 j0
    simp only at hab hj0
    have hjab : jShort (f a) (f b) = f j0 := by rw [← hj0, jShort_map]
    obtain ⟨x, hx, hxj, hxt⟩ := exists_model_with_trace p hp5 n hcard hn_even hn s hq a b hab K
      (hjab ▸ hjss)
    exact ⟨x, hx, hxt, by rw [← jShort_map, hxj, hj0]⟩
  choose! xj hxj1 hxj2 hxj3 using key
  let O : K → Finset (F × F) := fun j => Finset.univ.image (fun u : Fˣ => scaleAB u (xj j))
  let Sset : Finset (F × F) := Finset.univ.filter
    (fun x => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 2 * s)
  have hcnt : traceCount F (2 * s) = Sset.card := rfl
  have hsub : ∀ j ∈ S, O j ⊆ Sset := by
    intro j hj y hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(nonsing_scale u _).2 (hxj1 j hj),
      (traceFrob_scale h2 u _ (hxj1 j hj)).trans (hxj2 j hj)⟩
  have hjinv : ∀ j ∈ S, ∀ y ∈ O j, jShort (f y.1) (f y.2) = j := by
    intro j hj y hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [scaleAB, map_mul, map_pow]
    rw [jShort_scale _ _ _ (by simp), hxj3 j hj]
  have hdisj : (S : Set K).PairwiseDisjoint O := by
    intro j hj j' hj' hne
    refine Finset.disjoint_left.2 fun y hy hy' => hne ?_
    rw [← hjinv j hj y hy, ← hjinv j' hj' y hy']
  have hO : ∀ j ∈ S, ((O j).card : ℚ) * (autCard (xj j) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    intro j hj
    have := orbit_card_mul_autCard (xj j)
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have : (((O j).card * autCard (xj j) : ℕ) : ℚ) = ((Fintype.card F - 1 : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast [h1] at this
    exact this
  have haut : ∀ j ∈ S, (autCard (xj j) : ℚ) ≤ 2 * (RamanujanPetersson.jAutIndex j : ℚ) := by
    intro j hj
    have hns := hxj1 j hj
    have hnK : 4 * f (xj j).1 ^ 3 + 27 * f (xj j).2 ^ 2 ≠ 0 := by
      have := (map_ne_zero_iff f hfi).2 hns
      rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
    have hw := two_mul_jAutIndex_eq f h2K h3K (xj j).1 (xj j).2 hnK
    rw [hxj3 j hj] at hw
    have hle := autCard_le (xj j) (by
      by_contra hcon
      push Not at hcon
      apply hns
      rw [hcon.1, hcon.2]; ring)
    have : autCard (xj j) ≤ 2 * RamanujanPetersson.jAutIndex j := by rw [hw]; exact hle
    exact_mod_cast this
  have hOge : ∀ j ∈ S, ((Fintype.card F : ℚ) - 1) / 2 * ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ ≤
      ((O j).card : ℚ) := by
    intro j hj
    have hw : (0 : ℚ) < RamanujanPetersson.jAutIndex j := by
      exact_mod_cast RamanujanPetersson.jAutIndex_pos j
    have h := hO j hj
    have hcn : (0 : ℚ) ≤ ((O j).card : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_left (haut j hj) hcn
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < 2), inv_eq_one_div,
      mul_one_div, div_le_iff₀ hw]
    nlinarith
  have hSset : (∑ j ∈ S, (O j).card) ≤ Sset.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card (Finset.biUnion_subset.2 hsub)
  have hHP : hurwitzP p 0 = ((p : ℚ) - 1) / 12 := by
    simp [hurwitzP, hurwitz]; ring
  rw [hcnt, hHP]
  have hqcast : (Fintype.card F : ℚ) = (p : ℚ) ^ n := by rw [hcard]; push_cast; rfl
  calc ((p : ℚ) ^ n - 1) / 2 * (((p : ℚ) - 1) / 12)
      = ((Fintype.card F : ℚ) - 1) / 2 * ∑ j ∈ S, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [hsum, hqcast]
    _ = ∑ j ∈ S, ((Fintype.card F : ℚ) - 1) / 2 * ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ S, ((O j).card : ℚ) := Finset.sum_le_sum hOge
    _ = ((∑ j ∈ S, (O j).card : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ (Sset.card : ℚ) := by exact_mod_cast hSset

end RamanujanPetersson
