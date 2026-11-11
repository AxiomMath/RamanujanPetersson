module

public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Hasse
public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Aut
public import RamanujanPetersson.EllipticCurve.Supersingular.Basic

/-!
# The mass bound `∑ 1/#Aut ≤ (p - 1)/24` for the trace-`2s` classes

Let `F` have `q = pⁿ = s²` elements with `p ≥ 5`, `p ∣ 2s` and `12 ∣ q - 1`. Summed over
representatives of the scaling classes of nonsingular curves `y² = x³ + a x + b` over `F` with
trace of Frobenius `2s`, the weights `1 / autCard (a, b)` total at most `(p - 1) / 24`. Distinct
classes have distinct supersingular `j`-invariants, and `autCard (a, b) ≥ 2 · jAutIndex j`, so the
sum is at most half of `∑_j 1 / jAutIndex j = (p - 1) / 12`, the Eichler–Deuring mass formula
(`RamanujanPetersson.sum_inv_jAutIndex_supersingularJ`).

## Main results

* `sum_inv_autCard_le`: the bound `∑_{x ∈ X} 1 / autCard x ≤ (p - 1) / 24`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Finset

/-- Let `F` have `q = pⁿ` elements, `p ≥ 5`, `n ≥ 1`, with `q = s²`, `p ∣ 2s` and `12 ∣ q - 1`. If
`X` is a finite set of pairs `(a, b)` with `4a³ + 27b² ≠ 0` and `traceFrob (shortW a b) = 2s`, no
two distinct elements of which are related by a scaling `scaleAB u`, then
`∑_{x ∈ X} 1 / autCard x ≤ (p - 1) / 24`. -/
theorem sum_inv_autCard_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p n : ℕ) [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) (hcard : Fintype.card F = p ^ n)
    (hn : 1 ≤ n) (s : ℤ) (hq : (Fintype.card F : ℤ) = s ^ 2) (hpd : (p : ℤ) ∣ 2 * s)
    (h12 : 12 ∣ Fintype.card F - 1) (X : Finset (F × F))
    (hX1 : ∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = 2 * s)
    (hX2 : ∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) :
    ∑ x ∈ X, 1 / (autCard x : ℚ) ≤ ((p : ℚ) - 1) / 24 := by
  classical
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff F p 2).1 h20))
  have h3 : (3 : F) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : F) = 0 := by exact_mod_cast h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff F p 3).1 h30)
    omega
  let K := AlgebraicClosure F
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  let f : F →+* K := algebraMap F K
  have hfi : Function.Injective f := f.injective
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h2
    rwa [map_ofNat f 2] at this
  have h3K : (3 : K) ≠ 0 := by
    have := (map_ne_zero_iff f hfi).2 h3
    rwa [map_ofNat f 3] at this
  have hnsK : ∀ x ∈ X, 4 * f x.1 ^ 3 + 27 * f x.2 ^ 2 ≠ 0 := by
    intro x hx
    have := (map_ne_zero_iff f hfi).2 (hX1 x hx).1
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat f 4, map_ofNat f 27] at this
  let φ : F × F → K := fun x => jShort (f x.1) (f x.2)
  let S : Finset K :=
    (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset).image RamanujanPetersson.legendreJ
  have hS : ∀ j, j ∈ S ↔ j ∈ RamanujanPetersson.supersingularJ p K := by
    intro j
    rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K]
    simp [S]
  have hsum := RamanujanPetersson.sum_inv_jAutIndex_supersingularJ p hp5 K S hS
  have hmem : ∀ x ∈ X, φ x ∈ S := by
    intro x hx
    rw [hS]
    refine jShort_mem_ssJSetHasse p n hcard hn hp2 x.1 x.2 (hX1 x hx).1 ?_ K
    rw [(hX1 x hx).2]; exact hpd
  have hinj : Set.InjOn φ X := by
    intro x hx y hy hxy
    have hj := (jShort_eq_iff h2K h3K _ _ _ _ (hnsK x hx) (hnsK y hy)).1 hxy
    have hj' : x.1 ^ 3 * y.2 ^ 2 = y.1 ^ 3 * x.2 ^ 2 := by
      apply hfi
      simpa using hj
    obtain ⟨μ, hμ⟩ := exists_scaleAB_of_same_j h2 s hq x y (hX1 x hx).1 (hX1 y hy).1
      (hX1 x hx).2 (hX1 y hy).2 hj'
    exact hX2 x hx y hy μ hμ
  have hterm : ∀ x ∈ X,
      1 / (autCard x : ℚ) ≤ 1 / 2 * ((RamanujanPetersson.jAutIndex (φ x) : ℚ))⁻¹ := by
    intro x hx
    obtain ⟨a, b⟩ := x
    have hns := (hX1 (a, b) hx).1
    have hnK := hnsK (a, b) hx
    have hge := autCard_ge h12 (a, b)
    have hw : 2 * RamanujanPetersson.jAutIndex (φ (a, b)) =
        (if (a, b).1 = 0 then 6 else if (a, b).2 = 0 then 4 else 2) := by
      simp only [RamanujanPetersson.jAutIndex, φ]
      have n2 : (1728 : K) ≠ 0 := by
        have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
        rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2K) (pow_ne_zero _ h3K)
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
    have hpos : (0 : ℚ) < 2 * RamanujanPetersson.jAutIndex (φ (a, b)) := by
      have := RamanujanPetersson.jAutIndex_pos (φ (a, b)); positivity
    have hle : ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) ≤ (autCard (a, b) : ℚ) := by
      rw [hw]; exact_mod_cast hge
    have : 1 / (autCard (a, b) : ℚ) ≤ 1 / ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hpos) hle
    calc 1 / (autCard (a, b) : ℚ)
        ≤ 1 / ((2 * RamanujanPetersson.jAutIndex (φ (a, b)) : ℕ) : ℚ) := this
      _ = 1 / 2 * ((RamanujanPetersson.jAutIndex (φ (a, b)) : ℚ))⁻¹ := by push_cast; field_simp
  calc ∑ x ∈ X, 1 / (autCard x : ℚ)
      ≤ ∑ x ∈ X, 1 / 2 * ((RamanujanPetersson.jAutIndex (φ x) : ℚ))⁻¹ := Finset.sum_le_sum hterm
    _ = 1 / 2 * ∑ j ∈ X.image φ, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / 2 * ∑ j ∈ S, ((RamanujanPetersson.jAutIndex j : ℚ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
        intro j hj
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
        exact hmem x hx
    _ = ((p : ℚ) - 1) / 24 := by rw [hsum]; ring

end RamanujanPetersson.SS3
