module

public import RamanujanPetersson.EllipticCurve.Supersingular.Deuring
public import RamanujanPetersson.EllipticCurve.Supersingular.LegendreJ

/-!
# Supersingular `j`-invariants and the Eichler–Deuring mass formula

For a prime `p` and a field `K`, `supersingularJ p K` is the set of `j ∈ K` such that every
elliptic curve over `K` with `j`-invariant `j` has vanishing Hasse invariant. For `K` algebraically
closed of characteristic `p ≥ 3` it is the image under `legendreJ` of the roots of the Deuring
polynomial `H_{(p-1)/2}`, and for `p ≥ 5`, `∑_{j supersingular} 1 / jAutIndex j = (p - 1) / 12`
(the Eichler–Deuring mass formula `∑ 1/#Aut = (p - 1)/24`).

## Main definitions

* `supersingularJ`: the supersingular `j`-invariants at `p` in `K`.

## Main results

* `supersingularJ_eq_image_legendreJ`: the supersingular `j`-invariants are the images under
  `legendreJ` of the roots of `H_{(p-1)/2}`.
* `sum_inv_jAutIndex_supersingularJ`: the Eichler–Deuring mass formula.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPetersson

/-- The supersingular `j`-invariants at `p` in `K`: those `j` such that every elliptic curve over
`K` with `j`-invariant `j` has Hasse invariant `0`. -/
def supersingularJ (p : ℕ) (K : Type*) [Field K] : Set K :=
  {j | ∀ (W : WeierstrassCurve K) [W.IsElliptic], W.j = j → W.hasseInvariant p = 0}

section Helpers

variable {K : Type*} [Field K]

/-- The Legendre curve is elliptic when `l ≠ 0, 1` and `2 ≠ 0`. -/
theorem isElliptic_legendre {l : K} (h2 : (2 : K) ≠ 0) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    (WeierstrassCurve.legendre l).IsElliptic :=
  (TauCeti.isElliptic_freyCurve_iff_ne_zero h2 1 (-l)).mpr
    ⟨one_ne_zero, neg_ne_zero.mpr h0, by rwa [← sub_eq_add_neg, sub_ne_zero, Ne, eq_comm]⟩

/-- Over an algebraically closed field, every `j` is `legendreJ l` for some `l ≠ 0, 1` (in
characteristic `≠ 2`). -/
theorem exists_legendreJ_eq [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (j : K) :
    ∃ l : K, l ≠ 0 ∧ l ≠ 1 ∧ legendreJ l = j := by
  set P : K[X] := C (2 ^ 8 : K) * (X ^ 2 - X + 1) ^ 3 - C j * (X ^ 2 * (X - 1) ^ 2) with hP
  have hdeg : P.degree ≠ 0 := by
    have h6 : P.coeff 6 ≠ 0 := by
      have : P.coeff 6 = 2 ^ 8 := by
        simp only [hP, coeff_sub, coeff_C_mul]
        have e1 : ((X ^ 2 - X + 1 : K[X]) ^ 3).coeff 6 = 1 := by
          have : ((X ^ 2 - X + 1 : K[X]) ^ 3) = X ^ 6 - 3 * X ^ 5 + 6 * X ^ 4 - 7 * X ^ 3
              + 6 * X ^ 2 - 3 * X + 1 := by ring
          rw [this]; simp [coeff_X, coeff_one, coeff_X_pow]
        have e2 : (X ^ 2 * (X - 1) ^ 2 : K[X]).coeff 6 = 0 := by
          have : (X ^ 2 * (X - 1) ^ 2 : K[X]) = X ^ 4 - 2 * X ^ 3 + X ^ 2 := by ring
          rw [this]; simp [coeff_X_pow]
        rw [e1, e2]; simp
      rw [this]; exact pow_ne_zero _ h2
    intro h
    have := Polynomial.le_degree_of_ne_zero h6
    rw [h] at this
    exact absurd this (by decide)
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root P hdeg
  simp only [IsRoot, hP, eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one] at hl
  have h0 : l ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, zero_add,
      one_pow, mul_one, zero_sub, even_two, Even.neg_pow, mul_zero, sub_zero,
      pow_eq_zero_iff] at hl
    exact h2 (by simpa using hl)
  have h1 : l ≠ 1 := by
    rintro rfl
    simp only [one_pow, sub_self, zero_add, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, pow_eq_zero_iff] at hl
    exact h2 (by simpa using hl)
  refine ⟨l, h0, h1, ?_⟩
  have : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))
  unfold legendreJ
  rw [div_eq_iff this]
  linear_combination hl

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Over an algebraically closed field of characteristic `p ≠ 2`, for `l ≠ 0, 1`, `legendreJ l` is
supersingular if and only if `l` is a root of the Deuring polynomial `H_{(p-1)/2}`. -/
theorem legendreJ_mem_supersingularJ_iff [IsAlgClosed K] (hp : p ≠ 2) {l : K} (h0 : l ≠ 0)
    (h1 : l ≠ 1) :
    legendreJ l ∈ supersingularJ p K ↔
      ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).eval l = 0 := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hne : ((-4 : K)) ^ ((p - 1) / 2) ≠ 0 := by
    refine pow_ne_zero _ (neg_ne_zero.mpr ?_)
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have := isElliptic_legendre h2 h0 h1
  constructor
  · intro h
    have := h _ (legendre_j l)
    rw [WeierstrassCurve.hasseInvariant_legendre hodd] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  · intro h W _ hW
    have hH : (WeierstrassCurve.legendre l).hasseInvariant p = 0 := by
      rw [WeierstrassCurve.hasseInvariant_legendre hodd, h, mul_zero]
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
      (E := W) (E' := WeierstrassCurve.legendre l) (by rw [hW, legendre_j])
    have := WeierstrassCurve.hasseInvariant_variableChange (p := p) W C
    rw [hC, hH] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (Units.ne_zero _))

end Helpers

/-- Over an algebraically closed field of characteristic `p ≠ 2`, the supersingular `j`-invariants
are the images under `legendreJ` of the roots of the Deuring polynomial `H_{(p-1)/2}`. -/
theorem supersingularJ_eq_image_legendreJ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (K : Type*)
    [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] :
    supersingularJ p K =
      legendreJ ''
        ↑(((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).roots.toFinset) := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this)
  have hne : ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h
    have := deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h] at this; simp at this
  ext j
  simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot]
  constructor
  · intro hj
    obtain ⟨l, h0, h1, rfl⟩ := exists_legendreJ_eq h2 j
    exact ⟨l, (legendreJ_mem_supersingularJ_iff hp h0 h1).mp hj, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have h0 : l ≠ 0 := by
      rintro rfl
      rw [deuringPolynomial_map_eval_zero] at hl; exact one_ne_zero hl
    have h1 : l ≠ 1 := by
      rintro rfl
      have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
      obtain ⟨m, rfl⟩ := hodd
      have hm : (2 * m + 1 - 1) / 2 = m := by omega
      rw [hm] at hl
      exact deuringPolynomial_map_eval_one_ne_zero (K := K) m hl
    exact (legendreJ_mem_supersingularJ_iff hp h0 h1).mpr hl

/-- The Eichler–Deuring mass formula: over an algebraically closed field of characteristic `p ≥ 5`,
if `S` is the set of supersingular `j`-invariants, then
`∑_{j ∈ S} 1 / jAutIndex j = (p - 1) / 12`. -/
theorem sum_inv_jAutIndex_supersingularJ (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (K : Type*)
    [Field K] [IsAlgClosed K] [CharP K p] [DecidableEq K] (S : Finset K)
    (hS : ∀ j, j ∈ S ↔ j ∈ supersingularJ p K) :
    ∑ j ∈ S, ((jAutIndex j : ℚ))⁻¹ = ((p : ℚ) - 1) / 12 := by
  have hp2 : p ≠ 2 := by omega
  have hne0 : ∀ n : ℕ, 0 < n → n < p → (n : K) ≠ 0 := fun n hn hnp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    exact absurd (Nat.le_of_dvd hn h) (by omega)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast hne0 2 (by norm_num) (by omega)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hne0 3 (by norm_num) (by omega)
  have hne : ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h
    have := deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h] at this; simp at this
  set R := ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).roots.toFinset with hR
  have hmem : ∀ l,
      l ∈ R ↔ ((deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)).eval l = 0 := by
    intro l; simp [hR, mem_roots hne]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h0 : ∀ l ∈ R, l ≠ 0 := by
    rintro l hl rfl
    rw [hmem, deuringPolynomial_map_eval_zero] at hl; exact one_ne_zero hl
  have h1 : ∀ l ∈ R, l ≠ 1 := by
    rintro l hl rfl
    rw [hmem] at hl
    obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm] at hl
    exact deuringPolynomial_map_eval_one_ne_zero (K := K) m hl
  have hss : ∀ l ∈ R, legendreJ l ∈ supersingularJ p K := fun l hl =>
    (legendreJ_mem_supersingularJ_iff hp2 (h0 l hl) (h1 l hl)).mpr ((hmem l).mp hl)
  have hsub : ∀ l ∈ R, 1 - l ∈ R := by
    intro l hl
    have a0 : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm (h1 l hl))
    have a1 : 1 - l ≠ 1 := fun h => h0 l hl (by linear_combination -h)
    rw [hmem, ← legendreJ_mem_supersingularJ_iff hp2 a0 a1, legendreJ_one_sub]
    exact hss l hl
  have hinv : ∀ l ∈ R, l⁻¹ ∈ R := by
    intro l hl
    have a0 : l⁻¹ ≠ 0 := inv_ne_zero (h0 l hl)
    have a1 : l⁻¹ ≠ 1 := fun h => h1 l hl (inv_eq_one.mp h)
    rw [hmem, ← legendreJ_mem_supersingularJ_iff hp2 a0 a1, legendreJ_inv]
    exact hss l hl
  have hSR : S = R.image legendreJ := by
    ext j
    rw [hS, supersingularJ_eq_image_legendreJ p hp2 K]
    simp [hR]
  have hcard : R.card = (p - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm, hR, hm]
    exact card_deuringPolynomial_rootSet (K := K) m
  rw [hSR, sum_inv_jAutIndex_image_legendreJ h2 h3 R (fun h => h0 _ h rfl)
    (fun h => h1 _ h rfl) hsub hinv, hcard]
  obtain ⟨m, rfl⟩ := hodd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm]
  push_cast
  ring

end RamanujanPetersson
