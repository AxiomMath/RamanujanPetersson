module

public import RamanujanPetersson.Modular.Deuring.Lower.SS3Exist
public import RamanujanPetersson.Modular.Deuring.Lower.SSj
public import RamanujanPetersson.EllipticCurve.Supersingular.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

/-!
# Supersingular `j`-invariants lie in `𝔽_{p²}`

Let `K` be an algebraically closed field of characteristic `p ≥ 5`. Every supersingular
`j`-invariant `j ∈ supersingularJ p K` is algebraic over `ZMod p` and satisfies `j ^ (p ^ 2) = j`,
so it lies in the image of every finite field of order `pⁿ`, `n` even, that embeds in `K`.

## Main results

* `SS3.ssJ_isAlgebraic`: a supersingular `j` is algebraic over `ZMod p` (`p ≠ 2`).
* `SS3.ssJ_pow`: `j ^ (p ^ 2) = j` for a supersingular `j`.
* `SS3.ssJ_mem_range`: `j ∈ Set.range (algebraMap F K)` when `#F = pⁿ` with `n` even.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Polynomial

/-- For a prime `p ≠ 2` and an algebraically closed field `K` of characteristic `p`, every
`j ∈ supersingularJ p K` is algebraic over `ZMod p`. -/
theorem ssJ_isAlgebraic (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : IsAlgebraic (ZMod p) j := by
  classical
  rw [RamanujanPetersson.supersingularJ_eq_image_legendreJ p hp2 K] at hj
  obtain ⟨l, hl, rfl⟩ := hj
  have hl' : l ∈ (((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map
      (Int.castRingHom K)).roots.toFinset) := hl
  rw [Multiset.mem_toFinset] at hl'
  have hne :
      ((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom K)) ≠ 0 := by
    intro h0
    have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := K) ((p - 1) / 2)
    rw [h0] at this; simp at this
  have hroot := (Polynomial.mem_roots hne).1 hl'
  have hal : IsAlgebraic (ZMod p) l := by
    refine ⟨(RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom (ZMod p)),
      ?_, ?_⟩
    · intro h0
      have := RamanujanPetersson.deuringPolynomial_map_eval_zero (K := ZMod p) ((p - 1) / 2)
      rw [h0] at this; simp at this
    · have e : (Int.castRingHom K) = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) :=
        RingHom.ext_int _ _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, ← e]
      exact (Polynomial.IsRoot.def.1 hroot)
  unfold RamanujanPetersson.legendreJ
  let A := algebraicClosure (ZMod p) K
  have hlA : l ∈ A := (mem_algebraicClosure_iff).2 hal
  have : (2 : K) ^ 8 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) ∈ A := by
    refine div_mem (mul_mem (pow_mem (by
      have : (2 : K) = ((2 : ℕ) : K) := by norm_cast
      rw [this]; exact natCast_mem A 2) 8) (pow_mem (add_mem (sub_mem (pow_mem hlA 2) hlA)
        (one_mem A)) 3)) (mul_mem (pow_mem hlA 2) (pow_mem (sub_mem hlA (one_mem A)) 2))
  exact (mem_algebraicClosure_iff).1 this

/-- For a prime `p ≥ 5` and an algebraically closed field `K` of characteristic `p`, every
`j ∈ supersingularJ p K` satisfies `j ^ (p ^ 2) = j`. -/
theorem ssJ_pow (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (K : Type*) [Field K]
    [IsAlgClosed K] [CharP K p] [Algebra (ZMod p) K] (j : K)
    (hj : j ∈ RamanujanPetersson.supersingularJ p K) : j ^ (p ^ 2) = j := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hal := ssJ_isAlgebraic p hp2 K j hj
  let L := IntermediateField.adjoin (ZMod p) ({j} : Set K)
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional hal.isIntegral
  have : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card L p
  have hm1 : 1 ≤ (m : ℕ) := m.pos
  have h2 : (2 : L) ≠ 0 := by
    intro h0
    have h20 : ((2 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff L p 2).1 h20))
  have h3 : (3 : L) ≠ 0 := by
    intro h0
    have h30 : ((3 : ℕ) : L) = 0 := by exact_mod_cast h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1
      ((CharP.cast_eq_zero_iff L p 3).1 h30))
  let jL : L := ⟨j, IntermediateField.mem_adjoin_simple_self (ZMod p) j⟩
  obtain ⟨⟨a, b⟩, hab, hj0⟩ := exists_model_of_j h2 h3 jL
  simp only at hab hj0
  have hjK : jShort (algebraMap L K a) (algebraMap L K b) = j := by
    rw [← jShort_map, hj0]; rfl
  have hdvd := dvd_trace_of_jShort_mem p m hm hm1 hp2 a b hab K (hjK ▸ hj)
  have hell : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hab
  have : ExpChar L p := ExpChar.prime hp.out
  have hss : (shortW a b).IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have := ss_j_pow p hp.out (shortW a b) hss
  rw [shortW_j, hj0] at this
  have := congrArg (algebraMap L K) this
  simpa using this

/-- Let `F` be a finite field of order `pⁿ` (`p ≥ 5` prime, `n` even) and `K` an algebraically
closed field of characteristic `p` with an `F`-algebra structure. Every `j ∈ supersingularJ p K`
lies in `Set.range (algebraMap F K)`. -/
theorem ssJ_mem_range {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hcard : Fintype.card F = p ^ n)
    (hn : Even n) (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] [CharP K p]
    [Algebra (ZMod p) K] (j : K) (hj : j ∈ RamanujanPetersson.supersingularJ p K) :
    j ∈ Set.range (algebraMap F K) := by
  classical
  have h := ssJ_pow p hp5 K j hj
  obtain ⟨k, hk⟩ := hn
  have key : ∀ i : ℕ, j ^ (p ^ 2) ^ i = j := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, h]
  apply mem_range_algebraMap_of_pow_card
  rw [hcard, hk, ← two_mul, pow_mul]
  exact key k

end RamanujanPetersson.SS3
