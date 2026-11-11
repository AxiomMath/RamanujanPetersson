module

public import Mathlib

/-!
# A valuation subring above `p` containing an algebraic integer

For a field `K` of characteristic `0`, an element `x ∈ K` integral over `ℤ`, and a prime `p`, there
is a valuation subring `B` of `K` with `x ∈ B` and residue field of characteristic `p`: a prime of
`ℤ[x]` over `(p)` (going up) is dominated by a valuation subring (Chevalley's extension theorem).

## Main results

* `CM.exists_valuationSubring_mem_charP`: such a valuation subring `B` exists.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- For a field `K` of characteristic `0`, `x ∈ K` integral over `ℤ`, and a prime `p`, some
valuation subring `B` of `K` contains `x` and has residue field of characteristic `p`. -/
theorem exists_valuationSubring_mem_charP (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (x : K) (hx : IsIntegral ℤ x) :
    ∃ B : ValuationSubring K, x ∈ B ∧ CharP (IsLocalRing.ResidueField B) p := by
  set S : Subalgebra ℤ K := Algebra.adjoin ℤ {x}
  have : Algebra.IsIntegral ℤ S := Algebra.IsIntegral.adjoin (by simpa using hx)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime hpp.ne_zero |>.2 hpp).isMaximal (by
      simpa using hpp.ne_zero)
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S)
    (Ideal.span {(p : ℤ)}) (by
      intro a ha
      have h : ((a : K)) = 0 := by simpa using ha
      have : a = 0 := by exact_mod_cast h
      simp [this])
  obtain ⟨B, hAB, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := S.toSubring) Q hQ.ne_top
  have hxS : x ∈ S := Algebra.subset_adjoin rfl
  refine ⟨B, hAB hxS, ?_⟩
  have hpQ : ((p : ℕ) : S) ∈ Q := by
    have : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ S) Q := by
      rw [← Ideal.under_def, hQp]; exact Ideal.mem_span_singleton_self _
    simpa using this
  have hpn : ((p : ℕ) : K) ∈ B.nonunits := hI ⟨_, hpQ, by simp⟩
  have h0 : (IsLocalRing.residue B) ((p : ℕ) : B) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    obtain ⟨ha, hm⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 hpn
    have : ((p : ℕ) : B) = ⟨((p : ℕ) : K), ha⟩ := Subtype.ext (by simp)
    rwa [this]
  exact (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using h0)

end RamanujanPetersson.CM
