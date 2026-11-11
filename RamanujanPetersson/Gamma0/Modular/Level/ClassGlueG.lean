module

public import RamanujanPetersson.Modular.ES.ClassGlue

/-!
# Class sums weighted by a class function

Let `S` be a finite set of integer matrices of determinant `n`, and let `c : Mat2 → ℂ` satisfy
property (C) on `S`: for every `M₀` of determinant `n`, the sum of `c M` over the `M ∈ S` that are
`±SL₂(ℤ)`-conjugate to `M₀` (`PMConj M₀ M`) is the Popa–Zagier weight `pzWeight M₀`. For a function
`g` constant on `PMConj`-classes, the sum of `c M * g M` over the `M ∈ S` in a union of classes of
determinant `n` is the sum of `pzWeight r * g r` over representatives `r` of its classes of nonzero
weight.

## Main results

* `sum_zero_classes_g`: the sum of `c M * g M` over the `M ∈ S` in a union of classes of weight `0`
  vanishes.
* `glue_sum_g`: `∑ M ∈ S with T M, c M * g M = ∑ r ∈ R, pzWeight r * g r` for a union of classes
  `T` and a set `R` of pairwise non-conjugate elements of `T` meeting every class of nonzero weight
  in `T`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

open Classical in
/-- Let `S` consist of matrices of determinant `n`, let
`∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀` for every `M₀` of determinant `n`, and let `g` be
constant on `PMConj`-classes. If `P` is a union of `PMConj`-classes on which `pzWeight` vanishes,
then `∑ M ∈ S with P M, c M * g M = 0` (stated for every `k` with `#(S.filter P) = k`). -/
lemma sum_zero_classes_g (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ)
    (hS : ∀ M ∈ S, M.det = n) (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ)) :
    ∀ (k : ℕ) (P : Mat2 → Prop), (∀ M N, P M → PMConj M N → P N) →
      (∀ M, P M → pzWeight M = 0) → (S.filter P).card = k →
        ∑ M ∈ S with P M, c M * g M = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hP hw hk
    by_cases he : (S.filter P) = ∅
    · rw [he]; simp
    obtain ⟨M₀, hM₀⟩ := Finset.nonempty_iff_ne_empty.2 he
    rw [Finset.mem_filter] at hM₀
    have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter P) (fun M => PMConj M₀ M)
      (fun M => c M * g M)
    have h1 : (S.filter P).filter (fun M => PMConj M₀ M) = S.filter (fun M => PMConj M₀ M) := by
      ext M
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hP M₀ M hM₀.2 h.2⟩, h.2⟩⟩
    have h2 : ∑ M ∈ S.filter (fun M => PMConj M₀ M), c M * g M = 0 := by
      rw [Finset.sum_congr rfl (g := fun M => c M * g M₀) (fun M hM => by
        rw [hg M₀ M (Finset.mem_filter.1 hM).2]), ← Finset.sum_mul, hC M₀ (hS M₀ hM₀.1),
        hw M₀ hM₀.2]
      simp
    rw [h1, h2, zero_add] at hsplit
    rw [← hsplit, Finset.filter_filter]
    convert ih _ ?_ (fun M => P M ∧ ¬ PMConj M₀ M) ?_ ?_ rfl
    · rw [← hk]
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro x; simp only [Finset.mem_filter]; tauto
      · intro hsub
        have := hsub (show M₀ ∈ S.filter P from Finset.mem_filter.2 hM₀)
        simp only [Finset.mem_filter] at this
        exact this.2.2 (PMConj.refl M₀)
    · intro M N ⟨hPM, hM⟩ hMN
      exact ⟨hP M N hPM hMN, fun h => hM (h.trans hMN.symm)⟩
    · intro M hM; exact hw M hM.1

open Classical in
/-- Let `S` consist of matrices of determinant `n`, let
`∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀` for every `M₀` of determinant `n`, and let `g` be
constant on `PMConj`-classes. If `T` is a union of `PMConj`-classes of determinant `n` and `R` is a
set of pairwise non-conjugate elements of `T` meeting every class in `T` of nonzero weight, then
`∑ M ∈ S with T M, c M * g M = ∑ r ∈ R, pzWeight r * g r`. -/
theorem glue_sum_g (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ) (hS : ∀ M ∈ S, M.det = n)
    (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (T : Mat2 → Prop) (hT : ∀ M, T M → M.det = n) (hTc : ∀ M N, T M → PMConj M N → T N)
    (R : Finset Mat2) (hR : ∀ r ∈ R, T r)
    (ha : ∀ M, T M → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (hb : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with T M, c M * g M = ∑ r ∈ R, (pzWeight r : ℂ) * g r := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.filter T) (fun M => ∃ r ∈ R, PMConj r M)
    (fun M => c M * g M)
  rw [← hsplit]
  have hB : ∑ M ∈ (S.filter T).filter (fun M => ¬ ∃ r ∈ R, PMConj r M), c M * g M = 0 := by
    rw [Finset.filter_filter]
    convert sum_zero_classes_g n S c g hS hg hC _ (fun M => T M ∧ ¬ ∃ r ∈ R, PMConj r M) ?_ ?_ rfl
    · rintro M N ⟨hTM, hM⟩ hMN
      exact ⟨hTc M N hTM hMN, fun ⟨r, hr, hrN⟩ => hM ⟨r, hr, hrN.trans hMN.symm⟩⟩
    · rintro M ⟨hTM, hM⟩
      by_contra h
      exact hM (ha M hTM h)
  rw [hB, add_zero]
  have hA : (S.filter T).filter (fun M => ∃ r ∈ R, PMConj r M) =
      R.biUnion (fun r => S.filter (fun M => PMConj r M)) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hS', _⟩, r, hr, h⟩; exact ⟨r, hr, hS', h⟩
    · rintro ⟨r, hr, hS', h⟩; exact ⟨⟨hS', hTc r M (hR r hr) h⟩, r, hr, h⟩
  rw [hA, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_congr rfl (g := fun M => c M * g r) (fun M hM => by
      rw [hg r M (Finset.mem_filter.1 hM).2]), ← Finset.sum_mul, hC r (hT r (hR r hr))]
  · intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro M _ h1 h2
    exact hne (hb r hr r' hr' (h1.trans h2.symm))

end RamanujanPeterssonGeneral
