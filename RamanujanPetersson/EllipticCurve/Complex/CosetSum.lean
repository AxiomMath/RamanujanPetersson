module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# `℘` of a superlattice as a sum over cosets

Let `Λ ⊆ Λ'` be the lattices of period pairs `L` and `L'`, and let `S ⊆ Λ'` be a finite set of
representatives of `Λ' / Λ`. For `z ∉ Λ'`, `℘_{Λ'}(z) = ∑_{s ∈ S} (℘_Λ(z + s) - ℘_Λ(s))` and
`℘'_{Λ'}(z) = ∑_{s ∈ S} ℘'_Λ(z + s)`.

## Main definitions

* `PeriodPair.repsEquiv`: the bijection `S × Λ ≃ Λ'`, `(s, l) ↦ s + l`.

## Main results

* `PeriodPair.weierstrassP_eq_sum_of_le`: `℘_{Λ'}(z) = ∑_{s ∈ S} (℘_Λ(z + s) - ℘_Λ(s))`.
* `PeriodPair.derivWeierstrassP_eq_sum_of_le`: `℘'_{Λ'}(z) = ∑_{s ∈ S} ℘'_Λ(z + s)`.
* `PeriodPair.exists_finset_reps_of_le`: a finite set of representatives of `Λ' / Λ` exists.
-/

@[expose] public noncomputable section

open scoped PeriodPair

namespace PeriodPair

variable {L L' : PeriodPair}

/-- Given a finite set `S ⊆ Λ'` containing exactly one representative of each coset of `Λ` in `Λ'`,
the bijection `S × Λ ≃ Λ'`, `(s, l) ↦ s + l`. -/
def repsEquiv (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice) :
    S × L.lattice ≃ L'.lattice :=
  Equiv.ofBijective (fun p => ⟨p.1.1 + p.2.1, add_mem (hS _ p.1.2) (hle p.2.2)⟩) (by
    constructor
    · rintro ⟨⟨s, hs⟩, l, hl⟩ ⟨⟨s', hs'⟩, l', hl'⟩ h
      simp only [Subtype.mk.injEq] at h
      have h1 := (hrep (s + l) (add_mem (hS _ hs) (hle hl))).unique
        ⟨hs, by simpa using hl⟩ ⟨hs', by rw [h]; simpa using hl'⟩
      subst h1
      have : l = l' := by simpa using h
      subst this
      rfl
    · rintro ⟨w, hw⟩
      obtain ⟨s, ⟨hs, hws⟩, -⟩ := hrep w hw
      exact ⟨⟨⟨s, hs⟩, ⟨w - s, hws⟩⟩, by simp⟩)

/-- Let `S ⊆ Λ'` be a finite set of representatives of `Λ' / Λ`. If `w ↦ f w` sums to `a` over `Λ'`
and, for each `s ∈ S`, `l ↦ f (s + l)` sums to `g s` over `Λ`, then `a = ∑_{s ∈ S} g s`. -/
lemma eq_sum_of_hasSum_reps (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {f : ℂ → ℂ} {a : ℂ} {g : ℂ → ℂ} (hf : HasSum (fun w : L'.lattice => f w) a)
    (hg : ∀ s ∈ S, HasSum (fun l : L.lattice => f (s + l)) (g s)) :
    a = ∑ s ∈ S, g s := by
  have h1 := ((repsEquiv hle S hS hrep).hasSum_iff.mpr hf)
  have h2 := h1.prod_fiberwise (g := fun s : S => g s) (fun s => hg s.1 s.2)
  rw [← Finset.sum_coe_sort]
  exact (hasSum_fintype _).unique h2 |>.symm

/-- For lattices `Λ ⊆ Λ'`, a finite set `S ⊆ Λ'` of representatives of `Λ' / Λ` and `z ∉ Λ'`,
`℘_{Λ'}(z) = ∑_{s ∈ S} (℘_Λ(z + s) - ℘_Λ(s))`. -/
theorem weierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (_hz : z ∉ L'.lattice) :
    ℘[L'] z = ∑ s ∈ S, (℘[L] (z + s) - ℘[L] s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => 1 / (z + w) ^ 2 - 1 / w ^ 2) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_weierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP (z + s))
    have h2 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP s)
    convert h1.sub h2 using 1
    all_goals first | rfl | skip
    funext l
    simp only [Function.comp_def, Equiv.neg_apply, NegMemClass.coe_neg, sub_neg_eq_add]
    rw [sub_sub_sub_cancel_right]
    congr 2
    ring

/-- For lattices `Λ ⊆ Λ'`, a finite set `S ⊆ Λ'` of representatives of `Λ' / Λ` and `z ∉ Λ'`,
`℘'_{Λ'}(z) = ∑_{s ∈ S} ℘'_Λ(z + s)`. -/
theorem derivWeierstrassP_eq_sum_of_le (hle : L.lattice ≤ L'.lattice) (S : Finset ℂ)
    (hS : ∀ s ∈ S, s ∈ L'.lattice) (hrep : ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice)
    {z : ℂ} (_hz : z ∉ L'.lattice) :
    ℘'[L'] z = ∑ s ∈ S, ℘'[L] (z + s) := by
  refine eq_sum_of_hasSum_reps hle S hS hrep (f := fun w => -2 / (z + w) ^ 3) ?_ ?_
  · have := (Equiv.neg L'.lattice).hasSum_iff.mpr (L'.hasSum_derivWeierstrassP z)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  · intro s _
    have h1 := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_derivWeierstrassP (z + s))
    simpa [Function.comp_def, sub_eq_add_neg, add_assoc] using h1

/-- If `Λ ⊆ Λ'`, some finite set `S ⊆ Λ'` contains exactly one representative of each coset of `Λ`
in `Λ'`. -/
theorem exists_finset_reps_of_le (hle : L.lattice ≤ L'.lattice) :
    ∃ S : Finset ℂ, (∀ s ∈ S, s ∈ L'.lattice) ∧
      ∀ w ∈ L'.lattice, ∃! s, s ∈ S ∧ w - s ∈ L.lattice := by
  classical
  set b := L.latticeBasis.ofZLatticeBasis ℝ L.lattice with hb
  have hspan : Submodule.span ℤ (Set.range b) = L.lattice := L.latticeBasis.ofZLatticeBasis_span ℝ
  have hdisc : IsDiscrete (L'.lattice : Set ℂ) := by
    exact isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology L'.lattice)
  have hfin : (ZSpan.fundamentalDomain b ∩ (L'.lattice : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed hdisc (ZSpan.fundamentalDomain_isBounded b)
      L'.isClosed_lattice
  refine ⟨hfin.toFinset, fun s hs => (Set.Finite.mem_toFinset hfin).mp hs |>.2, fun w hw => ?_⟩
  have hfl : ∀ x : ℂ, (ZSpan.floor b x : ℂ) ∈ L.lattice := fun x => by
    rw [← hspan]; exact (ZSpan.floor b x).2
  refine ⟨ZSpan.fract b w, ⟨?_, ?_⟩, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨ZSpan.fract_mem_fundamentalDomain b w, by
      rw [ZSpan.fract_apply]; exact sub_mem hw (hle (hfl w))⟩
  · rw [ZSpan.fract_apply, sub_sub_cancel]; exact hfl w
  · rintro s ⟨hs, hws⟩
    rw [Set.Finite.mem_toFinset] at hs
    have hs' := (ZSpan.fract_eq_self.mpr hs.1).symm
    have : ZSpan.fract b s = ZSpan.fract b w := by
      rw [ZSpan.fract_eq_fract, hspan]
      have : -s + w = w - s := by ring
      rw [this]; exact hws
    exact hs'.trans this

end PeriodPair
