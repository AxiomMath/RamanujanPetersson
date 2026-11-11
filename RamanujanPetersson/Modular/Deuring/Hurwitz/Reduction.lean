module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.ReductionAux
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Reduction theory: the tiling lemma

`redW Q = hurwitzWeight Q` if `Q` is reduced, `0` otherwise. For a positive definite form `Q` the
set of `γ ∈ SL₂(ℤ)` with `Q ∘ γ` reduced is finite, and `∑_γ redW (Q ∘ γ) = 2`. (Every
`SL₂(ℤ)`-orbit of positive definite forms contains exactly one reduced form `R`; the `γ` with
`Q ∘ γ = R` form a coset of `Stab(R)`, which has order `2 / hurwitzWeight R`: `6` for `a = b = c`,
`4` for `b = 0, a = c`, else `2`.)

## Main definitions

* `redW`: `hurwitzWeight Q` if `Q` is reduced, `0` otherwise.
* `ent`: the entries of `g ∈ SL₂(ℤ)`.

## Main results

* `exists_reduced_hz`: every positive definite form is `SL₂(ℤ)`-equivalent to a reduced one.
* `tiling_reduced`: `∑_γ redW (R ∘ γ) = 2` for a reduced `R`.
* `tiling`: `∑_γ redW (Q ∘ γ) = 2` for a positive definite `Q`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- `hurwitzWeight` of a reduced form, `0` otherwise. -/
noncomputable def redW (Q : QForm) : ℚ :=
  if IsReducedForm Q.1 Q.2.1 Q.2.2 then hurwitzWeight Q.1 Q.2.1 Q.2.2 else 0

open Matrix

/-- The entries of `g ∈ SL₂(ℤ)`. -/
def ent (g : Gam) : ℤ × ℤ × ℤ × ℤ := (g 0 0, g 0 1, g 1 0, g 1 1)

/-- `ent` is injective. -/
theorem ent_inj : Function.Injective ent := by
  intro g h hgh
  simp only [ent, Prod.mk.injEq] at hgh
  obtain ⟨h1, h2, h3, h4⟩ := hgh
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- `g = tmat (ent g)`. -/
theorem coe_eq_tmat (g : Gam) : (g : M2) = tmat (ent g) := by
  simp only [tmat, ent]
  exact Matrix.eta_fin_two _

/-- If `R` is reduced and `redW (R ∘ g) ≠ 0`, then `ent g ∈ stabSet R`. -/
theorem ent_mem_of_redW {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) {g : Gam}
    (hg : redW (R.comp (g : M2)) ≠ 0) : ent g ∈ stabSet R.1 R.2.1 R.2.2 := by
  have hR' : IsReducedForm (R.comp g).1 (R.comp g).2.1 (R.comp g).2.2 := by
    by_contra h; exact hg (by simp [redW, h])
  have hdet : (g : M2).det = 1 := g.2
  obtain ⟨hp, hq, hr, hs⟩ := stab_bound hR g hdet hR'
  rw [abs_le] at hp hq hr hs
  rw [det_fin_two] at hdet
  exact stab_check R.1 R.2.1 R.2.2 _ _ _ _ hR hdet hp hq hr hs hR'

/-- If `R` is reduced and `ent g ∈ stabSet R`, then `redW (R ∘ g) = hurwitzWeight R`. -/
theorem redW_of_ent_mem {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) {g : Gam}
    (hg : ent g ∈ stabSet R.1 R.2.1 R.2.2) :
    redW (R.comp (g : M2)) = hurwitzWeight R.1 R.2.1 R.2.2 := by
  have := (stabSet_spec hg).2
  rw [coe_eq_tmat, this]
  simp [redW, hR]

/-- For a reduced `R`, `γ ↦ redW (R ∘ γ)` has finite support on `SL₂(ℤ)` and
`∑_γ redW (R ∘ γ) = 2`. -/
theorem tiling_reduced (R : QForm) (hR : IsReducedForm R.1 R.2.1 R.2.2) :
    (Function.support fun γ : Gam => redW (R.comp (γ : M2))).Finite ∧
      ∑ᶠ γ : Gam, redW (R.comp (γ : M2)) = 2 := by
  classical
  set F := (stabSet R.1 R.2.1 R.2.2).preimage ent ent_inj.injOn
  have hsupp : (Function.support fun γ : Gam => redW (R.comp (γ : M2))) ⊆ ↑F := by
    intro g hg
    simp only [F, Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe]
    exact ent_mem_of_redW hR hg
  refine ⟨F.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_congr rfl (fun g hg => redW_of_ent_mem hR (Finset.mem_preimage.1 hg))]
  rw [Finset.sum_const, Finset.card_preimage, nsmul_eq_mul]
  rw [Finset.filter_true_of_mem]
  · exact stabSet_card _ _ _
  · intro t ht
    exact ⟨⟨tmat t, by rw [det_fin_two]; exact (stabSet_spec ht).1⟩, rfl⟩

/-- `Tᵏ = [[1, k], [0, 1]]`. -/
def tGam (k : ℤ) : Gam := ⟨!![1, k; 0, 1], by simp [det_fin_two]⟩

/-- `S = [[0, -1], [1, 0]]`. -/
def sGam : Gam := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- `[a, b, c] ∘ Tᵏ = [a, b + 2ak, ak² + bk + c]`. -/
theorem comp_tGam (a b c k : ℤ) :
    QForm.comp (a, b, c) (tGam k : M2) = (a, b + 2 * a * k, a * k ^ 2 + b * k + c) := by
  simp only [tGam, QForm.comp, QForm.eval]
  simp
  ring

/-- `[a, b, c] ∘ S = [c, -b, a]`. -/
theorem comp_sGam (a b c : ℤ) : QForm.comp (a, b, c) (sGam : M2) = (c, -b, a) := by
  simp [sGam, QForm.comp, QForm.eval]

/-- `Q ∘ (g h) = (Q ∘ g) ∘ h` for `g, h ∈ SL₂(ℤ)`. -/
theorem comp_mul (Q : QForm) (g h : Gam) : Q.comp ((g * h : Gam) : M2) = (Q.comp g).comp h := by
  rw [Matrix.SpecialLinearGroup.coe_mul, QForm.comp_comp]

/-- Every positive definite form `Q` (first coefficient `n > 0`, `disc Q > 0`) has a reduced
`Q ∘ γ` for some `γ ∈ SL₂(ℤ)`. -/
theorem exists_reduced_hz : ∀ (n : ℕ) (Q : QForm), Q.1 = n → 0 < Q.1 → 0 < Q.disc →
    ∃ γ : Gam, IsReducedForm (Q.comp γ).1 (Q.comp γ).2.1 (Q.comp γ).2.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨a, b, c⟩ hn ha hD
  simp only at hn ha
  simp only [QForm.disc] at hD
  set k := (a - b) / (2 * a)
  have hk : (a - b) % (2 * a) + 2 * a * k = a - b := by
    have := Int.mul_ediv_add_emod (a - b) (2 * a); linarith
  have hm1 : 0 ≤ (a - b) % (2 * a) := Int.emod_nonneg _ (by omega)
  have hm2 : (a - b) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ (by omega)
  have hT := comp_tGam a b c k
  set b' := b + 2 * a * k with hb'
  set c' := a * k ^ 2 + b * k + c with hc'
  have hD' : 4 * a * c' - b' ^ 2 = 4 * a * c - b ^ 2 := by rw [hb', hc']; ring
  have hc0 : 0 < c' := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg b', mul_nonpos_of_nonneg_of_nonpos ha.le h]
  have hb1 : -a < b' := by omega
  have hb2 : b' ≤ a := by omega
  rcases lt_or_ge c' a with hca | hca
  · obtain ⟨γ, hγ⟩ := ih c'.toNat (by omega) (c', -b', a) (by simp; omega) hc0
      (by simp only [QForm.disc]; nlinarith)
    refine ⟨tGam k * sGam * γ, ?_⟩
    rw [comp_mul, comp_mul, hT, comp_sGam]
    exact hγ
  · by_cases hred : IsReducedForm a b' c'
    · exact ⟨tGam k, by rw [hT]; exact hred⟩
    · rw [isReducedForm_iff_hz] at hred
      have hb3 : b' < 0 ∧ a = c' := by
        by_contra h
        exact hred ⟨ha, by omega, hb2, hca, fun h' => by omega⟩
      refine ⟨tGam k * sGam, ?_⟩
      rw [comp_mul, hT, comp_sGam, isReducedForm_iff_hz]
      simp only
      refine ⟨hc0, by omega, by omega, by omega, fun _ => by omega⟩

/-- **Tiling lemma.** For a positive definite `Q`, `γ ↦ redW (Q ∘ γ)` has finite support on
`SL₂(ℤ)` and `∑_γ redW (Q ∘ γ) = 2`. -/
theorem tiling (Q : QForm) (ha : 0 < Q.1) (hD : 0 < Q.disc) :
    (Function.support fun γ : Gam => redW (Q.comp (γ : M2))).Finite ∧
      ∑ᶠ γ : Gam, redW (Q.comp (γ : M2)) = 2 := by
  obtain ⟨γ₀, hγ₀⟩ := exists_reduced_hz Q.1.toNat Q (by omega) ha hD
  obtain ⟨hfin, hsum⟩ := tiling_reduced _ hγ₀
  have key : ∀ δ : Gam, redW (Q.comp ((γ₀ * δ : Gam) : M2)) = redW ((Q.comp γ₀).comp δ) :=
    fun δ => by rw [comp_mul]
  refine ⟨?_, ?_⟩
  · refine (hfin.image (γ₀ * ·)).subset ?_
    intro γ hγ
    refine ⟨γ₀⁻¹ * γ, ?_, by simp⟩
    simp only [Function.mem_support] at hγ ⊢
    rwa [← key, mul_inv_cancel_left]
  · rw [← finsum_comp_equiv (Equiv.mulLeft γ₀)]
    simp only [Equiv.coe_mulLeft]
    simp only [key]
    exact hsum

end RamanujanPetersson
