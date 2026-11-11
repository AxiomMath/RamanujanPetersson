module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.PFComp
public import RamanujanPetersson.Modular.Deuring.Hurwitz.RedForms

/-!
# Class groups: counting reduced primitive forms

For an imaginary quadratic order `O = ℤ[ω]` (`ω² = sω - m`), sending a reduced primitive form
`[a, b, c]` with `4ac - b² = 4m - s²` to the class of its ideal is a bijection onto `ClassGroup O`,
so the class number of `O` is the number of these forms.

## Main definitions

* `QOrd.redPrim`: the reduced primitive forms `[a, b, c]` with `4ac - b² = 4m - s²`.
* `QOrd.redPhi`: the class in `ClassGroup O` of a reduced primitive form.

## Main results

* `reduced_unique`: two `SL₂(ℤ)`-equivalent reduced forms are equal.
* `QOrd.card_classGroup_eq_redPrim`: `#ClassGroup O = #redPrim`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- A reduced form in the `SL₂(ℤ)`-orbit of a reduced form is equal to it: if `R` and `R' = R ∘ γ`
are reduced, `γ ∈ SL₂(ℤ)`, then `R' = R`. -/
theorem reduced_unique {R R' : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2)
    (hR' : IsReducedForm R'.1 R'.2.1 R'.2.2) (γ : Gam) (h : R' = R.comp (γ : M2)) : R' = R := by
  have hne : redW (R.comp (γ : M2)) ≠ 0 := by
    rw [← h]
    simp only [redW, hR', ite_true]
    unfold hurwitzWeight
    split_ifs <;> norm_num
  have hmem := ent_mem_of_redW hR hne
  have := (stabSet_spec hmem).2
  rw [h, coe_eq_tmat]
  exact this

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] (Q : QOrd O)

/-- The reduced primitive forms `[a, b, c]` of the discriminant of `O`: `4ac - b² = 4m - s²`. -/
noncomputable def redPrim : Finset QForm :=
  (redForms_hz (4 * Q.m - Q.s ^ 2)).filter (fun x => Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1)

variable {Q}

omit [IsDomain O] in
/-- `[a, b, c] ∈ redPrim` iff `[a, b, c]` is reduced and `Q.IsPF a b c`. -/
theorem mem_redPrim {x : QForm} :
    x ∈ Q.redPrim ↔ IsReducedForm x.1 x.2.1 x.2.2 ∧ Q.IsPF x.1 x.2.1 x.2.2 := by
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  unfold redPrim
  rw [Finset.mem_filter, mem_redForms_hz hΔ]
  constructor
  · rintro ⟨⟨hr, hd⟩, hp⟩
    exact ⟨hr, hr.1, hd, hp⟩
  · rintro ⟨hr, hpf⟩
    exact ⟨⟨hr, hpf.disc⟩, hpf.prim⟩

/-- The coefficients of `[a, b, c] ∘ g`: `a g₀₀² + b g₀₀ g₁₀ + c g₁₀²`,
`2a g₀₀ g₀₁ + b (g₀₀ g₁₁ + g₀₁ g₁₀) + 2c g₁₀ g₁₁` and `a g₀₁² + b g₀₁ g₁₁ + c g₁₁²`. -/
theorem comp_eq (a b c : ℤ) (g : M2) :
    QForm.comp (a, b, c) g =
      (a * g 0 0 ^ 2 + b * g 0 0 * g 1 0 + c * g 1 0 ^ 2,
        2 * a * g 0 0 * g 0 1 + b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * c * g 1 0 * g 1 1,
        a * g 0 1 ^ 2 + b * g 0 1 * g 1 1 + c * g 1 1 ^ 2) := rfl

/-- `g₀₀ g₁₁ - g₀₁ g₁₀ = 1` for `g ∈ SL₂(ℤ)`. -/
theorem det_gam (g : Gam) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rw [Matrix.det_fin_two] at this
  exact this

/-- The class in `ClassGroup O` of a reduced primitive form (`Q.Phi`). -/
noncomputable def redPhi (x : Q.redPrim) : ClassGroup O := Q.Phi (mem_redPrim.1 x.2).2

/-- Distinct reduced primitive forms have distinct classes in `ClassGroup O`. -/
theorem redPhi_injective : Function.Injective (redPhi (Q := Q)) := by
  rintro ⟨⟨a, b, c⟩, hx⟩ ⟨⟨a2, b2, c2⟩, hy⟩ heq
  have hx' := mem_redPrim.1 hx
  have hy' := mem_redPrim.1 hy
  obtain ⟨p, q, r, w, hdet, ha, hb, hc⟩ := eq_comp hx'.2 hy'.2 heq
  let γ : Gam := ⟨!![p, q; r, w], by simp [Matrix.det_fin_two, hdet]⟩
  have hcomp : ((a2, b2, c2) : QForm) = QForm.comp (a, b, c) (γ : M2) := by
    rw [comp_eq]
    simp only [Prod.mk.injEq]
    simp only at ha hb hc
    exact ⟨ha, hb, hc⟩
  have := reduced_unique hx'.1 hy'.1 γ hcomp
  exact Subtype.ext this.symm

/-- Every class of `ClassGroup O` is the class of a reduced primitive form. -/
theorem redPhi_surjective : Function.Surjective (redPhi (Q := Q)) := by
  intro c
  obtain ⟨a, b, c', hpf, hc⟩ := exists_form_cls (Q := Q) c
  have hΔ : 0 < 4 * a * c' - b ^ 2 := by have := hpf.disc; have := Q.neg; omega
  obtain ⟨γ, hγ⟩ := exists_reduced_hz a.toNat (a, b, c') (Int.toNat_of_nonneg hpf.pos.le).symm
    hpf.pos hΔ
  have hdet := det_gam γ
  have hpf' := IsPF.of_comp hpf hdet
  rw [comp_eq] at hγ
  have hmem : ((a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c' * γ 1 0 ^ 2,
        2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) + 2 * c' * γ 1 0 * γ 1 1,
        a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c' * γ 1 1 ^ 2) : QForm) ∈ Q.redPrim := by
    rw [mem_redPrim]
    exact ⟨hγ, hpf'⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [← hc]
  unfold redPhi
  exact cls_comp hpf (mem_redPrim.1 hmem).2 hdet rfl rfl

/-- The class number of `O` is the number of reduced primitive forms `[a, b, c]` with
`4ac - b² = 4m - s²`. -/
theorem card_classGroup_eq_redPrim : Nat.card (ClassGroup O) = Q.redPrim.card := by
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨redPhi_injective (Q := Q), redPhi_surjective⟩)]
  simp

end QOrd

end RamanujanPetersson
