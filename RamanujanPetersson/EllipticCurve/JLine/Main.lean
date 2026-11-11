module

public import RamanujanPetersson.EllipticCurve.JLine.Short
public import RamanujanPetersson.EllipticCurve.JLine.Fibre

/-!
# The fibre of the `j`-invariant, in characteristic `≠ 2, 3`

Let `F` be a finite field of characteristic `≠ 2, 3` with `q` elements, `j ≠ 0, 1728` and
`W₀ = ofJ j`. The elliptic Weierstrass curves `W` with `jOf W = j` are the curves with
`(c₄, c₆) = (ν² c₄(W₀), ν³ c₆(W₀))` for some `ν ≠ 0`; for each `ν` there are `q³` of them, and
their trace of Frobenius is `χ(ν) a_{W₀}`, where `χ` is the quadratic character of `F`. Hence the
sum of `g (traceFrob W)` over these curves is `(q - 1) q³ g (traceFrob W₀)` for every even `g`.

## Main results

* `c_ne_zero`: a curve with `j ≠ 0, 1728` has `c₄ ≠ 0` and `c₆ ≠ 0`.
* `ellSum_j_eq_aux`: the sum of `g (traceFrob W)` over the elliptic curves with `jOf W = j` is
  `(q - 1) q³ g (traceFrob (ofJ j))`.
-/

@[expose] public section

namespace RamanujanPetersson

open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- In characteristic `≠ 2, 3`, a Weierstrass curve `W` with `Δ ≠ 0` and `jOf W = j ≠ 0, 1728` has
`c₄ ≠ 0` and `c₆ ≠ 0`. -/
lemma c_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j : F) (hj0 : j ≠ 0) (hj1728 : j ≠ 1728)
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hj : jOf W = j) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  have h1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have rel := W.c_relation
  constructor
  · intro h
    apply hj0
    rw [← hj, jOf, h]; simp
  · intro h
    apply hj1728
    rw [← hj, jOf, div_eq_iff hΔ]
    rw [h] at rel
    linear_combination (-1 : F) * rel

/-- In characteristic `≠ 2, 3`, for `j ≠ 0, 1728` and `g` even, the sum of `g (traceFrob W)` over
the elliptic `W` with `jOf W = j` is `(q-1)q³ · g (traceFrob (ofJ j))`, where `q = #F`. -/
theorem ellSum_j_eq_aux (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (j : F) (hj0 : j ≠ 0)
    (hj1728 : j ≠ 1728) (g : ℤ → ℤ) (hg : ∀ a, g (-a) = g a) :
    ellSum F (fun W => if jOf W = j then g (traceFrob W) else 0) =
      (variableChangeCard (Fintype.card F) : ℤ) * g (traceFrob (WeierstrassCurve.ofJ j)) := by
  have h1728 : (1728 : F) ≠ 0 := by
    have : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  set W0 := WeierstrassCurve.ofJ j with hW0
  have hΔ0 : W0.Δ ≠ 0 := by
    have : W0.IsElliptic := by rw [hW0]; infer_instance
    exact W0.isUnit_Δ.ne_zero
  have hj0' : jOf W0 = j := by
    rw [hW0, WeierstrassCurve.ofJ_ne_0_ne_1728 j hj0 hj1728, jOf,
      WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    have : j - 1728 ≠ 0 := sub_ne_zero.mpr hj1728
    field_simp
  obtain ⟨hc40, hc60⟩ := c_ne_zero h2 h3 j hj0 hj1728 W0 hΔ0 hj0'
  set c40 := W0.c₄
  set c60 := W0.c₆
  have rel0 := W0.c_relation
  let f : (Fin 5 → F) → F := fun a =>
    ((weierstrassOfCoeffs a).c₆ * c40) / ((weierstrassOfCoeffs a).c₄ * c60)
  have hA : ∀ a : Fin 5 → F, (weierstrassOfCoeffs a).Δ ≠ 0 → jOf (weierstrassOfCoeffs a) = j →
      f a ≠ 0 ∧ (weierstrassOfCoeffs a).c₄ = f a ^ 2 * c40 ∧
        (weierstrassOfCoeffs a).c₆ = f a ^ 3 * c60 := by
    intro a hΔ hj
    obtain ⟨hc4, hc6⟩ := c_ne_zero h2 h3 j hj0 hj1728 _ hΔ hj
    have rel := (weierstrassOfCoeffs a).c_relation
    set c4 := (weierstrassOfCoeffs a).c₄
    set c6 := (weierstrassOfCoeffs a).c₆
    set Δ := (weierstrassOfCoeffs a).Δ
    have e1 : c4 ^ 3 = j * Δ := by
      have := hj; rw [jOf, div_eq_iff hΔ] at this; linear_combination this
    have e0 : c40 ^ 3 = j * W0.Δ := by
      have := hj0'; rw [jOf, div_eq_iff hΔ0] at this; linear_combination this
    have E : c4 ^ 3 * c60 ^ 2 = c40 ^ 3 * c6 ^ 2 := by
      have a1 : c6 ^ 2 = c4 ^ 3 - 1728 * Δ := by linear_combination rel
      have a2 : c60 ^ 2 = c40 ^ 3 - 1728 * W0.Δ := by linear_combination rel0
      rw [a1, a2, e1, e0]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [f]; exact div_ne_zero (mul_ne_zero hc6 hc40) (mul_ne_zero hc4 hc60)
    · change c4 = ((c6 * c40) / (c4 * c60)) ^ 2 * c40
      field_simp; linear_combination E
    · change c6 = ((c6 * c40) / (c4 * c60)) ^ 3 * c60
      field_simp; linear_combination E
  have hB : ∀ ν : F, ν ≠ 0 → ∀ a : Fin 5 → F, (weierstrassOfCoeffs a).c₄ = ν ^ 2 * c40 →
      (weierstrassOfCoeffs a).c₆ = ν ^ 3 * c60 →
      (weierstrassOfCoeffs a).Δ ≠ 0 ∧ jOf (weierstrassOfCoeffs a) = j ∧ f a = ν ∧
        traceFrob (weierstrassOfCoeffs a) = quadraticChar F ν * traceFrob W0 := by
    intro ν hν a e4 e6
    have rel := (weierstrassOfCoeffs a).c_relation
    have hΔ : (weierstrassOfCoeffs a).Δ = ν ^ 6 * W0.Δ := by
      apply mul_left_cancel₀ h1728
      rw [rel, e4, e6]
      linear_combination (-(ν ^ 6)) * rel0
    have hΔne : (weierstrassOfCoeffs a).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (pow_ne_zero _ hν) hΔ0
    refine ⟨hΔne, ?_, ?_, ?_⟩
    · rw [jOf, hΔ, e4, ← hj0']
      unfold jOf
      field_simp
      rfl
    · simp only [f]; rw [e4, e6]; field_simp
    · rw [traceFrob_eq_shortTrace _ h2 h3 hΔne, e4, e6,
        traceFrob_eq_shortTrace W0 h2 h3 hΔ0,
        show -(ν ^ 2 * c40) / 48 = ν ^ 2 * (-c40 / 48) by ring,
        show -(ν ^ 3 * c60) / 864 = ν ^ 3 * (-c60 / 864) by ring,
        shortTrace_twist _ _ _ hν]
  have hsum : ∀ ν : F, ν ≠ 0 →
      ∑ a ∈ (Finset.univ.filter fun a : Fin 5 → F =>
          (weierstrassOfCoeffs a).Δ ≠ 0 ∧ jOf (weierstrassOfCoeffs a) = j) with f a = ν,
        g (traceFrob (weierstrassOfCoeffs a)) = (Fintype.card F ^ 3 : ℕ) • g (traceFrob W0) := by
    intro ν hν
    have hset : (Finset.univ.filter fun a : Fin 5 → F =>
          (weierstrassOfCoeffs a).Δ ≠ 0 ∧ jOf (weierstrassOfCoeffs a) = j).filter (fun a => f a = ν)
        = Finset.univ.filter fun a : Fin 5 → F =>
          (weierstrassOfCoeffs a).c₄ = ν ^ 2 * c40 ∧ (weierstrassOfCoeffs a).c₆ = ν ^ 3 * c60 := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hΔ, hj⟩, hf⟩
        obtain ⟨-, h4, h6⟩ := hA a hΔ hj
        rw [hf] at h4 h6
        exact ⟨h4, h6⟩
      · rintro ⟨h4, h6⟩
        obtain ⟨hΔ, hj, hf, -⟩ := hB ν hν a h4 h6
        exact ⟨⟨hΔ, hj⟩, hf⟩
    rw [hset, ← card_c₄_c₆_fibre h2 h3 (ν ^ 2 * c40) (ν ^ 3 * c60), ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨-, -, -, ht⟩ := hB ν hν a ha.1 ha.2
    rw [ht]
    rcases quadraticChar_dichotomy hν with h | h <;> rw [h]
    · simp
    · simp [hg]
  unfold ellSum
  have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin 5 → F => (weierstrassOfCoeffs a).Δ ≠ 0),
      (fun W => if jOf W = j then g (traceFrob W) else 0) (weierstrassOfCoeffs a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 5 → F =>
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ jOf (weierstrassOfCoeffs a) = j),
        g (traceFrob (weierstrassOfCoeffs a)) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.filter fun ν : F => ν ≠ 0)]
  · rw [Finset.sum_congr rfl fun ν hν => hsum ν (Finset.mem_filter.mp hν).2, Finset.sum_const,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      variableChangeCard]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hA a ha.1 ha.2).1

end RamanujanPetersson
