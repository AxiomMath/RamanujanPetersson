module

public import RamanujanPetersson.Modular.Hecke.Tau

/-!
# `τ(n)` is real

`Δ(-z̄) = conj Δ(z)` from the product formula (`q(-z̄) = conj q(z)`), hence `∑ conj(τ(m)) q^m` also
converges to `Δ(z)` on `ℍ`, and `qExpansion_coeff_unique` gives `conj τ(m) = τ(m)`.

## Main definitions

* `negConj`: the point `-z̄` of `ℍ`.

## Main results

* `discriminant_negConj`: `Δ(-z̄) = conj Δ(z)`.
* `tau_im_eq_zero`: `τ(n)` is real.
-/

@[expose] public section

namespace RamanujanPetersson

open ModularForm UpperHalfPlane Complex

/-- `Im(-z̄) > 0` for `z ∈ ℍ`. -/
theorem neg_conj_im_pos (z : ℍ) : 0 < (-(starRingEnd ℂ) (z : ℂ)).im := by
  simpa using z.im_pos

/-- `-z̄` as a point of `ℍ`. -/
def negConj (z : ℍ) : ℍ := ⟨-(starRingEnd ℂ) (z : ℂ), neg_conj_im_pos z⟩

/-- The `q`-parameter of `-z̄` is the conjugate of that of `z`. -/
theorem qParam_negConj (z : ℍ) :
    Function.Periodic.qParam 1 ((negConj z : ℍ) : ℂ) =
      (starRingEnd ℂ) (Function.Periodic.qParam 1 (z : ℂ)) := by
  simp only [Function.Periodic.qParam, negConj, ← Complex.exp_conj, map_div₀, map_mul, 
    Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  congr 1
  push_cast
  ring

/-- `Δ(-z̄) = conj Δ(z)` for `z ∈ ℍ`. -/
theorem discriminant_negConj (z : ℍ) :
    discriminant (negConj z) = (starRingEnd ℂ) (discriminant z) := by
  rw [discriminant_eq_q_prod, discriminant_eq_q_prod, map_mul, qParam_negConj]
  congr 1
  have hemb : Topology.IsClosedEmbedding (⇑(starRingEnd ℂ)) :=
    Complex.conjCLE.toHomeomorph.isClosedEmbedding
  rw [Topology.IsClosedEmbedding.map_tprod (g := starRingEnd ℂ) _ hemb]
  refine tprod_congr fun n => ?_
  simp only [eta_q, map_pow, map_sub, map_one, qParam_negConj]

/-- `τ(n)` is real: its imaginary part is `0`. -/
theorem tau_im_eq_zero (n : ℕ) : (tau n).im = 0 := by
  have hf : ∀ z : ℍ, HasSum (fun m : ℕ => (fun m => (starRingEnd ℂ) (tau m)) m •
      Function.Periodic.qParam 1 (z : ℂ) ^ m) (CuspForm.discriminant z) := by
    intro z
    have h := ModularForm.hasSum_qExpansion (f := CuspForm.discriminant) one_pos
      one_mem_strictPeriods_SL (negConj z)
    have h2 := h.star
    rw [CuspForm.coe_discriminant] at h2 ⊢
    convert h2 using 1
    · funext m
      simp [tau, qParam_negConj]
    · rw [discriminant_negConj]; simp
  have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := CuspForm.discriminant) hf n
  have h3 : (starRingEnd ℂ) (tau n) = tau n := by
    simpa [tau, CuspForm.coe_discriminant] using this
  exact Complex.conj_eq_iff_im.mp h3

end RamanujanPetersson
