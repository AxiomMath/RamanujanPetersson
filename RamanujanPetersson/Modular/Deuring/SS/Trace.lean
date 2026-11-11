module

public import RamanujanPetersson.Modular.Deuring.SS.Factor

/-!
# On a supersingular curve over `F_q`, `a_q² = d q` with `d ≤ 4`

From `π + π̂ = a_q` and `π̂ = ι π` with `deg ι = 1`: `a_q = (1 + ι) π`, so `a_q² = deg(1 + ι) q`,
and `deg(1 + ι) + deg(1 - ι) = 4` bounds `deg(1 + ι)`.

## Main results

* `frobeniusTrace_sq_eq_of_supersingular`: the trace of Frobenius `a_q` of a supersingular elliptic
  curve over `F_q` satisfies `a_q² = d q` for some natural number `d ≤ 4`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS

variable {F : Type*} [Field F] [Finite F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve F)
  [W.IsElliptic]

/-- The trace of Frobenius `a` of a supersingular elliptic curve `W` over a finite field `F`
satisfies `a² = #F · d` for some natural number `d ≤ 4`. -/
theorem frobeniusTrace_sq_eq_of_supersingular (hss : W.IsSupersingular p) :
    ∃ d : ℕ, d ≤ 4 ∧ W.frobeniusTrace ^ 2 = (Nat.card F : ℤ) * d := by
  obtain ⟨ι, hι, hcomp⟩ := exists_dualFrobenius_eq_comp p W hss
  set Q := Hom.degreeForm W.toAffine W.toAffine with hQ
  set e : Hom W.toAffine W.toAffine := Hom.ofIsogeny ι with he
  set π : Hom W.toAffine W.toAffine := Hom.ofIsogeny (frobeniusIsogeny W.toAffine) with hπ
  have he1 : e.degree = 1 := by rw [he, Hom.degree_ofIsogeny, hι]
  have hπq : π.degree = Nat.card F := by
    rw [hπ, Hom.degree_ofIsogeny, degree_frobeniusIsogeny]
  have hsum : π + e * π = W.frobeniusTrace • (1 : Hom W.toAffine W.toAffine) := by
    have h1 := ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny W.toAffine
    rw [← hcomp, ← Hom.ofIsogeny_comp_ofIsogeny] at h1
    rw [Hom.one_def]
    exact h1
  have hfac : (1 + e) * π = W.frobeniusTrace • (1 : Hom W.toAffine W.toAffine) := by
    rw [add_mul, one_mul]; exact hsum
  have hd0 : ∀ x : Hom W.toAffine W.toAffine, Q x = x.degree := fun x ↦ Hom.degreeForm_apply x
  have hQ1 : Q 1 = 1 := by rw [hd0, Hom.one_def, Hom.degree_id]; simp
  have hQe : Q e = 1 := by rw [hd0, he1]; simp
  refine ⟨(1 + e).degree, ?_, ?_⟩
  · have hneg := QuadraticMap.polar_neg_right Q 1 e
    have h2 : Q (1 - e) = Q 1 + Q e - (Q (1 + e) - Q 1 - Q e) := by
      have := hneg
      rw [QuadraticMap.polar, QuadraticMap.polar, Q.map_neg, ← sub_eq_add_neg] at this
      linarith
    have hnn : 0 ≤ Q (1 - e) := by rw [hd0]; positivity
    rw [hQ1, hQe] at h2
    have : ((1 + e).degree : ℤ) ≤ 4 := by rw [← hd0]; linarith
    exact_mod_cast this
  · have h3 := congrArg (fun x : Hom W.toAffine W.toAffine ↦ Q x) hfac
    simp only [hd0, Hom.mul_def, Hom.degree_comp, hπq] at h3
    have h4 := Q.map_smul W.frobeniusTrace (1 : Hom W.toAffine W.toAffine)
    rw [hQ1] at h4
    rw [hd0] at h4
    push_cast at h3
    simp only [smul_eq_mul, mul_one] at h4
    nlinarith [h3, h4]

end RamanujanPetersson.SS
