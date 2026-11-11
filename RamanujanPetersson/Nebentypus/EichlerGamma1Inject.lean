module

public import RamanujanPetersson.Nebentypus.EichlerGamma1SPoly
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Inject

/-!
# Injectivity of the Eichler period class for `Γ₁(N)`

For `N ≥ 5` and a nonzero cusp form `f` of weight `w + 2` for `Γ₁(N)`, the period function
`F - F|S` of the Eichler family `F = eichFam₁ N w f` is not, on the primitive rows, of the form
`Q|(S - 1)` with `Q ∈ IndTParity N w`. Hence the period polynomial of a nonzero cusp form with
nebentypus is not a coboundary.

## Main results

* `eichFam₁_not_coboundary`: the period function of the Eichler family of `f ≠ 0` is not a
  coboundary.
* `Pfam₁_not_mem_CNParity`: `Pfam₁ w f ∉ CNParity N w` for `f ≠ 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm

/-- For `N ≥ 5` and a nonzero cusp form `f` of weight `w + 2` for `Γ₁(N)`, with
`F = eichFam₁ N w f`: there is no `Q ∈ IndTParity N w` with
`F x z - actF N w S F x z = (algActN N w (S - 1) Q x)(z)` for all primitive rows `x` and all `z`
with `Im z > 0`. -/
theorem eichFam₁_not_coboundary (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (hf : f ≠ 0) (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    ¬ ∀ x : PVec N, addOrderOf x = N → ∀ z : ℂ, 0 < z.im →
      eichFam₁ N w f x z - actF N w matS (eichFam₁ N w f) x z =
        (algActN N w (hk matS - 1) Q x).eval z := by
  intro H
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  have hQV : ∀ v, Q v ∈ degreeLT ℂ (w + 1) := fun v => (hQ.1 v).1
  have hQT : actN N w matT Q = Q := by
    have := LinearMap.mem_ker.mp hQ.2
    simpa [sub_eq_zero] using this
  set F := eichFam₁ N w f with hF
  have hdata : ∀ x : PVec N, ExpDecayAn3 (famF₁ N ((w:ℤ) + 2) f x) ∧
      DifferentiableOn ℂ (famF₁ N ((w:ℤ) + 2) f x) UHPAn3 := fun x =>
    slash_cuspForm_gamma1 N hk f (liftSL N x)
  let G : PVec N → ℂ → ℂ := fun x z => F x z + (Q x).eval z
  have hFT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT F y z = F y z :=
    fun y hy z hz => actF_T_eichFam₁ N w f y hy z hz
  have hdetS : 0 < matS.det := by simp [matS, Matrix.det_fin_two]
  have hdetT : 0 < matT.det := by simp [matT, Matrix.det_fin_two]
  have hGS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS G y z = G y z := by
    intro y hy z hz
    have h1 : actF N w matS G y z = actF N w matS F y z + (actN N w matS Q y).eval z := by
      rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
        actF_poly_an3 N w hdetS Q hQV y hz]
    have h2 := H y hy z hz
    rw [algActN_S_an3 N w hQV] at h2
    simp only [LinearMap.sub_apply, Pi.sub_apply, eval_sub] at h2
    rw [h1]
    show _ = F y z + (Q y).eval z
    linear_combination (-1 : ℂ) * h2
  have hGT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT G y z = G y z := by
    intro y hy z hz
    rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
      actF_poly_an3 N w hdetT Q hQV y hz, hQT, hFT y hy z hz]
  have hinv : ∀ σ, FamInvAn3 N w G σ := famInv_of_gen_an3 hGS hGT
  have hFinvT : FamInvAn3 N w F ModularGroup.T := famInv_T_of_an3 hFT
  have hQconst : ∀ x, IsPrimAn3 N x → ∃ c, Q x = C c := by
    intro x hx
    refine const_of_periodic_an3 (Q x) N (NeZero.pos N) fun z hz => ?_
    have h1 := periodic_of_famInv_T_an3 (hinv ModularGroup.T) hx hz
    have h2 := periodic_of_famInv_T_an3 hFinvT hx hz
    simp only [G] at h1
    linear_combination h1 - h2
  have hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (G x) UHPAn3 := by
    intro x hx
    exact (differentiableOn_eich_an3 (hdata x).2 (hdata x).1 w).add
      (Polynomial.differentiable _).differentiableOn
  have hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖G x z‖ ≤ B := by
    intro x hx
    obtain ⟨B1, hB1⟩ := norm_eich_le_an3 (hdata x).1 w
    obtain ⟨c, hc⟩ := hQconst x hx
    refine ⟨1, B1 + ‖c‖, fun z hz hz1 => ?_⟩
    calc ‖G x z‖ ≤ ‖F x z‖ + ‖(Q x).eval z‖ := norm_add_le _ _
      _ ≤ B1 + ‖c‖ := by
        rw [hc, eval_C]
        exact add_le_add (hB1 z hz1) le_rfl
  have hx0 := isPrim_e0_an3 N (by omega)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z : ℂ, 0 < z.im → G ![0, 1] z = c := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact (family_neg_an3 hinv hhol hbdd _ hx0).2 h0
    · exact ⟨0, (family_neg_an3 hinv hhol hbdd _ hx0).1 h0⟩
  set x0 : PVec N := ![0, 1] with hx0def
  have hP : (C c - Q x0).natDegree ≤ w := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : Q x0 = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (hQV x0))
      omega
  have hzero := eich_poly_zero_an3 (hdata x0).2 (hdata x0).1 w (C c - Q x0) hP (fun z hz => by
    have := hc z hz
    show F x0 z = _
    simp only [G] at this
    rw [eval_sub, eval_C]
    linear_combination this)
  have hslash : (⇑f ∣[((w : ℤ) + 2)] liftSL N x0) = ⇑f := by
    have heq : (⇑f ∣[((w : ℤ) + 2)] liftSL N x0) =
        ⇑f ∣[((w : ℤ) + 2)] (1 : SL(2, ℤ)) := by
      refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
      have hr := liftSL_row_an1 hx0
      fin_cases i
      · simpa [hx0def] using congrFun hr 0
      · simpa [hx0def] using congrFun hr 1
    simpa using heq
  apply hf
  refine DFunLike.ext _ _ fun τ => ?_
  have h1 := hzero τ τ.2
  have h2 : famF₁ N ((w:ℤ) + 2) f x0 τ = f τ := by
    unfold famF₁
    rw [dite_eq_left τ.2, hslash]
  rw [h2] at h1
  simpa using h1



/-- For `N ≥ 5` and a cusp form `f ≠ 0` with nebentypus, the period polynomial `Pfam₁ w f` does not
lie in `CNParity N w`. -/
theorem Pfam₁_not_mem_CNParity (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hf : f.toCuspForm ≠ 0) :
    Pfam₁ w f ∉ CNParity N w := by
  intro h
  obtain ⟨Q, hQ, hQe⟩ := h
  refine eichFam₁_not_coboundary N hN w f.toCuspForm hf Q hQ
    (fun x hx z hz => ?_)
  rw [Pfam₁_spec w f x hx z hz]
  have heq : algActN N w (hk matS - 1) Q = Pfam₁ w f := hQe
  rw [heq]

end RamanujanPeterssonNebentypus
