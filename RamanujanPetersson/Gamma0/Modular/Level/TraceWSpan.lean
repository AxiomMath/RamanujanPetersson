module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWAlg
public import RamanujanPetersson.Modular.ES.TraceWHelp
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWPoly

/-!
# The subspaces `A` and `B` of `VN`

`A = VN ∩ ker(1 + S)` and `B = VN ∩ ker(1 + U + U²)`, so that `WN = A ∩ B`. For `w` even, `Φ ∈ VN`
and `g ∈ SL₂(ℤ)`, `Φ - Φ|g ∈ A + B`; for `w > 0` even, `A + B = VN`.

## Main definitions

* `Asp_trw N w`: `A = VN ∩ ker(1 + S)`.
* `Bsp_trw N w`: `B = VN ∩ ker(1 + U + U²)`.
* `eL_trw N x`: `P ↦ δₓ P + δ₋ₓ P`.

## Main results

* `WN_eq_inf_trw`: `WN = A ∩ B`.
* `sub_actN_mem_sup_trw`: `Φ - Φ|g ∈ A + B` for `Φ ∈ VN` and `g ∈ SL₂(ℤ)`.
* `VN_le_sup_of_pos_trw`: `VN ≤ A + B` for `w > 0` even.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section Basic

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- `A = VN ∩ ker(1 + S)`. -/
noncomputable def Asp_trw : Submodule ℂ (FunN N) := VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS))

/-- `B = VN ∩ ker(1 + U + U²)`. -/
noncomputable def Bsp_trw : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))

/-- `WN = A ⊓ B`. -/
theorem WN_eq_inf_trw : WN N w = Asp_trw N w ⊓ Bsp_trw N w := by
  ext Φ
  simp only [WN, Asp_trw, Bsp_trw, Submodule.mem_inf]
  tauto

/-- `WN ≤ VN`. -/
theorem WN_le_VN_trw : WN N w ≤ VN N w := fun _ h => h.1.1

/-- `[A] [B] = [AB]`. -/
theorem hk_mul_trw (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm

/-- `[-M] ≡ [M]` modulo `±1`. -/
theorem pmEq_neg_hk_trw (M : Mat2) : PMEq (hk (-M)) (hk M) := by
  unfold PMEq pmSpan
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)

/-- `(1 - U)(1 + U + U²) ≡ 0` modulo `±1`. -/
theorem pmEq_one_sub_U_trw : PMEq ((1 - hk matU) * (1 + hk matU + hk (matU * matU))) 0 := by
  have e : matU * (matU * matU) = -1 := by rw [← mul_assoc]; exact matU_mul_matU_mul_matU
  have : (1 - hk matU) * (1 + hk matU + hk (matU * matU)) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- `(1 - S)(1 + S) ≡ 0` modulo `±1`. -/
theorem pmEq_one_sub_S_trw : PMEq ((1 - hk matS) * (1 + hk matS)) 0 := by
  have e : matS * matS = -1 := matS_mul_matS
  have : (1 - hk matS) * (1 + hk matS) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- On `VN`, `actN N w (M * M') Φ = actN N w M' (actN N w M Φ)`. -/
theorem actN_mul_trw (M M' : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  rw [← algActN_hk, ← algActN_hk, ← algActN_hk, ← hk_mul_trw, algActN_mul N w _ _ Φ hΦ]

/-- For `w` even, `actN N w (-M) Φ = actN N w M Φ` on `VN`. -/
theorem actN_neg_eq_trw (hw : Even w) (M : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (-M) Φ = actN N w M Φ := by
  rw [← algActN_hk, ← algActN_hk]
  exact algActN_pmEq N w hw (pmEq_neg_hk_trw M) Φ hΦ

/-- For `w` even, a matrix of determinant `1` maps `VN` into `VN`. -/
theorem actN_mem_VN_of_det_trw (hw : Even w) (M : Mat2) (hM : M.det = 1) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w :=
  actN_mem_VN N w hw M (by rw [hM]; simp) Φ hΦ

/-- `det S = 1`. -/
theorem det_matS_trw : matS.det = 1 := by simp [matS, Matrix.det_fin_two]
/-- `det U = 1`. -/
theorem det_matU_trw : matU.det = 1 := by simp [matU, Matrix.det_fin_two]

/-- For `w` even and `Φ ∈ VN`, `Φ - Φ|S ∈ A`. -/
theorem sub_actN_S_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matS Φ ∈ Asp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matS_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_S_trw Φ hΦ

/-- For `w` even and `Φ ∈ VN`, `Φ - Φ|U ∈ B`. -/
theorem sub_actN_U_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matU Φ ∈ Bsp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_U_trw Φ hΦ

/-- For `w` even and `Φ ∈ VN`, `Φ - Φ|T ∈ A + B`. -/
theorem sub_actN_T_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matT Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hUS : actN N w matT Φ = actN N w matS (actN N w matU Φ) := by
    rw [← actN_mul_trw N w matU matS Φ hΦ, matU_mul_matS, actN_neg_eq_trw N w hw _ Φ hΦ]
  have hΨ : actN N w matU Φ ∈ VN N w := actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ
  have : Φ - actN N w matT Φ = (Φ - actN N w matU Φ) +
      (actN N w matU Φ - actN N w matS (actN N w matU Φ)) := by
    rw [hUS]; abel
  rw [this]
  exact add_mem (Submodule.mem_sup_right (sub_actN_U_mem_trw N w hw Φ hΦ))
    (Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw _ hΨ))

/-- On `VN`, the identity matrix acts trivially. -/
theorem actN_one_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w 1 Φ = Φ := by
  have h1 : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
  rw [← algActN_hk, h1, algActN_one N w Φ hΦ]

/-- For `w` even, `g ∈ SL₂(ℤ)` and `Φ ∈ VN`: `Φ - Φ|g ∈ A + B`. -/
theorem sub_actN_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ Φ ∈ VN N w, Φ - actN N w (g : Mat2) Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro Φ hΦ
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw Φ hΦ)
    · exact sub_actN_T_mem_trw N w hw Φ hΦ
  | one => intro Φ hΦ; simp [actN_one_trw N w Φ hΦ]
  | mul x y _ _ hx hy =>
    intro Φ hΦ
    have hΨ : actN N w (x : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe x) Φ hΦ
    have : Φ - actN N w ((x * y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        (Φ - actN N w (x : Mat2) Φ) +
          (actN N w (x : Mat2) Φ - actN N w (y : Mat2) (actN N w (x : Mat2) Φ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Φ hΦ]; abel
    rw [this]
    exact add_mem (hx Φ hΦ) (hy _ hΨ)
  | inv x _ hx =>
    intro Φ hΦ
    have hΨ : actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe _) Φ hΦ
    have h1 : actN N w (x : Mat2)
        (actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ) = Φ := by
      rw [← actN_mul_trw N w _ _ Φ hΦ, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, actN_one_trw N w Φ hΦ]
    have := hx _ hΨ
    rw [h1] at this
    have e : Φ - actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        -(actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ - Φ) := by abel
    rw [e]
    exact neg_mem this

end Basic


section Basis

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- `P ↦ δₓ P + δ₋ₓ P`. -/
noncomputable def eL_trw (x : PVec N) : ℂ[X] →ₗ[ℂ] FunN N :=
  LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) x + LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) (-x)

/-- `eL_trw N x P v = (δₓ P)(v) + (δ₋ₓ P)(v)`. -/
theorem eL_apply_trw (x v : PVec N) (P : ℂ[X]) :
    eL_trw N x P v = (Pi.single x P : FunN N) v + (Pi.single (-x) P : FunN N) v := by
  simp [eL_trw]

/-- `(-x) · M = -(x · M)`. -/
theorem rowAct_neg_trw (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]

/-- `actN N w M (δₓ P) = δ_{x · M} (polyActW w M P)`. -/
theorem actN_single_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (Pi.single x P) = Pi.single (rowAct N x M) (polyActW w M P) := by
  funext y
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : rowAct N x M = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Pi.single_apply, hz]
    · intro hx; exact absurd (by simp) hx
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, h]
    · intro z hz
      have : z ≠ x := by
        rintro rfl; simp at hz; exact h hz
      simp [Pi.single_apply, this]

/-- `actN N w M (eL_trw N x P) = eL_trw N (x · M) (polyActW w M P)`. -/
theorem actN_eL_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (eL_trw N x P) = eL_trw N (rowAct N x M) (polyActW w M P) := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by funext v; simp [eL_apply_trw]
  rw [this, map_add, actN_single_trw, actN_single_trw, rowAct_neg_trw]
  funext v; simp [eL_apply_trw]

/-- For `x` primitive and `P ∈ ℂ[X]_{≤ w}`, `eL_trw N x P ∈ VN N w`. -/
theorem eL_mem_VN_trw (x : PVec N) (hx : addOrderOf x = N) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x P ∈ VN N w := by
  intro v
  simp only [eL_apply_trw]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Pi.single x P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    have h2 : (Pi.single (-x) P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = -x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    exact add_mem h1 h2
  · intro hv
    have h1 : v ≠ x := by rintro rfl; exact hv hx
    have h2 : v ≠ -x := by rintro rfl; exact hv (by rw [addOrderOf_neg]; exact hx)
    simp [Pi.single_apply, h1, h2]
  · simp only [Pi.single_apply]
    have e1 : (-v = x) ↔ (v = -x) := by rw [neg_eq_iff_eq_neg]
    have e2 : (-v = -x) ↔ (v = x) := by rw [neg_inj]
    simp only [e1, e2]
    rw [add_comm]

/-- Every `Φ ∈ VN` is `(1/2) ∑ₓ eL_trw N x (Φ x)`. -/
theorem eL_sum_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ = (1 / 2 : ℂ) • ∑ x : PVec N, eL_trw N x (Φ x) := by
  funext v
  simp only [Pi.smul_apply, Finset.sum_apply, eL_apply_trw, Finset.sum_add_distrib]
  have h1 : ∑ x, (Pi.single x (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx; simp [Pi.single_apply, Ne.symm hx]
    · simp
  have h2 : ∑ x, (Pi.single (-x) (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single (-v)]
    · simp [(hΦ v).2.2]
    · intro x _ hx
      have : v ≠ -x := fun h => hx (by rw [h, neg_neg])
      simp [Pi.single_apply, this]
    · simp
  rw [h1, h2, ← two_smul ℂ (Φ v), smul_smul]
  norm_num

/-- A submodule containing `eL_trw N x P` for every primitive `x` and every `P ∈ ℂ[X]_{≤ w}`
contains `VN N w`. -/
theorem VN_le_of_eL_trw (K : Submodule ℂ (FunN N))
    (h : ∀ x : PVec N, addOrderOf x = N → ∀ P ∈ degreeLT ℂ (w + 1), eL_trw N x P ∈ K) :
    VN N w ≤ K := by
  intro Φ hΦ
  rw [eL_sum_trw N w Φ hΦ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  by_cases hx : addOrderOf x = N
  · exact h x hx _ (hΦ x).1
  · rw [(hΦ x).2.1 hx, map_zero]; exact zero_mem _

/-- For `w` even, `g ∈ SL₂(ℤ)`, a primitive `x` with `x · g = x` and `P ∈ ℂ[X]_{≤ w}`:
`eL_trw N x (P - polyActW w g P) ∈ A + B`. -/
theorem eL_sub_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PVec N)
    (hx : addOrderOf x = N) (hg : rowAct N x (g : Mat2) = x) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x (P - polyActW w (g : Mat2) P) ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have h := sub_actN_mem_sup_trw N w hw g _ (eL_mem_VN_trw N w x hx P hP)
  rw [actN_eL_trw, hg] at h
  rwa [map_sub]

/-- `x · [[1, N], [0, 1]] = x` in `(ZMod N)²`. -/
theorem rowAct_matTN_trw (x : PVec N) : rowAct N x (matTN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matTN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `x · [[1, 0], [N, 1]] = x` in `(ZMod N)²`. -/
theorem rowAct_matLN_trw (x : PVec N) : rowAct N x (matLN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matLN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- For `w > 0` even, `VN ≤ A ⊔ B`. -/
theorem VN_le_sup_of_pos_trw (hw : Even w) (hw0 : 0 < w) : VN N w ≤ Asp_trw N w ⊔ Bsp_trw N w := by
  refine VN_le_of_eL_trw N w _ fun x hx P hP => ?_
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, by simp [matTN_trw, Matrix.det_fin_two]⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, by simp [matLN_trw, Matrix.det_fin_two]⟩
  have key := degreeLT_le_of_gens_trw N w (NeZero.ne N) hw0 ((Asp_trw N w ⊔ Bsp_trw N w).comap (eL_trw N x))
    (fun P hP => eL_sub_mem_sup_trw N w hw gT x hx (rowAct_matTN_trw N x) P hP)
    (by
      have := eL_sub_mem_sup_trw N w hw gL x hx (rowAct_matLN_trw N x) 1 (by
        rw [mem_degreeLT, degree_one]; exact_mod_cast Nat.succ_pos w)
      exact this)
  exact key hP

end Basis

end RamanujanPeterssonGeneral
