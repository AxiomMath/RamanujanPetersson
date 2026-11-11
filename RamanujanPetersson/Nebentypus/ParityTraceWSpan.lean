module

public import RamanujanPetersson.Nebentypus.ParityTraceWAlg
public import RamanujanPetersson.Modular.ES.TraceWHelp
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWSpan

/-!
# `VNParity = AParity + BParity` in positive degree

Let `AParity N w` and `BParity N w` be the kernels of `1 + S` and of `1 + U + U²` on
`VNParity N w`, so that `WNParity N w = AParity N w ⊓ BParity N w`. For `g ∈ SL(2, ℤ)` and
`Φ ∈ VNParity N w`, `Φ - Φ|g` lies in `AParity N w + BParity N w`. The families
`δₓ P + (-1)^w δ₋ₓ P`, with `x` primitive and `deg P ≤ w`, span `VNParity N w`, and for `w > 0`
they lie in `AParity N w + BParity N w`; hence `VNParity N w = AParity N w + BParity N w`.

## Main definitions

* `AParity N w`, `BParity N w`: the kernels of `1 + S` and of `1 + U + U²` on `VNParity N w`.
* `eLParity N w x`: the map `P ↦ δₓ P + (-1)^w δ₋ₓ P`.

## Main results

* `WNParity_eq_inf`: `WNParity N w = AParity N w ⊓ BParity N w`.
* `sub_actN_mem_sup_parity`: `Φ - Φ|g ∈ AParity N w ⊔ BParity N w` for `g ∈ SL(2, ℤ)`.
* `eLParity_sum`: `Φ = (1/2) ∑ₓ eLParity N w x (Φ x)` for `Φ ∈ VNParity N w`.
* `VNParity_le_sup_of_pos`: `VNParity N w ≤ AParity N w ⊔ BParity N w` for `w > 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- `AParity N w = VNParity N w ⊓ ker (1 + S)`. -/
def AParity : Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (algActN N w (1 + hk matS))

/-- `BParity N w = VNParity N w ⊓ ker (1 + U + U²)`. -/
def BParity : Submodule ℂ (FunN N) :=
  VNParity N w ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))

/-- `WNParity N w = AParity N w ⊓ BParity N w`. -/
theorem WNParity_eq_inf : WNParity N w = AParity N w ⊓ BParity N w := by
  ext Φ
  simp only [WNParity, AParity, BParity, Submodule.mem_inf]
  tauto

/-- `WNParity N w ≤ VNParity N w`. -/
theorem WNParity_le_VNParity : WNParity N w ≤ VNParity N w :=
  fun _ h => h.1.1

/-- For `Φ ∈ VNParity N w`, `actN N w (M * M') Φ = actN N w M' (actN N w M Φ)`. -/
theorem actN_mul_parity (M M' : Mat2) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  rw [← algActN_hk, ← algActN_hk, ← algActN_hk,
    ← hk_mul_trw, algActN_mul_parity N w _ _ Φ hΦ]

/-- For `Φ ∈ VNParity N w`, `actN N w (-M) Φ = actN N w M Φ`. -/
theorem actN_neg_eq_parity (M : Mat2) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    actN N w (-M) Φ = actN N w M Φ :=
  actN_neg_mat_parity N w M Φ (fun v => (hΦ v).2.2)

/-- If `det M = 1`, then `actN N w M` maps `VNParity N w` into itself. -/
theorem actN_mem_VNParity_of_det (M : Mat2) (hM : M.det = 1)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w M Φ ∈ VNParity N w :=
  actN_mem_VNParity N w M (by rw [hM]; simp) Φ hΦ

/-- For `Φ ∈ VNParity N w`, `Φ - actN N w matS Φ ∈ AParity N w`. -/
theorem sub_actN_S_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matS Φ ∈ AParity N w := by
  refine ⟨sub_mem hΦ
    (actN_mem_VNParity_of_det N w _ det_matS_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_one_sub_parity N w Φ hΦ,
    ← algActN_mul_parity N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_parity N w pmEq_one_sub_S_trw Φ hΦ

/-- For `Φ ∈ VNParity N w`, `Φ - actN N w matU Φ ∈ BParity N w`. -/
theorem sub_actN_U_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matU Φ ∈ BParity N w := by
  refine ⟨sub_mem hΦ
    (actN_mem_VNParity_of_det N w _ det_matU_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_one_sub_parity N w Φ hΦ,
    ← algActN_mul_parity N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_parity N w pmEq_one_sub_U_trw Φ hΦ

/-- For `Φ ∈ VNParity N w`, `Φ - actN N w matT Φ ∈ AParity N w ⊔ BParity N w`. -/
theorem sub_actN_T_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matT Φ ∈ AParity N w ⊔ BParity N w := by
  have hUS : actN N w matT Φ =
      actN N w matS (actN N w matU Φ) := by
    rw [← actN_mul_parity N w matU matS Φ hΦ,
      matU_mul_matS, actN_neg_eq_parity N w _ Φ hΦ]
  have hΨ : actN N w matU Φ ∈ VNParity N w :=
    actN_mem_VNParity_of_det N w _ det_matU_trw Φ hΦ
  have he : Φ - actN N w matT Φ =
      (Φ - actN N w matU Φ) +
        (actN N w matU Φ - actN N w matS (actN N w matU Φ)) := by
    rw [hUS]
    abel
  rw [he]
  exact add_mem
    (Submodule.mem_sup_right (sub_actN_U_mem_parity N w Φ hΦ))
    (Submodule.mem_sup_left (sub_actN_S_mem_parity N w _ hΨ))

/-- `actN N w 1 Φ = Φ` for `Φ ∈ VNParity N w`. -/
theorem actN_one_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w 1 Φ = Φ := by
  have h1 : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
  rw [← algActN_hk, h1, algActN_one_parity N w Φ hΦ]

/-- For `g ∈ SL(2, ℤ)` and `Φ ∈ VNParity N w`, `Φ - actN N w g Φ ∈ AParity N w ⊔ BParity N w`. -/
theorem sub_actN_mem_sup_parity
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ Φ ∈ VNParity N w,
      Φ - actN N w (g : Mat2) Φ ∈ AParity N w ⊔ BParity N w := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro Φ hΦ
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left (sub_actN_S_mem_parity N w Φ hΦ)
    · exact sub_actN_T_mem_parity N w Φ hΦ
  | one =>
    intro Φ hΦ
    simp [actN_one_parity N w Φ hΦ]
  | mul x y _ _ hx hy =>
    intro Φ hΦ
    have hΨ : actN N w (x : Mat2) Φ ∈ VNParity N w :=
      actN_mem_VNParity_of_det N w _
        (Matrix.SpecialLinearGroup.det_coe x) Φ hΦ
    have he : Φ -
          actN N w ((x * y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        (Φ - actN N w (x : Mat2) Φ) +
          (actN N w (x : Mat2) Φ -
            actN N w (y : Mat2) (actN N w (x : Mat2) Φ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul,
        actN_mul_parity N w _ _ Φ hΦ]
      abel
    rw [he]
    exact add_mem (hx Φ hΦ) (hy _ hΨ)
  | inv x _ hx =>
    intro Φ hΦ
    have hΨ : actN N w
        ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ ∈
        VNParity N w :=
      actN_mem_VNParity_of_det N w _
        (Matrix.SpecialLinearGroup.det_coe _) Φ hΦ
    have h1 : actN N w (x : Mat2)
        (actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ) =
        Φ := by
      rw [← actN_mul_parity N w _ _ Φ hΦ,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, actN_one_parity N w Φ hΦ]
    have hi := hx _ hΨ
    rw [h1] at hi
    have he : Φ -
          actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        -(actN N w
            ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ - Φ) := by
      abel
    rw [he]
    exact neg_mem hi

/-- The linear map `P ↦ δₓ P + centralScalar w • δ₋ₓ P` from `ℂ[X]` to the families
`PVec N → ℂ[X]`, where `δₓ P` is `P` at `x` and `0` elsewhere. -/
def eLParity (x : PVec N) : ℂ[X] →ₗ[ℂ] FunN N :=
  LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) x +
    centralScalar w •
      LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) (-x)

/-- `eLParity N w x P v = Pi.single x P v + centralScalar w • Pi.single (-x) P v`. -/
theorem eLParity_apply (x v : PVec N) (P : ℂ[X]) :
    eLParity N w x P v =
      (Pi.single x P : FunN N) v +
        centralScalar w • (Pi.single (-x) P : FunN N) v := by
  simp [eLParity]

/-- `actN N w M (Pi.single x P) = Pi.single (x · M) (polyActW w M P)`. -/
theorem actN_single_parity (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (Pi.single x P) =
      Pi.single (rowAct N x M) (polyActW w M P) :=
  actN_single_trw N w M x P

/-- `actN N w M (eLParity N w x P) = eLParity N w (x · M) (polyActW w M P)`. -/
theorem actN_eLParity (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (eLParity N w x P) =
      eLParity N w (rowAct N x M) (polyActW w M P) := by
  have he : eLParity N w x P =
      (Pi.single x P : FunN N) +
        centralScalar w • (Pi.single (-x) P : FunN N) := by
    funext v
    simp [eLParity_apply]
  rw [he, map_add, map_smul, actN_single_parity, actN_single_parity,
    rowAct_neg_trw]
  funext v
  simp [eLParity_apply]

/-- If `x` is primitive and `deg P ≤ w`, then `eLParity N w x P ∈ VNParity N w`. -/
theorem eLParity_mem_VNParity (x : PVec N) (hx : addOrderOf x = N)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eLParity N w x P ∈ VNParity N w := by
  intro v
  simp only [eLParity_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Pi.single x P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = x
      · subst h
        simpa using hP
      · simp [Pi.single_apply, h]
    have h2 : (Pi.single (-x) P : FunN N) v ∈
        degreeLT ℂ (w + 1) := by
      by_cases h : v = -x
      · subst h
        simpa using hP
      · simp [Pi.single_apply, h]
    exact add_mem h1 (Submodule.smul_mem _ _ h2)
  · intro hv
    have h1 : v ≠ x := by
      rintro rfl
      exact hv hx
    have h2 : v ≠ -x := by
      rintro rfl
      exact hv (by rw [addOrderOf_neg]; exact hx)
    simp [Pi.single_apply, h1, h2]
  · simp only [Pi.single_apply]
    have e1 : (-v = x) ↔ (v = -x) := by rw [neg_eq_iff_eq_neg]
    have e2 : (-v = -x) ↔ (v = x) := by rw [neg_inj]
    simp only [e1, e2]
    split_ifs <;>
      simp [centralScalar_mul_self, add_comm, smul_add, smul_smul]

/-- For `Φ ∈ VNParity N w`, `Φ = (1/2) ∑ₓ eLParity N w x (Φ x)`. -/
theorem eLParity_sum (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ = (1 / 2 : ℂ) •
      ∑ x : PVec N, eLParity N w x (Φ x) := by
  funext v
  simp only [Pi.smul_apply, Finset.sum_apply, eLParity_apply,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  have h1 : ∑ x,
      (Pi.single x (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx
      simp [Pi.single_apply, Ne.symm hx]
    · simp
  have h2 : ∑ x,
      (Pi.single (-x) (Φ x) : FunN N) v = Φ (-v) := by
    rw [Finset.sum_eq_single (-v)]
    · simp
    · intro x _ hx
      have hvx : v ≠ -x := fun he => hx (by rw [he, neg_neg])
      simp [Pi.single_apply, hvx]
    · simp
  rw [h1, h2, (hΦ v).2.2, smul_smul, centralScalar_mul_self,
    one_smul, ← two_smul ℂ (Φ v), smul_smul]
  norm_num

/-- A submodule containing `eLParity N w x P` for every primitive `x` and every `P` of degree at
most `w` contains `VNParity N w`. -/
theorem VNParity_le_of_eLParity (K : Submodule ℂ (FunN N))
    (h : ∀ x : PVec N, addOrderOf x = N →
      ∀ P ∈ degreeLT ℂ (w + 1), eLParity N w x P ∈ K) :
    VNParity N w ≤ K := by
  intro Φ hΦ
  rw [eLParity_sum N w Φ hΦ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  by_cases hx : addOrderOf x = N
  · exact h x hx _ (hΦ x).1
  · rw [(hΦ x).2.1 hx, map_zero]
    exact zero_mem _

/-- If `x` is primitive, `g ∈ SL(2, ℤ)` satisfies `x · g = x`, and `deg P ≤ w`, then
`eLParity N w x (P - polyActW w g P) ∈ AParity N w ⊔ BParity N w`. -/
theorem eLParity_sub_mem_sup
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PVec N)
    (hx : addOrderOf x = N) (hg : rowAct N x (g : Mat2) = x)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eLParity N w x (P - polyActW w (g : Mat2) P) ∈
      AParity N w ⊔ BParity N w := by
  have h := sub_actN_mem_sup_parity N w g _
    (eLParity_mem_VNParity N w x hx P hP)
  rw [actN_eLParity, hg] at h
  rwa [map_sub]

/-- For `w > 0`, `VNParity N w ≤ AParity N w ⊔ BParity N w`. -/
theorem VNParity_le_sup_of_pos (hw0 : 0 < w) :
    VNParity N w ≤ AParity N w ⊔ BParity N w := by
  refine VNParity_le_of_eLParity N w _ fun x hx P hP => ?_
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matTN_trw N, by simp [matTN_trw, Matrix.det_fin_two]⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matLN_trw N, by simp [matLN_trw, Matrix.det_fin_two]⟩
  have key := degreeLT_le_of_gens_trw N w (NeZero.ne N) hw0
    ((AParity N w ⊔ BParity N w).comap (eLParity N w x))
    (fun P hP => eLParity_sub_mem_sup N w gT x hx
      (rowAct_matTN_trw N x) P hP)
    (by
      have h := eLParity_sub_mem_sup N w gL x hx
        (rowAct_matLN_trw N x) 1 (by
          rw [mem_degreeLT, degree_one]
          exact_mod_cast Nat.succ_pos w)
      exact h)
  exact key hP

end RamanujanPeterssonNebentypus
