module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux3
public import Mathlib.LinearAlgebra.PID

/-!
# The trace of an operator on `IndT` as a diagonal sum over `(ZMod N)²`

Let `g` be a linear map on families that preserves `IndT N w`, and `f` a linear map on functions
`(ZMod N)² → ℂ` that corresponds to `g` on `KB_bdtr N`: `rhoB_bdtr N (g (iotaB_bdtr N c)) = f c`
for `c ∈ KB_bdtr N`. Then the trace of `g` on `IndT N w` is the diagonal sum
`∑_z f (projB_bdtr N δ_z) z` over `z ∈ (ZMod N)²`, with `δ_z = Pi.single z 1`, that is, the trace
of `f ∘ projB_bdtr N` on all functions.

## Main results

* `trace_IndT_bdtr`: the trace of `g` on `IndT N w` is `∑_z f (projB_bdtr N (Pi.single z 1)) z`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- If `g` preserves `IndT N w` and `rhoB_bdtr N (g (iotaB_bdtr N c)) = f c` for all
`c ∈ KB_bdtr N`, then `g` has trace `∑_z f (projB_bdtr N (Pi.single z 1)) z` on `IndT N w`. -/
theorem trace_IndT_bdtr (N : ℕ) [NeZero N] (w : ℕ) (g : FunN N →ₗ[ℂ] FunN N)
    (hg : ∀ Q ∈ IndT N w, g Q ∈ IndT N w) (f : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N)
    (hρ : ∀ c ∈ KB_bdtr N, rhoB_bdtr N (g (iotaB_bdtr N c)) = f c) :
    LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) g) =
      ∑ z : PVec N, f (projB_bdtr N (Pi.single z 1)) z := by
  classical
  have hK : ∀ c ∈ KB_bdtr N, f c ∈ KB_bdtr N ∧ g (iotaB_bdtr N c) = iotaB_bdtr N (f c) := by
    intro c hc
    have h1 := hg _ (iotaB_mem_bdtr N w hc)
    refine ⟨?_, ?_⟩
    · rw [← hρ c hc]; exact rhoB_mem_bdtr N w h1
    · rw [← hρ c hc, iotaB_rhoB_bdtr N w h1]
  let e : KB_bdtr N ≃ₗ[ℂ] IndT N w := LinearEquiv.ofBijective
    (LinearMap.codRestrict (IndT N w) ((iotaB_bdtr N).comp (KB_bdtr N).subtype)
      (fun c => iotaB_mem_bdtr N w c.2))
    ⟨fun a b h => Subtype.ext (iotaB_inj_bdtr N a.2 b.2 (congrArg Subtype.val h)),
     fun q => ⟨⟨rhoB_bdtr N q, rhoB_mem_bdtr N w q.2⟩, Subtype.ext (iotaB_rhoB_bdtr N w q.2)⟩⟩
  have he : ∀ c : KB_bdtr N, (e c : FunN N) = iotaB_bdtr N c := fun c => rfl
  let fK : KB_bdtr N →ₗ[ℂ] KB_bdtr N := f.restrict (fun c hc => (hK c hc).1)
  have hres : restrictOp (IndT N w) g = e.conj fK := by
    ext1 q
    obtain ⟨c, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply_apply]
    simp only [restrictOp, dite_eq_left hg]
    apply Subtype.ext
    simp only [LinearMap.restrict_coe_apply, he]
    rw [(hK c c.2).2, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, LinearMap.trace_conj']
  have hfp : ∀ x, (f ∘ₗ projB_bdtr N) x ∈ KB_bdtr N := fun x =>
    (hK _ (projB_mem_bdtr N x)).1
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem (KB_bdtr N) (f ∘ₗ projB_bdtr N) hfp
  have h3 : (f ∘ₗ projB_bdtr N).restrict (fun x _ => hfp x) = fK := by
    ext1 c
    apply Subtype.ext
    simp [fK, projB_of_mem_bdtr N c.2]
  rw [h3] at h2
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (PVec N)), Matrix.trace]
  simp [LinearMap.toMatrix_apply]

end RamanujanPeterssonGeneral
