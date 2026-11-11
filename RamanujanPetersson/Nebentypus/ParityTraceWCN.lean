module

public import RamanujanPetersson.Nebentypus.ParityTraceWKer
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWCN

/-!
# The trace of `[sI] ξ` on `CNParity`

The coboundaries `CNParity N w` are the image of `IndTParity N w` under `S - 1`, and the kernel of
this map is `0` for `w > 0` and the line of the constant family on the primitive vectors for
`w = 0`. Hence, for `ξ` supported on determinant `m ≥ 1` coprime to `N` satisfying property (A) of
Popa–Zagier and `s` coprime to `N`, the trace of `[sI] ξ` on `CNParity N w` is the trace
`bdryTrParity N w s m` of `[sI] T_m^∞` on `IndTParity N w`, minus `σ₁(m)` when `w = 0`.

## Main definitions

* `bdryTrParity N w s m`: the trace of `[sI] T_m^∞` on `IndTParity N w`.

## Main results

* `trace_CNParity_eq`: the trace formula above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- The trace of `[sI] T_m^∞ = hk (pScal s) * heckeInfty m` on `IndTParity N w`. -/
def bdryTrParity (s m : ℕ) : ℂ :=
  LinearMap.trace ℂ (IndTParity N w)
    (restrictOp (IndTParity N w)
      (algActN N w (hk (pScal s) * heckeInfty m)))

/-- `IndTParity N w ≤ VNParity N w`. -/
theorem IndTParity_le_VNParity : IndTParity N w ≤ VNParity N w :=
  fun _ h => h.1

/-- Let `m ≥ 1` and `s` be coprime to `N`, and let `ξ` be supported on matrices of determinant `m`
and satisfy property (A) of Popa–Zagier. Then the trace of `algActN N w (hk (pScal s) * ξ)` on
`CNParity N w` is `bdryTrParity N w s m`, minus `σ₁(m)` when `w = 0`. -/
theorem trace_CNParity_eq (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    LinearMap.trace ℂ (CNParity N w)
      (restrictOp (CNParity N w)
        (algActN N w (hk (pScal s) * ξ))) =
      bdryTrParity N w s m -
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (IndTParity N w) :=
    Submodule.finiteDimensional_of_le (IndTParity_le_VNParity N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hCN : ∀ x ∈ CNParity N w, f x ∈ CNParity N w :=
    scal_mem_CNParity N w m hm1 hm s hs ξ hS hA
  have hInd : ∀ x ∈ IndTParity N w,
      algActN N w (hk (pScal s) * heckeInfty m) x ∈
        IndTParity N w :=
    scalInfty_mem_IndTParity N w m hm1 hm s hs
  rw [restrictOp_eq_trw _ f hCN]
  unfold bdryTrParity
  rw [restrictOp_eq_trw _ _ hInd]
  set g :=
    (algActN N w (hk (pScal s) * heckeInfty m)).restrict hInd
      with hg
  let ψ : IndTParity N w →ₗ[ℂ] CNParity N w :=
    (algActN N w (hk matS - 1)).restrict
      (p := IndTParity N w) (q := CNParity N w)
      (fun x hx => Submodule.mem_map_of_mem hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcomm : ∀ x, ψ (g x) = (f.restrict hCN) (ψ x) := by
    intro x
    apply Subtype.ext
    exact intertwine_parity N w m s ξ hA x.1 x.2
  have key := trace_eq_ker_add_trw ψ hψ g (f.restrict hCN) hcomm
  have kt : ∀ hkk :
      (∀ x ∈ LinearMap.ker ψ, g x ∈ LinearMap.ker ψ),
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict hkk) =
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)
        else 0 := by
    intro hkk
    have hker : ∀ x : LinearMap.ker ψ,
        algActN N w (hk matS - 1) x.1.1 = 0 := by
      intro x
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      exact congrArg Subtype.val hx
    by_cases hw0 : w = 0
    · subst w
      rw [ite_eq_left rfl]
      let u' : LinearMap.ker ψ :=
        ⟨⟨uPrim_trw N, uPrim_mem_IndTParity_zero N⟩, by
          rw [LinearMap.mem_ker]
          exact Subtype.ext (uPrim_phi_parity_zero N)⟩
      have hne : u' ≠ 0 := by
        intro hzero
        exact uPrim_ne_zero_trw N
          (congrArg (fun x : LinearMap.ker ψ => x.1.1) hzero)
      have hmul : ∀ v : LinearMap.ker ψ, ∃ c : ℂ, c • u' = v := by
        intro v
        obtain ⟨c, hc⟩ :=
          IndTParity_ker_zero_const N v.1.1 v.1.2 (hker v)
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
      have hfin : Module.finrank ℂ (LinearMap.ker ψ) = 1 :=
        (finrank_eq_one_iff_of_nonzero' u' hne).2 hmul
      have hgu : g.restrict hkk u' =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • u' := by
        apply Subtype.ext
        apply Subtype.ext
        exact algActN_scalInfty_uPrim_trw N m hm s hs
      have hop : g.restrict hkk =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) •
            (LinearMap.id : LinearMap.ker ψ →ₗ[ℂ] _) := by
        refine LinearMap.ext fun v => ?_
        obtain ⟨c, rfl⟩ := hmul v
        rw [map_smul, hgu]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        exact smul_comm _ _ _
      rw [hop, map_smul, LinearMap.trace_id, hfin]
      simp
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      haveI : Subsingleton (LinearMap.ker ψ) :=
        ⟨fun a b => by
          have ha := IndTParity_ker_zero N w hw' a.1.1 a.1.2 (hker a)
          have hb := IndTParity_ker_zero N w hw' b.1.1 b.1.2 (hker b)
          exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
      exact trace_of_subsingleton_trw _
  rw [key, kt]
  ring

end RamanujanPeterssonNebentypus
