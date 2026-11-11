module

public import RamanujanPetersson.Nebentypus.ParityTraceWZero
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWWN

/-!
# The trace on `WNParity` and the trace on `VNParity`

Let `ξ` be supported on matrices of determinant `m` coprime to `N` and satisfy property (B) of
Popa–Zagier, and let `s` be coprime to `N`. Then `[sI] ξ` exchanges `AParity N w` and
`BParity N w`, so its trace on `WNParity N w = AParity N w ⊓ BParity N w` is its trace on
`VNParity N w` minus its trace on `VNParity N w ⧸ (AParity N w + BParity N w)`. This quotient is
`0` for `w > 0`, and for `w = 0` it is a line on which `[sI] ξ` acts by the sum `∑_M ξ(M)` of the
coefficients of `ξ`.

## Main results

* `finiteDimensional_VNParity`: `VNParity N w` is finite-dimensional.
* `scal_mem_WNParity`, `scal_mem_CNParity`: under property (B), respectively (A), `[sI] ξ`
  preserves `WNParity N w`, respectively `CNParity N w`.
* `trace_WNParity_eq`: the trace of `[sI] ξ` on `WNParity N w` is its trace on `VNParity N w`,
  minus `∑_M ξ(M)` when `w = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- For `m` and `s` coprime to `N` and `ξ` supported on matrices of determinant `m`,
`algActN N w (hk (pScal s) * ξ)` maps `VNParity N w` into itself. -/
theorem scal_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ VNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ hΦ]
  exact algActN_mem_VNParity_trw N w m hm ξ hS _
    (actN_pScal_mem_VNParity_trw N w s hs Φ hΦ)

/-- If `ξ'` satisfies property (B) of Popa–Zagier and preserves `VNParity N w`, then
`algActN N w ξ'` maps `AParity N w` into `BParity N w`. -/
theorem scal_AParity_to_BParity {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VNParity N w,
      algActN N w ξ' Φ ∈ VNParity N w)
    (Φ : FunN N) (hΦ : Φ ∈ AParity N w) :
    algActN N w ξ' Φ ∈ BParity N w := by
  obtain ⟨η, hη⟩ := hB.2
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_mul_parity N w _ _ Φ hΦ.1,
    algActN_pmEq_parity N w hη Φ hΦ.1,
    algActN_mul_parity N w _ _ Φ hΦ.1]
  have hk : algActN N w (1 + hk matS) Φ = 0 := hΦ.2
  rw [hk, map_zero]

/-- If `ξ'` satisfies property (B) of Popa–Zagier and preserves `VNParity N w`, then
`algActN N w ξ'` maps `BParity N w` into `AParity N w`. -/
theorem scal_BParity_to_AParity {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VNParity N w,
      algActN N w ξ' Φ ∈ VNParity N w)
    (Φ : FunN N) (hΦ : Φ ∈ BParity N w) :
    algActN N w ξ' Φ ∈ AParity N w := by
  obtain ⟨η, hη⟩ := hB.1
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_mul_parity N w _ _ Φ hΦ.1,
    algActN_pmEq_parity N w hη Φ hΦ.1,
    algActN_mul_parity N w _ _ Φ hΦ.1]
  have hk : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [hk, map_zero]

/-- `VNParity` is finite-dimensional. -/
theorem finiteDimensional_VNParity : FiniteDimensional ℂ (VNParity N w) := by
  haveI : ∀ _ : PVec N, Module.Finite ℂ (degreeLT ℂ (w + 1)) :=
    fun _ => LinearEquiv.finiteDimensional
      (degreeLTEquiv ℂ (w + 1)).symm
  let φ : VNParity N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun v =>
      LinearMap.codRestrict (degreeLT ℂ (w + 1))
        ((LinearMap.proj v).comp (VNParity N w).subtype)
        (fun Φ => (Φ.2 v).1)
  have hinj : Function.Injective φ := by
    intro Φ Ψ h
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v : ℂ[X])) h
  exact Module.Finite.of_injective φ hinj

/-- An element of `VNParity N w` lying in `AParity N w ⊔ BParity N w` lies in the supremum of the
preimages of `AParity N w` and `BParity N w` in `VNParity N w`. -/
theorem mem_sup_comap_parity (x : VNParity N w)
    (hx : (x : FunN N) ∈ AParity N w ⊔ BParity N w) :
    x ∈ (AParity N w).comap (VNParity N w).subtype ⊔
      (BParity N w).comap (VNParity N w).subtype := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have he : x = (⟨a, ha.1⟩ : VNParity N w) +
      ⟨b, hb.1⟩ := Subtype.ext hab.symm
  rw [he]
  exact Submodule.add_mem_sup
    (show (⟨a, ha.1⟩ : VNParity N w) ∈ _ from ha)
    (show (⟨b, hb.1⟩ : VNParity N w) ∈ _ from hb)

/-- For `m` and `s` coprime to `N` and `ξ` supported on matrices of determinant `m` satisfying
property (B) of Popa–Zagier, `algActN N w (hk (pScal s) * ξ)` maps `WNParity N w` into itself. -/
theorem scal_mem_WNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hB : PropB ξ)
    (Φ : FunN N) (hΦ : Φ ∈ WNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ WNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ
    (WNParity_le_VNParity N w hΦ)]
  refine algActN_mem_WNParity N w m hm ξ hS hB _ ?_
  have h := algActN_pScal_mem_WNParity N w s hs Φ hΦ
  rwa [algActN_hk] at h

/-- For `m ≥ 1` and `s` coprime to `N` and `ξ` supported on matrices of determinant `m` satisfying
property (A) of Popa–Zagier, `algActN N w (hk (pScal s) * ξ)` maps `CNParity N w` into itself. -/
theorem scal_mem_CNParity (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ)
    (Φ : FunN N) (hΦ : Φ ∈ CNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ CNParity N w := by
  rw [algActN_scal_mul_parity N w s ξ Φ
    (WNParity_le_VNParity N w (CNParity_le_WNParity N w hΦ))]
  refine algActN_mem_CNParity N w m hm1 hm ξ hS hA _ ?_
  have h := algActN_pScal_mem_CNParity N w s hs Φ hΦ
  rwa [algActN_hk] at h

/-- For `m` and `s` coprime to `N` and `ξ` supported on matrices of determinant `m` satisfying
property (B) of Popa–Zagier, the trace of `algActN N w (hk (pScal s) * ξ)` on `WNParity N w` is its
trace on `VNParity N w`, minus `coeffSum_trw ξ = ∑_M ξ(M)` when `w = 0`. -/
theorem trace_WNParity_eq (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (WNParity N w)
      (restrictOp (WNParity N w)
        (algActN N w (hk (pScal s) * ξ))) =
      LinearMap.trace ℂ (VNParity N w)
        (restrictOp (VNParity N w)
          (algActN N w (hk (pScal s) * ξ))) -
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
  haveI := finiteDimensional_VNParity N w
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hV : ∀ Φ ∈ VNParity N w, f Φ ∈ VNParity N w :=
    scal_mem_VNParity N w m hm s hs ξ hS
  have hW : ∀ Φ ∈ WNParity N w, f Φ ∈ WNParity N w :=
    scal_mem_WNParity N w m hm s hs ξ hS hB
  have hB' := PropB.scal_trw s hB
  rw [restrictOp_eq_trw _ f hV, restrictOp_eq_trw _ f hW]
  set fV := f.restrict hV with hfV
  let AV : Submodule ℂ (VNParity N w) :=
    (AParity N w).comap (VNParity N w).subtype
  let BV : Submodule ℂ (VNParity N w) :=
    (BParity N w).comap (VNParity N w).subtype
  have hAB : ∀ x ∈ AV, fV x ∈ BV :=
    fun x hx => scal_AParity_to_BParity N w hB' hV x hx
  have hBA : ∀ x ∈ BV, fV x ∈ AV :=
    fun x hx => scal_BParity_to_AParity N w hB' hV x hx
  have hK : AV ⊔ BV ≤ (AV ⊔ BV).comap fV := sup_le
    (fun x hx => Submodule.mem_sup_right (hAB x hx))
    (fun x hx => Submodule.mem_sup_left (hBA x hx))
  have hC : ∀ x ∈ AV ⊓ BV, fV x ∈ AV ⊓ BV :=
    fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_eq_inf_add_quot_trw AV BV fV hAB hBA hK hC
  have heq : AV ⊓ BV =
      (WNParity N w).comap (VNParity N w).subtype := by
    ext x
    rw [WNParity_eq_inf]
    rfl
  have hcomap : ∀ x ∈
      (WNParity N w).comap (VNParity N w).subtype,
      fV x ∈ (WNParity N w).comap (VNParity N w).subtype :=
    fun x hx => hW x hx
  have step1 :
      LinearMap.trace ℂ (AV ⊓ BV : Submodule ℂ (VNParity N w))
          (fV.restrict hC) =
        LinearMap.trace ℂ (WNParity N w) (f.restrict hW) := by
    rw [trace_restrict_congr_trw heq fV hC hcomap]
    exact trace_comap_eq_trw (WNParity_le_VNParity N w) f hV hW
  rw [step1] at key
  have hq :
      LinearMap.trace ℂ (VNParity N w ⧸ (AV ⊔ BV))
          ((AV ⊔ BV).mapQ (AV ⊔ BV) fV hK) =
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
    by_cases hw0 : w = 0
    · subst w
      rw [ite_eq_left rfl]
      let lV : VNParity N 0 →ₗ[ℂ] ℂ :=
        (lamN_trw N).comp (VNParity N 0).subtype
      have hsurj : Function.Surjective lV := by
        intro c
        refine ⟨⟨eLParity N 0 ![0, 1] (C (c / 2)),
          eLParity_mem_VNParity N 0 _ (addOrderOf_zero_one_trw N) _
            (mem_degreeLT.2
              (lt_of_le_of_lt degree_C_le (by norm_num)))⟩, ?_⟩
        show lamN_trw N (eLParity N 0 ![0, 1] (C (c / 2))) = c
        rw [lamN_eLParity_zero]
        simp
        ring
      have hfl : ∀ x,
          lV (fV x) = (coeffSum_trw ξ : ℂ) * lV x := by
        intro x
        show lamN_trw N (f x) = _
        have he : lV x = lamN_trw N x.1 := rfl
        rw [he, hf, lamN_algActN_trw, coeffSum_mul_trw,
          coeffSum_hk_trw]
        push_cast
        ring
      have hKe : AV ⊔ BV = LinearMap.ker lV := by
        apply le_antisymm
        · exact sup_le
            (fun x hx => AParity_le_ker_lam_zero N hx)
            (fun x hx => BParity_le_ker_lam_zero N hx)
        · intro x hx
          exact mem_sup_comap_parity N 0 x
            (ker_lam_le_sup_parity_zero N ⟨x.2, hx⟩)
      exact trace_mapQ_of_functional_ker_trw lV hsurj fV _ hfl _ hKe hK
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      have htop : AV ⊔ BV = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_sup_comap_parity N w x
          (VNParity_le_sup_of_pos N w hw' x.2)
      haveI : Subsingleton (VNParity N w ⧸ (AV ⊔ BV)) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact trace_of_subsingleton_trw _
  rw [hq] at key
  rw [key]
  ring

end RamanujanPeterssonNebentypus
