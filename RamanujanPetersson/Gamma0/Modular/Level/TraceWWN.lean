module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWZero

/-!
# The trace on `WN` and the trace on `VN`

Let `ξ` be supported on a determinant `m` prime to `N`, with property (B), let `s` be prime to `N`,
and let `ξ' = [sI] ξ`. With `A = VN ∩ ker(1 + S)` and `B = VN ∩ ker(1 + U + U²)`, so that
`WN = A ∩ B`, the element `ξ'` maps `A` into `B` and `B` into `A`, so
`tr(ξ' | WN) = tr(ξ' | A + B)` (Popa–Zagier, Prop. 3). For `w > 0`, `A + B = VN`; for `w = 0`,
`VN / (A + B)` is the line dual to `λ(Φ) = ∑ₓ Φ(x)(0)`, on which `ξ'` acts by `∑_M ξ(M)`. Hence
`tr(ξ' | WN) = tr(ξ' | VN) - [w = 0] ∑_M ξ(M)`.

## Main results

* `scal_A_to_B_trw`, `scal_B_to_A_trw`: an element with property (B) maps `A` into `B` and `B` into
  `A`.
* `trace_WN_eq_trw`: `tr(ξ' | WN) = tr(ξ' | VN) - [w = 0] ∑_M ξ(M)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- If `f` preserves `W`, then `restrictOp W f` is the restriction of `f` to `W`. -/
theorem restrictOp_eq_trw {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N)
    (h : ∀ x ∈ W, f x ∈ W) : restrictOp W f = f.restrict h := by
  unfold restrictOp
  exact dite_eq_left h

/-- Property (B) is preserved by left multiplication by `[sI]`. -/
theorem PropB.scal_trw (s : ℕ) {ξ : HeckeAlg} (h : PropB ξ) : PropB (hk (pScal s) * ξ) := by
  obtain ⟨⟨η1, h1⟩, ⟨η2, h2⟩⟩ := h
  refine ⟨⟨hk (pScal s) * η1, ?_⟩, ⟨hk (pScal s) * η2, ?_⟩⟩
  · have := PMEq.mul_left_trw (hk (pScal s)) h1
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matU + hk (matU * matU))] at this
    simpa only [mul_assoc] using this
  · have := PMEq.mul_left_trw (hk (pScal s)) h2
    rw [← mul_assoc, ← mul_assoc, hk_pScal_mul_comm_trw s (1 + hk matS)] at this
    simpa only [mul_assoc] using this

section

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- For `w` even, `ξ` supported on a determinant prime to `N` and `s` prime to `N`, `[sI] ξ` maps
`VN` into `VN`. -/
theorem scal_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ hΦ]
  exact algActN_mem_VN_trw N w hw m hm ξ hS _ (actN_pScal_mem_VN_trw N w hw s hs Φ hΦ)

/-- For `w` even, an element `ξ'` with property (B) that preserves `VN` maps `A = VN ∩ ker(1 + S)`
into `B = VN ∩ ker(1 + U + U²)`. -/
theorem scal_A_to_B_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Asp_trw N w) :
    algActN N w ξ' Φ ∈ Bsp_trw N w := by
  obtain ⟨η, hη⟩ := hB.2
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matS) Φ = 0 := hΦ.2
  rw [this, map_zero]

/-- For `w` even, an element `ξ'` with property (B) that preserves `VN` maps
`B = VN ∩ ker(1 + U + U²)` into `A = VN ∩ ker(1 + S)`. -/
theorem scal_B_to_A_trw (hw : Even w) {ξ' : HeckeAlg} (hB : PropB ξ')
    (hV : ∀ Φ ∈ VN N w, algActN N w ξ' Φ ∈ VN N w) (Φ : FunN N) (hΦ : Φ ∈ Bsp_trw N w) :
    algActN N w ξ' Φ ∈ Asp_trw N w := by
  obtain ⟨η, hη⟩ := hB.1
  refine ⟨hV Φ hΦ.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_mul N w _ _ Φ hΦ.1,
    algActN_pmEq N w hw hη Φ hΦ.1, algActN_mul N w _ _ Φ hΦ.1]
  have : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  rw [this, map_zero]

/-- `VN N w` is finite dimensional. -/
theorem finiteDimensional_VN_trw : FiniteDimensional ℂ (VN N w) := by
  haveI : ∀ _ : PVec N, Module.Finite ℂ (degreeLT ℂ (w + 1)) := fun _ =>
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (w + 1)).symm
  let φ : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
    LinearMap.pi fun v => LinearMap.codRestrict (degreeLT ℂ (w + 1))
      ((LinearMap.proj v).comp (VN N w).subtype) (fun Φ => (Φ.2 v).1)
  have hinj : Function.Injective φ := by
    intro Φ Ψ h
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v : ℂ[X])) h
  exact Module.Finite.of_injective φ hinj

/-- An element of `VN` that lies in `A + B` lies in the sum of the preimages of `A` and `B` in
`VN`. -/
theorem mem_sup_comap_trw (x : VN N w) (hx : (x : FunN N) ∈ Asp_trw N w ⊔ Bsp_trw N w) :
    x ∈ (Asp_trw N w).comap (VN N w).subtype ⊔ (Bsp_trw N w).comap (VN N w).subtype := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
  have : x = (⟨a, ha.1⟩ : VN N w) + ⟨b, hb.1⟩ := Subtype.ext hab.symm
  rw [this]
  exact Submodule.add_mem_sup (show (⟨a, ha.1⟩ : VN N w) ∈ _ from ha)
    (show (⟨b, hb.1⟩ : VN N w) ∈ _ from hb)

/-- For `w` even, `ξ` supported on a determinant `m` prime to `N` with property (B), and `s` prime
to `N`, `[sI] ξ` maps `WN` into `WN`. -/
theorem scal_mem_WN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) (Φ : FunN N) (hΦ : Φ ∈ WN N w) :
    algActN N w (hk (pScal s) * ξ) Φ ∈ WN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w hΦ)]
  refine algActN_mem_WN N w hw m hm ξ hS hB _ ?_
  have := algActN_pScal_mem_WN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this

/-- For `w` even, `ξ` supported on a determinant `m ≥ 1` prime to `N` with property (A), and `s`
prime to `N`, `[sI] ξ` maps `CN` into `CN`. -/
theorem scal_mem_CN_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) (Φ : FunN N)
    (hΦ : Φ ∈ CN N w) : algActN N w (hk (pScal s) * ξ) Φ ∈ CN N w := by
  rw [algActN_scal_mul_trw N w s ξ Φ (WN_le_VN_trw N w (CN_le_WN N w hw hΦ))]
  refine algActN_mem_CN N w hw m hm1 hm ξ hS hA _ ?_
  have := algActN_pScal_mem_CN N w hw s hs Φ hΦ
  rwa [algActN_hk] at this

/-- For `w` even, `ξ` supported on a determinant `m` prime to `N` with property (B), and `s` prime
to `N`: `tr([sI] ξ | WN) = tr([sI] ξ | VN) - [w = 0] ∑_M ξ(M)`. -/
theorem trace_WN_eq_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    LinearMap.trace ℂ (WN N w) (restrictOp (WN N w) (algActN N w (hk (pScal s) * ξ))) =
      LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w (hk (pScal s) * ξ))) -
        if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
  haveI := finiteDimensional_VN_trw N w
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hV : ∀ Φ ∈ VN N w, f Φ ∈ VN N w := scal_mem_VN_trw N w hw m hm s hs ξ hS
  have hW : ∀ Φ ∈ WN N w, f Φ ∈ WN N w := scal_mem_WN_trw N w hw m hm s hs ξ hS hB
  have hB' := PropB.scal_trw s hB
  rw [restrictOp_eq_trw _ f hV, restrictOp_eq_trw _ f hW]
  set fV := f.restrict hV with hfV
  let AV : Submodule ℂ (VN N w) := (Asp_trw N w).comap (VN N w).subtype
  let BV : Submodule ℂ (VN N w) := (Bsp_trw N w).comap (VN N w).subtype
  have hAB : ∀ x ∈ AV, fV x ∈ BV := fun x hx => scal_A_to_B_trw N w hw hB' hV x hx
  have hBA : ∀ x ∈ BV, fV x ∈ AV := fun x hx => scal_B_to_A_trw N w hw hB' hV x hx
  have hK : AV ⊔ BV ≤ (AV ⊔ BV).comap fV := sup_le
    (fun x hx => Submodule.mem_sup_right (hAB x hx))
    (fun x hx => Submodule.mem_sup_left (hBA x hx))
  have hC : ∀ x ∈ AV ⊓ BV, fV x ∈ AV ⊓ BV := fun x hx => ⟨hBA x hx.2, hAB x hx.1⟩
  have key := trace_eq_inf_add_quot_trw AV BV fV hAB hBA hK hC
  have heq : AV ⊓ BV = (WN N w).comap (VN N w).subtype := by
    ext x
    rw [WN_eq_inf_trw]
    rfl
  have hcomap : ∀ x ∈ (WN N w).comap (VN N w).subtype, fV x ∈ (WN N w).comap (VN N w).subtype :=
    fun x hx => hW x hx
  have step1 : LinearMap.trace ℂ (AV ⊓ BV : Submodule ℂ (VN N w)) (fV.restrict hC) =
      LinearMap.trace ℂ (WN N w) (f.restrict hW) := by
    rw [trace_restrict_congr_trw heq fV hC hcomap]
    exact trace_comap_eq_trw (WN_le_VN_trw N w) f hV hW
  rw [step1] at key
  have hq : LinearMap.trace ℂ (VN N w ⧸ (AV ⊔ BV)) ((AV ⊔ BV).mapQ (AV ⊔ BV) fV hK) =
      if w = 0 then (coeffSum_trw ξ : ℂ) else 0 := by
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      let lV : VN N 0 →ₗ[ℂ] ℂ := (lamN_trw N).comp (VN N 0).subtype
      have hsurj : Function.Surjective lV := by
        intro c
        refine ⟨⟨eL_trw N ![0, 1] (C (c / 2)),
          eL_mem_VN_trw N 0 _ (addOrderOf_zero_one_trw N) _
            (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))⟩, ?_⟩
        show lamN_trw N (eL_trw N ![0, 1] (C (c / 2))) = c
        rw [lamN_eL_trw]; simp; ring
      have hfl : ∀ x, lV (fV x) = (coeffSum_trw ξ : ℂ) * lV x := by
        intro x
        show lamN_trw N (f x) = _
        have e : lV x = lamN_trw N x.1 := rfl
        rw [e, hf, lamN_algActN_trw, coeffSum_mul_trw, coeffSum_hk_trw]
        push_cast
        ring
      have hKe : AV ⊔ BV = LinearMap.ker lV := by
        apply le_antisymm
        · exact sup_le (fun x hx => Asp_le_ker_lam_trw N hx) (fun x hx => Bsp_le_ker_lam_trw N hx)
        · intro x hx
          exact mem_sup_comap_trw N 0 x
            (ker_lam_le_sup_trw N ⟨x.2, hx⟩)
      exact trace_mapQ_of_functional_ker_trw lV hsurj fV _ hfl _ hKe hK
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      have htop : AV ⊔ BV = ⊤ := by
        rw [eq_top_iff]
        intro x _
        exact mem_sup_comap_trw N w x (VN_le_sup_of_pos_trw N w hw hw' x.2)
      haveI : Subsingleton (VN N w ⧸ (AV ⊔ BV)) :=
        Submodule.Quotient.subsingleton_iff.2 htop
      exact trace_of_subsingleton_trw _
  rw [hq] at key
  rw [key]
  ring

end

end RamanujanPeterssonGeneral
