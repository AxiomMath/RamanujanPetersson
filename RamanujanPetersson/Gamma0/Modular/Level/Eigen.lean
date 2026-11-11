module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.TInv
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.SPoly
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Hecke
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Diamond
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Inject
public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve
public import RamanujanPetersson.Modular.ES.PZElement
public import RamanujanPetersson.Gamma0.Modular.Level.EigenMain

/-!
# Hecke eigenforms give eigenvectors in `VMod`

Let `N ≥ 5`, let `w` be even, let `p ∤ N` be prime, and let `f ≠ 0` be a cusp form of weight
`w + 2` on `Γ₀(N)` that is an eigenform of `T_p` with eigenvalue `c`. Let `F = eichFam N w f` be
the family of Eichler integrals of the cusp forms `f ∣[w + 2] liftSL N x`, and let
`Φ_f = An4.Pfam N w f hw` be the family with `Φ_f(x) = F(x) - (F|S)(x)` on the upper half-plane for
primitive `x`, where `F|S = actF N w matS F`, and `Φ_f(x) = 0` otherwise. The class of `Φ_f` in
`VMod N w = WN N w / CN N w` is nonzero, is an eigenvector with eigenvalue `c` of the operator
`opV N w (pzT p)` of the Popa–Zagier element `T̃_p`, and is fixed by `opV N w (Dalg p w)`, the
diamond operator `⟨p⟩`.

## Main results

* `An4.opV_mk`: if `algActN N w ξ` preserves `WN N w` and `CN N w`, then `opV N w ξ` maps the class
  of `Φ` to the class of `algActN N w ξ Φ`.
* `exists_eigen_opV`: there is `v ≠ 0` in `VMod N w` with `opV N w (pzT p) v = c • v` and
  `opV N w (Dalg p w) v = v`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup

namespace An4

/-- If `algActN N w ξ` preserves `WN N w` and `CN N w`, then `opV N w ξ` maps the class of
`Φ ∈ WN N w` in `VMod N w` to the class of `algActN N w ξ Φ`. -/
theorem opV_mk (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w)
    (hC : ∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w) (Φ : WN N w) :
    opV N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk (⟨algActN N w ξ Φ, hW Φ Φ.2⟩ : WN N w) := by
  have hres : restrictOp (WN N w) (algActN N w ξ) = (algActN N w ξ).restrict hW := by
    unfold restrictOp; rw [dite_eq_left hW]
  have h : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) := by
    intro Φ' hΦ'
    rw [Submodule.mem_comap, hres]
    exact hC _ hΦ'
  unfold opV
  rw [dite_eq_left h, Submodule.mapQ_apply, hres]
  rfl

end An4

/-- Let `N ≥ 5`, `w` even, `p ∤ N` prime, and `f ≠ 0` a cusp form of weight `w + 2` on `Γ₀(N)` with
`IsHeckeEigenformAt f p c`. Then some nonzero `v : VMod N w` satisfies `opV N w (pzT p) v = c • v`
and `opV N w (Dalg p w) v = v`. -/
theorem exists_eigen_opV (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ) (hf : f ≠ 0)
    (he : IsHeckeEigenformAt f p c) :
    ∃ v : VMod N w, v ≠ 0 ∧ opV N w (pzT p) v = c • v ∧ opV N w (Dalg p w) v = v := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpN
  let Φ : WN N w := ⟨An4.Pfam N w f hw, An4.Pfam_mem_WN N w f hw⟩
  refine ⟨Submodule.Quotient.mk Φ, ?_, ?_, ?_⟩
  · intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨Q, hQ, hQe⟩ := h
    refine eichFam_not_coboundary N hN w hw f hf Q hQ fun x hx z hz => ?_
    rw [An4.Pfam_spec N w f hw x hx z hz]
    have : algActN N w (hk matS - 1) Q = An4.Pfam N w f hw := hQe
    rw [this]
  · have hpz : pzT p = pzElem p hp1 := dite_eq_left hp1
    have hS := pzElem_supported p hp1
    have hA := pzElem_propA p hp1
    have hB := pzElem_propB p hp1
    rw [hpz, An4.opV_mk N w _ (algActN_mem_WN N w hw p hcop _ hS hB)
      (algActN_mem_CN N w hw p hp1 hcop _ hS hA), ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (An4.Pfam_eigen N w f hN hw p hpN c he _ hS hA)
  · have hW : ∀ Ψ ∈ WN N w, algActN N w (Dalg p w) Ψ ∈ WN N w := by
      intro Ψ hΨ
      rw [Dalg, algActN_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (algActN_pScal_mem_WN N w hw p hcop Ψ hΨ)
    have hC : ∀ Ψ ∈ CN N w, algActN N w (Dalg p w) Ψ ∈ CN N w := by
      intro Ψ hΨ
      rw [Dalg, algActN_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (algActN_pScal_mem_CN N w hw p hcop Ψ hΨ)
    rw [An4.opV_mk N w _ hW hC]
    congr 1
    refine Subtype.ext ?_
    show algActN N w (Dalg p w) (An4.Pfam N w f hw) = An4.Pfam N w f hw
    rw [Dalg, algActN_smul, LinearMap.smul_apply, An4.Pfam_diamond N w f hw p hpN, smul_smul]
    have : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    rw [inv_mul_cancel₀ (pow_ne_zero _ this), one_smul]

end RamanujanPeterssonGeneral
