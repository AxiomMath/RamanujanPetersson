module

public import RamanujanPetersson.Nebentypus.EichlerGamma1HeckeWeighted
public import RamanujanPetersson.Nebentypus.EichlerGamma1Inject
public import RamanujanPetersson.Nebentypus.ParityPreserve
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRel
public import RamanujanPetersson.Modular.ES.PZElement

/-!
# The period-symbol eigenvector attached to a cusp form with nebentypus

Let `N ≥ 5`, let `p ∤ N` be prime, and let `f` be a nonzero cusp form of weight `w + 2` for `Γ₁(N)`
with nebentypus `χ`, `χ(-1) = (-1)^w`, which is a `T_p`-eigenform with eigenvalue `c`. The class of
its period polynomial `Pfam₁ w f` in the quotient `VModParity N w` is nonzero, the Hecke operator
`pzT p` acts on it by `χ(p)⁻¹ c`, and the normalized scalar-matrix operator `Dalg p w` acts on it
by `χ(p)⁻¹`.

## Main results

* `exists_eigen_opVParity`: the simultaneous eigenvector in `VModParity N w`.
* `commute_opVParity`: the operators of `pzT p` and `Dalg p w` on `VModParity N w` commute.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4

private theorem posDet_oneSubS_gamma1_eigen : PosDet (1 - hk matS) :=
  PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))

/-- Let `N ≥ 5`, `χ(-1) = centralScalar w`, and let `f` be a `T_p`-eigenform with eigenvalue `c`
for a prime `p ∤ N`. Every `ξ` supported on determinant `p` with property (A) acts on the period
polynomial `Pfam₁ w f` by `χ(p)⁻¹ c`. -/
theorem Pfam₁_eigen {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (hN : 5 ≤ N) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAtχ f p c)
    (ξ : HeckeAlg) (hS : SupportedDet p ξ) (hA : PropA p ξ) :
    algActN N w ξ (Pfam₁ w f) =
      ((χ p)⁻¹ * c) • Pfam₁ w f := by
  obtain ⟨η, hη⟩ := hA
  have hξ : PosDet ξ := PosDet.of_supportedDet
    (Fact.out : p.Prime).one_lt.le hS
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam₁_algActN w f ξ hξ y z hz]
  have step : algActF N w ((1 - hk matS) * ξ) (Fm₁ f) y z =
      algActF N w (heckeInfty p * (1 - hk matS)) (Fm₁ f) y z := by
    have h1 := algActF_pmEq_of_centralParity N w hη (Fm₁ f)
      (Fm₁_centralParity f hχ) y z
    rw [algActF_sub,
      algActF_one_sub_T_mul N w η _ (Fm₁_T f) (Fm₁_zero f)] at h1
    linear_combination h1
  rw [step, algActF_mul N w _ _ _ y z
    (posDet_oneSubS_gamma1_eigen.jj hz)]
  have hs : algActF N w (1 - hk matS)
      (algActF N w (heckeInfty p) (Fm₁ f)) y z =
      algActF N w (1 - hk matS)
        (fun x t => ((χ p)⁻¹ * c) * Fm₁ f x t) y z :=
    algActF_congr N w _ _ _ y z
      (fun M hM x => Fm₁_hecke f hN p hpN c he x _)
  rw [hs, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f y z hz]

/-- `χ((p mod N)⁻¹) = χ(p)⁻¹` for `p` coprime to `N`. -/
theorem chi_unitOfCoprime_inv {N p : ℕ} (χ : DirichletCharacter ℂ N)
    (hcop : p.Coprime N) :
    χ (((ZMod.unitOfCoprime p hcop)⁻¹ : (ZMod N)ˣ) : ZMod N) =
      (χ p)⁻¹ := by
  simp [Units.val_inv_eq_inv_val, ZMod.coe_unitOfCoprime, map_inv₀]

/-- For a prime `p ∤ N`, the scalar matrix `pI` acts on the period polynomial `Pfam₁ w f` by
`p^w χ(p)⁻¹`; after the normalization `Dalg p w = p^(-w) [pI]` the eigenvalue is `χ(p)⁻¹`. -/
theorem Pfam₁_diamond {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    algActN N w (hk (pScal p)) (Pfam₁ w f) =
      ((p : ℂ) ^ w * (χ p)⁻¹) • Pfam₁ w f := by
  have hξ : PosDet (hk (pScal p)) :=
    PosDet.hk (by
      rw [det_pScal]
      have := (Fact.out : p.Prime).pos
      positivity)
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  refine funN_ext_upper (fun y z hz => ?_)
  rw [Pfam₁_algActN w f _ hξ y z hz]
  have e : (1 - hk matS) * hk (pScal p) =
      hk (pScal p) * (1 - hk matS) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, pScal_commute]
  rw [e, algActF_mul N w _ _ _ y z
    (posDet_oneSubS_gamma1_eigen.jj hz)]
  let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹
  have hu : χ (u : ZMod N) = (χ p)⁻¹ := by
    exact chi_unitOfCoprime_inv χ hcop
  have hs : algActF N w (1 - hk matS)
      (algActF N w (hk (pScal p)) (Fm₁ f)) y z =
      algActF N w (1 - hk matS)
        (fun x t => ((p : ℂ) ^ w * (χ p)⁻¹) * Fm₁ f x t) y z :=
    algActF_congr N w _ _ _ y z (fun M hM x => by
      rw [algActF_hk, Fm₁_pScal p hpN f x]
      rw [hu])
  rw [hs, algActF_const_smul, Pi.smul_apply, eval_smul, smul_eq_mul,
    Pfam₁_eq_alg w f y z hz]

/-- If `algActN N w ξ` preserves `WNParity N w` and `CNParity N w`, then `opVParity N w ξ` maps the
class of `Φ` to the class of `algActN N w ξ Φ`. -/
theorem opVParity_mk (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w)
    (hC : ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w)
    (Φ : WNParity N w) :
    opVParity N w ξ (Submodule.Quotient.mk Φ) =
      Submodule.Quotient.mk
        (⟨algActN N w ξ Φ, hW Φ Φ.2⟩ : WNParity N w) := by
  have hres : restrictOp (WNParity N w) (algActN N w ξ) =
      (algActN N w ξ).restrict hW := by
    unfold restrictOp
    rw [dite_eq_left hW]
  have hle : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) (algActN N w ξ)) := by
    intro Φ' hΦ'
    rw [Submodule.mem_comap, hres]
    exact hC _ hΦ'
  unfold opVParity
  rw [dite_eq_left hle, Submodule.mapQ_apply, hres]
  rfl

private theorem opVParity_smul (N : ℕ) [NeZero N] (w : ℕ)
    (r : ℚ) (ξ : HeckeAlg)
    (hW : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w)
    (hC : ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w) :
    opVParity N w (r • ξ) = (r : ℂ) • opVParity N w ξ := by
  have hWr : ∀ Φ ∈ WNParity N w,
      algActN N w (r • ξ) Φ ∈ WNParity N w := by
    intro Φ hΦ
    rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hW Φ hΦ)
  have hCr : ∀ Φ ∈ CNParity N w,
      algActN N w (r • ξ) Φ ∈ CNParity N w := by
    intro Φ hΦ
    rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hC Φ hΦ)
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ hWr hCr, LinearMap.smul_apply,
    opVParity_mk N w ξ hW hC, ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])

/-- For a prime `p ∤ N`, the operators of `pzT p` and of `Dalg p w` on `VModParity N w` commute. -/
theorem commute_opVParity (N : ℕ) [NeZero N] (w : ℕ)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Commute (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  have hS := pzT_supported hp1
  have hA := pzT_propA hp1
  have hB := pzT_propB hp1
  have hWp := algActN_mem_WNParity N w p hcop (pzT p) hS hB
  have hCp := algActN_mem_CNParity N w p hp1 hcop (pzT p) hS hA
  have hWs := algActN_pScal_mem_WNParity N w p hcop
  have hCs := algActN_pScal_mem_CNParity N w p hcop
  have hraw : Commute (opVParity N w (pzT p))
      (opVParity N w (hk (pScal p))) := by
    rw [commute_iff_eq]
    change (opVParity N w (pzT p)).comp
        (opVParity N w (hk (pScal p))) =
      (opVParity N w (hk (pScal p))).comp
        (opVParity N w (pzT p))
    refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      opVParity_mk N w _ hWs hCs, opVParity_mk N w _ hWp hCp,
      opVParity_mk N w _ hWp hCp, opVParity_mk N w _ hWs hCs]
    congr 1
    exact Subtype.ext
      (algActN_comm_pScal_parity N w p (pzT p) Φ Φ.2.1.1).symm
  have hD : opVParity N w (Dalg p w) =
      (((p : ℂ) ^ w)⁻¹) • opVParity N w (hk (pScal p)) := by
    have hs := opVParity_smul N w (((p : ℚ) ^ w)⁻¹)
      (hk (pScal p)) hWs hCs
    rw [Dalg, hs]
    push_cast
    rfl
  rw [hD]
  exact hraw.smul_right _

/-- Let `N ≥ 5`, `p ∤ N` prime, and `f` a nonzero cusp form with nebentypus `χ`,
`χ(-1) = centralScalar w`, which is a `T_p`-eigenform with eigenvalue `c`. Then some nonzero
`v ∈ VModParity N w` satisfies `pzT p · v = χ(p)⁻¹ c v` and `Dalg p w · v = χ(p)⁻¹ v`. -/
theorem exists_eigen_opVParity (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) {χ : DirichletCharacter ℂ N}
    (hχ : χ (-1) = centralScalar w)
    (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ) (c : ℂ)
    (hf : f.toCuspForm ≠ 0) (he : IsHeckeEigenformAtχ f p c) :
    ∃ v : VModParity N w, v ≠ 0 ∧
      opVParity N w (pzT p) v = ((χ p)⁻¹ * c) • v ∧
      opVParity N w (Dalg p w) v = (χ p)⁻¹ • v := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcop : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  let Φ : WNParity N w := ⟨Pfam₁ w f, Pfam₁_mem_WNParity w f hχ⟩
  refine ⟨Submodule.Quotient.mk Φ, ?_, ?_, ?_⟩
  · intro hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact Pfam₁_not_mem_CNParity N hN w f hf hz
  · have hS := pzT_supported hp1
    have hA := pzT_propA hp1
    have hB := pzT_propB hp1
    rw [opVParity_mk N w _
      (algActN_mem_WNParity N w p hcop _ hS hB)
      (algActN_mem_CNParity N w p hp1 hcop _ hS hA),
      ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (Pfam₁_eigen f hχ hN p hpN c he _ hS hA)
  · have hW := algActN_pScal_mem_WNParity N w p hcop
    have hC := algActN_pScal_mem_CNParity N w p hcop
    have hD : opVParity N w (Dalg p w) =
        (((p : ℂ) ^ w)⁻¹) • opVParity N w (hk (pScal p)) := by
      have hs := opVParity_smul N w (((p : ℚ) ^ w)⁻¹)
        (hk (pScal p)) hW hC
      rw [Dalg, hs]
      push_cast
      rfl
    rw [hD, LinearMap.smul_apply, opVParity_mk N w _ hW hC,
      ← Submodule.Quotient.mk_smul]
    congr 1
    refine Subtype.ext ?_
    change (((p : ℂ) ^ w)⁻¹) •
        algActN N w (hk (pScal p)) (Pfam₁ w f) =
      (χ p)⁻¹ • Pfam₁ w f
    rw [Pfam₁_diamond f hχ p hpN, smul_smul]
    have hp0 : (p : ℂ) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]

end RamanujanPeterssonNebentypus
