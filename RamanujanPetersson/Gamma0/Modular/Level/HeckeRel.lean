module

public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve
public import RamanujanPetersson.Gamma0.Modular.Level.Acyclic
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty
public import RamanujanPetersson.Modular.ES.PZElement
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRelAlg
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRelOp
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRelRec

/-!
# Hecke relations on `VMod`

For `w` even and a prime `p ∤ N`, on `VMod N w` the operator
`heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` equals
`opV(T̃_{pⁿ}) - p · opV([pI] T̃_{p^(n-2)})` for `n ≥ 2`, and `opV N w (pzT p)` commutes with
`opV N w (Dalg p w)`. On `WN`, `T̃_{p^(m+1)} T̃_p = T̃_{p^(m+2)} + p [pI] T̃_{p^m}` and `T̃_1` acts
as the identity; moreover `p^(k-1) ⟨p⟩ = p^(w+1) p^(-w) [pI] = p [pI]` with `k = w + 2`, and `[pI]`
is central.

## Main results

* `heckeSeq_opV`: the formula for `heckeSeq` on `VMod N w`.
* `commute_opV`: `opV N w (pzT p)` and `opV N w (Dalg p w)` commute.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section aux

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- For `w` even and a prime `p ∤ N`, `T̃_{p^j}` preserves `WN` and `CN`. -/
theorem pres_pzT_pow (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    Pres N w (pzT (p ^ j)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ j).Coprime N := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact ⟨algActN_mem_WN N w hw _ hc _ (pzT_supported h1) (pzT_propB h1),
    algActN_mem_CN N w hw _ h1 hc _ (pzT_supported h1) (pzT_propA h1)⟩

/-- For `w` even and a prime `p ∤ N`, `[pI]` preserves `WN` and `CN`. -/
theorem pres_pScal (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    Pres N w (hk (pScal p)) := by
  have hc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hpN
  exact ⟨algActN_pScal_mem_WN N w hw p hc, algActN_pScal_mem_CN N w hw p hc⟩

/-- If `det M = n`, then `[M]` is supported on determinant `n`. -/
theorem supportedDet_hk {M : Mat2} {n : ℕ} (h : M.det = n) : SupportedDet n (hk M) := by
  intro A hA
  have : A = M := by
    simpa [hk, MonoidAlgebra.of_apply, Finsupp.mem_support_iff, MonoidAlgebra.single_apply,
      Finsupp.single_apply] using hA
  rw [this]; exact h

/-- For `w` even, `T̃_1` acts as the identity on `WN`. -/
theorem pzT_one_act (hw : Even w) : ∀ Φ ∈ WN N w, algActN N w (pzT 1) Φ = Φ := by
  intro Φ hΦ
  have h1 : (1 : ℕ) ≥ 1 := le_rfl
  obtain ⟨a, ha⟩ := (propA_iff _ _).1 (pzT_propA (le_refl 1))
  rw [heckeInfty_one] at ha
  have hS : SupportedDet 1 (pzT 1 - 1) := by
    refine supportedDet_sub_hr (pzT_supported (le_refl 1)) ?_
    have : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
    rw [this]; exact supportedDet_hk (by simp)
  have hη : ∃ η : HeckeAlg, PMEq ((1 - hk matS) * (pzT 1 - 1)) ((1 - hk matT) * η) := by
    refine ⟨a, ?_⟩
    refine PMEq.trans' (PMEq.of_eq (y := (1 - hk matS) * pzT 1 - (1 - hk matS)) (by noncomm_ring)) ?_
    have := PMEq.sub' ha (PMEq.refl' (1 * (1 - hk matS)))
    refine PMEq.trans' (PMEq.sub' ha (PMEq.refl' (1 - hk matS))) (PMEq.of_eq ?_)
    noncomm_ring
  have := algActN_eq_zero_of_one_sub_S N w hw 1 le_rfl (Nat.coprime_one_left N) _ hS hη Φ hΦ
  rw [algActN_sub, LinearMap.sub_apply, algActN_one N w Φ (WN_le_VN N w hΦ)] at this
  exact sub_eq_zero.1 this

/-- For `w` even and a prime `p ∤ N`, `T̃_{p^(m+1)} T̃_p - T̃_{p^(m+2)} - p [pI] T̃_{p^m}` acts as
`0` on `WN`. -/
theorem pzT_zeta_kill (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    ∀ Φ ∈ WN N w, algActN N w (pzT (p ^ (m + 1)) * pzT p - pzT (p ^ (m + 2)) -
      (p : ℚ) • (hk (pScal p) * pzT (p ^ m))) Φ = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hS, hη⟩ := pzT_pow_zeta p m
  have hc : (p ^ (m + 2)).Coprime N :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact algActN_eq_zero_of_one_sub_S N w hw _ (Nat.one_le_pow _ _ hp.pos) hc _ hS hη

end aux

section main

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- For `w` even and a prime `p ∤ N`, `opV N w (pzT (p ^ 0))` is the identity. -/
theorem opV_pzT_one (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    opV N w (pzT (p ^ 0)) = LinearMap.id := by
  rw [pow_zero]
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on _ x fun Φ => ?_
  have h1 : Pres N w (pzT 1) := by simpa using pres_pzT_pow hw p hpN 0
  rw [opV_mk hw h1]
  have : (⟨algActN N w (pzT 1) Φ, h1.1 Φ Φ.2⟩ : WN N w) = Φ := Subtype.ext (pzT_one_act (N := N) hw Φ Φ.2)
  rw [this]; rfl

/-- For `w` even and a prime `p ∤ N`: `opV([pI] T̃_{p^j}) = opV([pI]) opV(T̃_{p^j})`, and
`opV([pI])` commutes with `opV(T̃_{p^j})`. -/
theorem opV_hk_mul (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (j : ℕ) :
    opV N w (hk (pScal p) * pzT (p ^ j)) = opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) ∧
    opV N w (hk (pScal p)) * opV N w (pzT (p ^ j)) =
      opV N w (pzT (p ^ j)) * opV N w (hk (pScal p)) := by
  have h1 := pres_pScal (N := N) (w := w) hw p hpN
  have h2 := pres_pzT_pow (N := N) hw p hpN j
  have e1 := opV_mul hw h2 h1
  have e2 := opV_mul hw h1 h2
  rw [← Module.End.mul_eq_comp] at e1 e2
  rw [hk_pScal_comm] at e2
  exact ⟨by rw [hk_pScal_comm]; exact e1, e1.symm.trans e2⟩

/-- For `w` even and a prime `p ∤ N`:
`opV(T̃_p) opV(T̃_{p^(m+1)}) = opV(T̃_{p^(m+2)}) + p · opV([pI] T̃_{p^m})`. -/
theorem opV_K (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (m : ℕ) :
    opV N w (pzT p) * opV N w (pzT (p ^ (m + 1))) =
      opV N w (pzT (p ^ (m + 2))) + (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ m)) := by
  have hA := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 1)
  have hB : Pres N w (pzT p) := by simpa using pres_pzT_pow (N := N) (w := w) hw p hpN 1
  have hC := pres_pzT_pow (N := N) (w := w) hw p hpN (m + 2)
  have hD := (pres_pScal (N := N) (w := w) hw p hpN).mul hw (pres_pzT_pow hw p hpN m)
  have hAB := hA.mul hw hB
  have hz := opV_eq_zero_of_kill hw ((hAB.sub hC).sub (hD.smul (p : ℚ))) (pzT_zeta_kill hw p hpN m)
  rw [opV_sub hw (hAB.sub hC) (hD.smul (p : ℚ)), opV_sub hw hAB hC, opV_smul hw _ hD,
    opV_mul hw hA hB, Rat.cast_natCast, sub_sub, sub_eq_zero] at hz
  rw [Module.End.mul_eq_comp]; exact hz

/-- For `w` even, a prime `p ∤ N` and `n ≥ 2`,
`heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` equals
`opV(T̃_{pⁿ}) - p · opV([pI] T̃_{p^(n-2)})`. -/
theorem heckeSeq_eq (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set q : ℕ → Module.End ℂ (VMod N w) := fun j => opV N w (pzT (p ^ j)) with hq
  set c : Module.End ℂ (VMod N w) := opV N w (hk (pScal p)) with hc
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • c := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  have hX : ∀ j, opV N w (hk (pScal p) * pzT (p ^ j)) = c * q j := fun j =>
    (opV_hk_mul hw p hpN j).1
  have hcomm : ∀ j, q j * c = c * q j := fun j => ((opV_hk_mul hw p hpN j).2).symm
  have hq1 : opV N w (pzT p) = q 1 := by simp only [hq, pow_one]
  have hK : ∀ j, q 1 * q (j + 1) = q (j + 2) + (p : ℂ) • (c * q j) := by
    intro j
    have := opV_K hw p hpN j
    rw [hX j, hq1] at this
    exact this
  have hk1 : ((p : ℂ) ^ (((w : ℤ) + 2) - 1)) * ((p : ℂ) ^ w)⁻¹ = p := by
    have : ((w : ℤ) + 2) - 1 = ((w + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, pow_succ]
    field_simp
  have Hrec : ∀ j, heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 2) =
      q 1 * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) (j + 1) -
        (p : ℂ) • (c * heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) j) := by
    intro j
    rw [heckeSeq, hD, hq1, LinearMap.smul_comp, smul_smul, hk1]
    rfl
  have key := heckeRec_abstract (A := Module.End ℂ (VMod N w)) (p : ℂ) q c
    (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2))
    (opV_pzT_one hw p hpN) (hcomm 1) hK
    (by simp [heckeSeq]; rfl) (by simp [heckeSeq, hq1]) Hrec j
  rw [key, hX]

end main

/-- For `w` even, a prime `p ∤ N` and `n ≥ 2`, on `VMod N w` the operator
`heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` equals
`opV(T̃_{pⁿ}) - p · opV([pI] T̃_{p^(n-2)})`. -/
theorem heckeSeq_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n =
      opV N w (pzT (p ^ n)) - (p : ℂ) • opV N w (hk (pScal p) * pzT (p ^ (n - 2))) :=
  heckeSeq_eq hw p hpN n hn

/-- For `w` even and a prime `p ∤ N`, `opV N w (pzT p)` commutes with `opV N w (Dalg p w)`. -/
theorem commute_opV (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) : Commute (opV N w (pzT p)) (opV N w (Dalg p w)) := by
  have h := (opV_hk_mul hw p hpN 1).2
  have hD : opV N w (Dalg p w) = (((p : ℂ) ^ w)⁻¹) • opV N w (hk (pScal p)) := by
    have := opV_smul hw (((p : ℚ) ^ w)⁻¹) (pres_pScal (N := N) (w := w) hw p hpN)
    rw [Dalg, this]; push_cast; rfl
  rw [hD]
  refine Commute.smul_right ?_ _
  rw [pow_one] at h
  exact h.symm

end RamanujanPeterssonGeneral
