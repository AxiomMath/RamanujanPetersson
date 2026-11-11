module

public import RamanujanPetersson.Nebentypus.ParityHeckeRelOp
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRel

/-!
# The Hecke relations on `VModParity`

For a prime `p ∤ N`, the operators induced on `VModParity N w` by the Popa–Zagier elements
`pzT (p^j)` satisfy the Hecke recursion `T̃_p T̃_{p^(m+1)} = T̃_{p^(m+2)} + p [pI] T̃_{p^m}`.
Hence, for `n ≥ 2`, `heckeSeq (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) p (w + 2) n` is
`opVParity N w (pzT pⁿ) - p · opVParity N w ([pI] pzT p^(n-2))`.

## Main results

* `algActN_eq_zero_of_one_sub_S_parity`: an element `ξ` of determinant `m` coprime to `N` with
  `(1 - S) ξ ∈ (1 - T) ℚ[M₂(ℤ)]` modulo `±1` kills `WNParity N w`.
* `opVParity_K`: the Hecke recursion above.
* `heckeSeq_opVParity`: the formula for `heckeSeq` above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable {N : ℕ} [NeZero N] {w : ℕ}

/-- Let `m ≥ 1` be coprime to `N` and `ξ` supported on matrices of determinant `m`. If
`(1 - S) ξ ≡ (1 - T) η` modulo `±1` for some `η`, then `algActN N w ξ` vanishes on
`WNParity N w`. -/
theorem algActN_eq_zero_of_one_sub_S_parity
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ η : HeckeAlg,
      PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) :
    ∀ Φ ∈ WNParity N w, algActN N w ξ Φ = 0 := by
  intro Φ hΦ
  obtain ⟨η1, η2, hη⟩ :=
    exists_mem_ideal m hm1 ξ hS h
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have hA : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have hB :
      algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 :=
    hΦ.2
  rw [algActN_pmEq_parity N w hη Φ hV,
    algActN_add, LinearMap.add_apply,
    algActN_mul_parity N w _ _ Φ hV,
    algActN_mul_parity N w _ _ Φ hV, hA, hB]
  simp

/-- For a prime `p ∤ N`, `pzT (p ^ j)` satisfies `PresParity N w`. -/
theorem presParity_pzT_pow (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (j : ℕ) :
    PresParity N w (pzT (p ^ j)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ j).Coprime N :=
    Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact
    ⟨algActN_mem_WNParity N w _ hc _
        (pzT_supported h1) (pzT_propB h1),
      algActN_mem_CNParity N w _ h1 hc _
        (pzT_supported h1) (pzT_propA h1)⟩

/-- For a prime `p ∤ N`, `hk (pScal p)` satisfies `PresParity N w`. -/
theorem presParity_pScal (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    PresParity N w (hk (pScal p)) := by
  have hc : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd
      (Fact.out : p.Prime)).2 hpN
  exact
    ⟨algActN_pScal_mem_WNParity N w p hc,
      algActN_pScal_mem_CNParity N w p hc⟩

/-- `pzT 1` acts as the identity on `WNParity N w`. -/
theorem pzT_one_act_parity :
    ∀ Φ ∈ WNParity N w, algActN N w (pzT 1) Φ = Φ := by
  intro Φ hΦ
  obtain ⟨a, ha⟩ :=
    (propA_iff _ _).1 (pzT_propA (le_refl 1))
  rw [heckeInfty_one] at ha
  have hS : SupportedDet 1 (pzT 1 - 1) := by
    refine supportedDet_sub_hr
      (pzT_supported (le_refl 1)) ?_
    have he : (1 : HeckeAlg) = hk 1 :=
      (map_one (MonoidAlgebra.of ℚ Mat2)).symm
    rw [he]
    exact supportedDet_hk (by simp)
  have hη : ∃ η : HeckeAlg,
      PMEq ((1 - hk matS) * (pzT 1 - 1))
        ((1 - hk matT) * η) := by
    refine ⟨a, ?_⟩
    refine PMEq.trans'
      (PMEq.of_eq
        (y := (1 - hk matS) * pzT 1 -
          (1 - hk matS)) (by noncomm_ring)) ?_
    refine PMEq.trans'
      (PMEq.sub' ha (PMEq.refl' (1 - hk matS)))
      (PMEq.of_eq ?_)
    noncomm_ring
  have hz :=
    algActN_eq_zero_of_one_sub_S_parity
      (N := N) (w := w) 1 le_rfl (Nat.coprime_one_left N)
      _ hS hη Φ hΦ
  rw [algActN_sub, LinearMap.sub_apply,
    algActN_one_parity N w Φ (WNParity_le_VNParity N w hΦ)]
      at hz
  exact sub_eq_zero.mp hz

/-- For a prime `p ∤ N`, `pzT (p^(m+1)) * pzT p - pzT (p^(m+2)) - p • (hk (pScal p) * pzT (p^m))`
kills `WNParity N w`. -/
theorem pzT_zeta_kill_parity (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (m : ℕ) :
    ∀ Φ ∈ WNParity N w,
      algActN N w
        (pzT (p ^ (m + 1)) * pzT p -
          pzT (p ^ (m + 2)) -
          (p : ℚ) •
            (hk (pScal p) * pzT (p ^ m))) Φ = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hS, hη⟩ := pzT_pow_zeta p m
  have hc : (p ^ (m + 2)).Coprime N :=
    Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact algActN_eq_zero_of_one_sub_S_parity
    (N := N) (w := w) _ (Nat.one_le_pow _ _ hp.pos)
    hc _ hS hη

/-- `opVParity N w (pzT (p ^ 0))` is the identity of `VModParity N w`. -/
theorem opVParity_pzT_one (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    opVParity N w (pzT (p ^ 0)) = LinearMap.id := by
  rw [pow_zero]
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  have h1 : PresParity N w (pzT 1) := by
    simpa using presParity_pzT_pow
      (N := N) (w := w) p hpN 0
  rw [opVParity_mk N w _ h1.1 h1.2]
  have he :
      (⟨algActN N w (pzT 1) Φ, h1.1 Φ Φ.2⟩ :
        WNParity N w) = Φ :=
    by
      apply Subtype.ext
      change algActN N w (pzT 1) (Φ : FunN N) = (Φ : FunN N)
      exact pzT_one_act_parity (N := N) (w := w) Φ Φ.2
  rw [he]
  rfl

/-- For a prime `p ∤ N`, `opVParity N w (hk (pScal p) * pzT (p ^ j))` is the product
`opVParity N w (hk (pScal p)) * opVParity N w (pzT (p ^ j))`, and the two factors commute. -/
theorem opVParity_hk_mul (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (j : ℕ) :
    opVParity N w (hk (pScal p) * pzT (p ^ j)) =
        opVParity N w (hk (pScal p)) *
          opVParity N w (pzT (p ^ j)) ∧
      opVParity N w (hk (pScal p)) *
          opVParity N w (pzT (p ^ j)) =
        opVParity N w (pzT (p ^ j)) *
          opVParity N w (hk (pScal p)) := by
  have h1 := presParity_pScal (N := N) (w := w) p hpN
  have h2 := presParity_pzT_pow (N := N) (w := w) p hpN j
  have e1 := opVParity_mul h2 h1
  have e2 := opVParity_mul h1 h2
  rw [← Module.End.mul_eq_comp] at e1 e2
  rw [hk_pScal_comm] at e2
  exact ⟨by rw [hk_pScal_comm]; exact e1,
    e1.symm.trans e2⟩

/-- For a prime `p ∤ N`, `opVParity N w (pzT p) * opVParity N w (pzT (p ^ (m + 1)))` equals
`opVParity N w (pzT (p ^ (m + 2))) + p • opVParity N w (hk (pScal p) * pzT (p ^ m))`. -/
theorem opVParity_K (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (m : ℕ) :
    opVParity N w (pzT p) *
        opVParity N w (pzT (p ^ (m + 1))) =
      opVParity N w (pzT (p ^ (m + 2))) +
        (p : ℂ) •
          opVParity N w
            (hk (pScal p) * pzT (p ^ m)) := by
  have hA :=
    presParity_pzT_pow (N := N) (w := w) p hpN (m + 1)
  have hB : PresParity N w (pzT p) := by
    simpa using
      presParity_pzT_pow (N := N) (w := w) p hpN 1
  have hC :=
    presParity_pzT_pow (N := N) (w := w) p hpN (m + 2)
  have hD :=
    (presParity_pScal (N := N) (w := w) p hpN).mul
      (presParity_pzT_pow p hpN m)
  have hAB := hA.mul hB
  have hz := opVParity_eq_zero_of_kill
    ((hAB.sub hC).sub (hD.smul (p : ℚ)))
    (pzT_zeta_kill_parity p hpN m)
  rw [opVParity_sub (hAB.sub hC) (hD.smul (p : ℚ)),
    opVParity_sub hAB hC,
    opVParity_smul (p : ℚ) hD,
    opVParity_mul hA hB, Rat.cast_natCast,
    sub_sub, sub_eq_zero] at hz
  rw [Module.End.mul_eq_comp]
  exact hz

/-- For a prime `p ∤ N` and `n ≥ 2`,
`heckeSeq (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) p (w + 2) n` is
`opVParity N w (pzT (p ^ n)) - p • opVParity N w (hk (pScal p) * pzT (p ^ (n - 2)))`. -/
theorem heckeSeq_opVParity (N : ℕ) [NeZero N]
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opVParity N w (pzT p))
        (opVParity N w (Dalg p w)) p
        ((w : ℤ) + 2) n =
      opVParity N w (pzT (p ^ n)) -
        (p : ℂ) • opVParity N w
          (hk (pScal p) * pzT (p ^ (n - 2))) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 :=
    ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set q : ℕ → Module.End ℂ (VModParity N w) :=
    fun j => opVParity N w (pzT (p ^ j)) with hq
  set c : Module.End ℂ (VModParity N w) :=
    opVParity N w (hk (pScal p)) with hc
  have hD :
      opVParity N w (Dalg p w) =
        (((p : ℂ) ^ w)⁻¹) • c := by
    have hs := opVParity_smul
      (((p : ℚ) ^ w)⁻¹)
      (presParity_pScal (N := N) (w := w) p hpN)
    rw [Dalg, hs]
    push_cast
    rfl
  have hX : ∀ j,
      opVParity N w
          (hk (pScal p) * pzT (p ^ j)) =
        c * q j :=
    fun j => (opVParity_hk_mul p hpN j).1
  have hcomm : ∀ j, q j * c = c * q j :=
    fun j => ((opVParity_hk_mul p hpN j).2).symm
  have hq1 : opVParity N w (pzT p) = q 1 := by
    simp only [hq, pow_one]
  have hK : ∀ j,
      q 1 * q (j + 1) =
        q (j + 2) + (p : ℂ) • (c * q j) := by
    intro j
    have he := opVParity_K
      (N := N) (w := w) p hpN j
    rw [hX j, hq1] at he
    exact he
  have hk1 :
      ((p : ℂ) ^ (((w : ℤ) + 2) - 1)) *
          ((p : ℂ) ^ w)⁻¹ = p := by
    have he :
        ((w : ℤ) + 2) - 1 =
          ((w + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, zpow_natCast, pow_succ]
    field_simp
  have Hrec : ∀ j,
      heckeSeq (opVParity N w (pzT p))
          (opVParity N w (Dalg p w)) p
          ((w : ℤ) + 2) (j + 2) =
        q 1 *
            heckeSeq (opVParity N w (pzT p))
              (opVParity N w (Dalg p w)) p
              ((w : ℤ) + 2) (j + 1) -
          (p : ℂ) •
            (c *
              heckeSeq (opVParity N w (pzT p))
                (opVParity N w (Dalg p w)) p
                ((w : ℤ) + 2) j) := by
    intro j
    rw [heckeSeq, hD, hq1,
      LinearMap.smul_comp, smul_smul, hk1]
    rfl
  have key := heckeRec_abstract
    (A := Module.End ℂ (VModParity N w))
    (p : ℂ) q c
    (heckeSeq (opVParity N w (pzT p))
      (opVParity N w (Dalg p w)) p
      ((w : ℤ) + 2))
    (opVParity_pzT_one p hpN) (hcomm 1) hK
    (by simp [heckeSeq]; rfl)
    (by simp [heckeSeq, hq1]) Hrec j
  rw [key, hX]

end RamanujanPeterssonNebentypus
