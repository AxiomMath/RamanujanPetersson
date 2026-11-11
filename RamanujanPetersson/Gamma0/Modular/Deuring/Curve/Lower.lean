module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Exists
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Forms
public import RamanujanPetersson.Modular.Deuring.Lower.Ordinary
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge

/-!
# The per-order lower bound for Weierstrass equations

Let `q = pⁿ`, `t` prime to `p` with `t² < 4q`, `f > 0` with `f² ∣ 4q - t²`, and `N = (4q - t²)/f²`.
There is an ordinary curve of trace `t` whose endomorphism ring has index `f` over `ℤ[π]`, and
there are `h = #Pic(O) = primFormCount N` pairwise non-isomorphic curves `W_i` with the same trace
and index. Their orbits in `F⁵` under the variable changes are disjoint, of size
`(q - 1) q³ / #Aut(W_i)` with `#Aut(W_i) = unitCount N`, and they lie inside the set counted by
`ellCount t f`. Hence `ellCount t f ≥ (q - 1) q³ h / unitCount N = (q - 1) q³ H'(N)/2`, where
`H' = hurwitzPrim`.

## Main results

* `ellCount_ge`: `(q - 1) q³ H'((4q - t²)/f²) / 2 ≤ ellCount t f`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset WeierstrassCurve

/-- The set of equations isomorphic to `W`. -/
private noncomputable def orbitSetW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) : Finset (Fin 5 → F) := by
  classical
  exact {a | ∃ C : VariableChange F, C • W = weierstrassOfCoeffs a}

private theorem mem_orbitSetW {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) (a : Fin 5 → F) :
    a ∈ orbitSetW W ↔ ∃ C : VariableChange F, C • W = weierstrassOfCoeffs a := by
  classical
  simp [orbitSetW]

/-- For `n ≥ 1`, `p ∤ t` with `t² < 4pⁿ`, and `f > 0` with `f² ∣ 4pⁿ - t²`, the number
`ellCount (GaloisField p n) t f` is at least
`variableChangeCard (p ^ n) * hurwitzPrim ((4pⁿ - t²) / f²) / 2`. -/
theorem ellCount_ge (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t)
    (ht : t ^ 2 < 4 * (p : ℤ) ^ n) (f : ℕ) (hf : 0 < f)
    (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    (variableChangeCard (p ^ n) : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) / 2 ≤
      ellCount (GaloisField p n) t f := by
  set N : ℤ := (4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2 with hNdef
  have hDpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hNpos : 0 < N := Int.ediv_pos_of_pos_of_dvd hDpos (by positivity) hdvd
  have hVnn : (0 : ℚ) ≤ variableChangeCard (p ^ n) := Nat.cast_nonneg _
  by_cases hmod : N % 4 = 0 ∨ N % 4 = 3
  swap
  · have h0 : hurwitzPrim N = 0 := by
      rw [hurwitzPrim_eq N hNpos, primFormCount_eq_zero_of_mod N hmod]; simp
    rw [h0]; simp
  obtain ⟨W₀, hW₀, hW₀t⟩ := exists_traceFrob_eqW p n hn t hpt ht
  haveI := hW₀
  obtain ⟨W₁, hW₁, hW₁t, hW₁f⟩ := exists_endIndexW_eq p n hn W₀ (by rw [hW₀t]; exact hpt) f hf
    (by rw [hW₀t]; exact hdvd) (by rw [hW₀t]; exact hmod)
  haveI := hW₁
  have hpt₁ : ¬ (p : ℤ) ∣ traceFrob W₁ := by rw [hW₁t, hW₀t]; exact hpt
  have hord : W₁.IsOrdinary p := by
    haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hpt₁
  obtain ⟨S, hSc, hS1, hS2⟩ := exists_noniso_familyW p n hn W₁ hord
  obtain ⟨ω, s, m, hbasis, hω, hrel⟩ := exists_basis_endW p n hn W₁ hord
  rw [hW₁f, hW₁t, hW₀t] at hrel
  have hf0 : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have hNm : N = 4 * m - s ^ 2 := by
    rw [hNdef, ← hrel, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hf0)]
  have hh : Nat.card (ClassGroup (TauCeti.OrdinaryEnd hord)) = primFormCount N := by
    rw [hNm]
    exact card_classGroup_eq_primFormCount _ ω s m hbasis hω (by linarith)
  have hcardF : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]
  have horb : ∀ W ∈ S, ((orbitSetW W).card : ℚ) * unitCount N = variableChangeCard (p ^ n) := by
    intro W hWS
    obtain ⟨hWe, hWt, hWf⟩ := hS1 W hWS
    haveI := hWe
    have h1 := card_orbit_mul_card_units W
    obtain ⟨-, -, -, -, hcard⟩ := endIndexW_spec p n hn W (by rw [hWt, hW₁t, hW₀t]; exact hpt)
    rw [hWf, hWt, hW₁f, hW₁t, hW₀t] at hcard
    rw [hcard, hcardF] at h1
    unfold orbitSetW
    exact_mod_cast h1
  have hupos : (0 : ℚ) < unitCount N := by
    unfold unitCount; split_ifs <;> norm_num
  have hdisj : ∀ W₁' ∈ S, ∀ W₂' ∈ S, W₁' ≠ W₂' → Disjoint (orbitSetW W₁') (orbitSetW W₂') := by
    intro A hA B hB hAB
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [mem_orbitSetW] at ha hb
    obtain ⟨C₁, h1⟩ := ha
    obtain ⟨C₂, h2⟩ := hb
    apply hAB
    refine hS2 A hA B hB (C₂⁻¹ * C₁) ?_
    rw [mul_smul, h1, ← h2, inv_smul_smul]
  have hsub : S.biUnion orbitSetW ⊆ Finset.univ.filter
      (fun a : Fin 5 → GaloisField p n => (weierstrassOfCoeffs a).Δ ≠ 0 ∧
        traceFrob (weierstrassOfCoeffs a) = t ∧ endIndexW (weierstrassOfCoeffs a) = f) := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨W, hWS, ha⟩ := ha
    rw [mem_orbitSetW] at ha
    obtain ⟨C, hC⟩ := ha
    obtain ⟨hWe, hWt, hWf⟩ := hS1 W hWS
    haveI := hWe
    haveI : (C • W).IsElliptic := inferInstance
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hC]; exact (WeierstrassCurve.IsElliptic.isUnit (W := C • W)).ne_zero
    · rw [← hC, traceFrob_variableChange', hWt, hW₁t, hW₀t]
    · rw [← hC, endIndexW_variableChange, hWf, hW₁f]
  have hge : ∑ W ∈ S, (orbitSetW W).card ≤ ellCount (GaloisField p n) t f := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hsum : (∑ W ∈ S, ((orbitSetW W).card : ℚ)) =
      S.card * (variableChangeCard (p ^ n) / unitCount N) := by
    rw [Finset.sum_congr rfl (g := fun _ => (variableChangeCard (p ^ n) / unitCount N : ℚ))]
    · simp
    · intro W hWS
      rw [eq_div_iff hupos.ne']; exact horb W hWS
  have hge' : (S.card : ℚ) * (variableChangeCard (p ^ n) / unitCount N) ≤
      ellCount (GaloisField p n) t f := by
    rw [← hsum]; exact_mod_cast hge
  have hSq : (primFormCount N : ℚ) ≤ S.card := by
    rw [← hh]; exact_mod_cast hSc
  rw [hurwitzPrim_eq N hNpos]
  calc (variableChangeCard (p ^ n) : ℚ) * (2 * (primFormCount N : ℚ) / unitCount N) / 2
      = (primFormCount N : ℚ) * (variableChangeCard (p ^ n) / unitCount N) := by
        field_simp
    _ ≤ S.card * (variableChangeCard (p ^ n) / unitCount N) :=
        mul_le_mul_of_nonneg_right hSq (div_nonneg hVnn hupos.le)
    _ ≤ _ := hge'

end RamanujanPeterssonGeneral
