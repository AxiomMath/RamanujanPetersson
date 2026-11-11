module

public import RamanujanPetersson.Gamma0.Modular.Level.EigenFun

/-!
# Masking function families

`msk L Ψ x z = Ψ x z` if `x` is primitive (`addOrderOf x = L`) and `0 < z.im`, and `0` otherwise.
For matrices of positive determinant that is a unit mod `L`, the actions `actF` and `algActF`
commute with `msk`.

## Main definitions

* `GoodMat L M`: `det M > 0` and `det M` is a unit mod `L`.
* `GoodAlg L ξ`: every matrix in the support of `ξ` satisfies `GoodMat L`.
* `msk L Ψ`: the family `Ψ` restricted to primitive vectors and the upper half-plane.

## Main results

* `addOrderOf_rowAct`: `x ↦ x · M` (mod `L`) preserves additive orders when `det M` is a unit mod
  `L`.
* `mob_im_pos_iff`: for `det M > 0`, `0 < (mob M z).im ↔ 0 < z.im`.
* `actF_msk`, `algActF_msk`: `actF` and `algActF` commute with `msk`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.An4

open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset

/-- `M` has positive determinant, and `det M` is a unit mod `L`. -/
def GoodMat (L : ℕ) (M : Mat2) : Prop := 0 < M.det ∧ IsUnit ((M.det : ℤ) : ZMod L)

/-- Every matrix in the support of `ξ` satisfies `GoodMat L`. -/
def GoodAlg (L : ℕ) (ξ : HeckeAlg) : Prop := ∀ M ∈ ξ.coeff.support, GoodMat L M

/-- An element satisfying `GoodAlg L` is supported on matrices of positive determinant. -/
theorem GoodAlg.posDet {L : ℕ} {ξ : HeckeAlg} (h : GoodAlg L ξ) : PosDet ξ := fun M hM => (h M hM).1

/-- `GoodAlg L` is closed under addition. -/
theorem GoodAlg.add {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ + η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_add] at hN
  rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
  · exact hξ N h
  · exact hη N h

/-- `GoodAlg L` is closed under subtraction. -/
theorem GoodAlg.sub {L : ℕ} {ξ η : HeckeAlg} (hξ : GoodAlg L ξ) (hη : GoodAlg L η) :
    GoodAlg L (ξ - η) := by
  intro N hN
  rw [MonoidAlgebra.coeff_sub] at hN
  rcases Finset.mem_union.mp (Finsupp.support_sub hN) with h | h
  · exact hξ N h
  · exact hη N h

/-- The basis element `[M]` of a matrix satisfying `GoodMat L` satisfies `GoodAlg L`. -/
theorem GoodAlg.hk {L : ℕ} {M : Mat2} (hM : GoodMat L M) : GoodAlg L (hk M) := by
  intro N hN
  have : N = M := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN
  rw [this]; exact hM

/-- `1 = [I]` satisfies `GoodAlg L`. -/
theorem GoodAlg.one {L : ℕ} : GoodAlg L 1 := by
  have : (1 : HeckeAlg) = RamanujanPetersson.hk 1 := rfl
  rw [this]
  exact GoodAlg.hk ⟨by simp, by simp⟩

/-- A finite sum of elements satisfying `GoodAlg L` satisfies `GoodAlg L`. -/
theorem GoodAlg.sum {L : ℕ} {ι : Type*} (s : Finset ι) {g : ι → HeckeAlg}
    (h : ∀ i ∈ s, GoodAlg L (g i)) : GoodAlg L (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro N hN; simp at hN
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An element supported on matrices of determinant `n ≥ 1`, with `n` a unit mod `L`, satisfies
`GoodAlg L`. -/
theorem GoodAlg.of_supportedDet {L : ℕ} {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit ((n : ℤ) : ZMod L))
    {ξ : HeckeAlg} (h : SupportedDet n ξ) : GoodAlg L ξ := by
  intro N hN
  refine ⟨?_, ?_⟩
  · rw [h N hN]; exact_mod_cast hn
  · rw [h N hN]; exact hu

/-- `T_n^∞` is supported on matrices of determinant `n`. -/
theorem SupportedDet_heckeInfty (n : ℕ) : SupportedDet n (heckeInfty n) := by
  intro N hN
  unfold heckeInfty at hN
  have key : ∀ (s : Finset ℕ) (g : ℕ → HeckeAlg), (∀ a ∈ s, SupportedDet n (g a)) →
      SupportedDet n (∑ a ∈ s, g a) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => intro N hN; simp at hN
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      intro N hN
      rw [MonoidAlgebra.coeff_add] at hN
      rcases Finset.mem_union.mp (Finsupp.support_add hN) with h | h
      · exact hg a (Finset.mem_insert_self _ _) N h
      · exact ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) N h
  refine key _ _ (fun a ha => key _ _ (fun b _ N' hN' => ?_)) N hN
  have : N' = !![(a : ℤ), b; 0, (n / a : ℕ)] := by
    simpa [RamanujanPetersson.hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.support_single_ne_zero] using hN'
  rw [this, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  have hd : a ∣ n := Nat.dvd_of_mem_divisors ha
  simp
  exact_mod_cast Nat.mul_div_cancel' hd

/-- `det (s·I) = s²`. -/
theorem det_pScal (s : ℕ) : (pScal s).det = (s : ℤ) ^ 2 := by
  simp [pScal, Matrix.det_fin_two, sq]

/-- A prime `p` with `p ∤ L` is a unit in `ZMod L`. -/
theorem unit_natCast_of_not_dvd (L p : ℕ) [Fact p.Prime] (h : ¬ p ∣ L) :
    IsUnit ((p : ℤ) : ZMod L) := by
  have : IsUnit (p : ZMod L) := (ZMod.isUnit_iff_coprime p L).mpr
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr h)
  simpa using this

/-! ### Möbius images -/

/-- For `M = [[a, b], [c, d]]`: `Im (mob M z) = det M · Im z / |cz + d|²`, where
`mob M z = (az + b) / (cz + d)`. -/
theorem mob_im_eq (M : Mat2) (z : ℂ) :
    (mob M z).im = (M.det : ℝ) * z.im / Complex.normSq (jj M z) := by
  by_cases hj : jj M z = 0
  · simp [mob, hj]
  · unfold mob
    rw [Complex.div_im]
    simp only [jj, Matrix.det_fin_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.normSq_apply]
    have hns0 : Complex.normSq (jj M z) ≠ 0 := (Complex.normSq_pos.mpr hj).ne'
    have hns : ((M 1 0 : ℝ) * z.re + M 1 1) * ((M 1 0 : ℝ) * z.re + M 1 1) +
        (M 1 0 : ℝ) * z.im * ((M 1 0 : ℝ) * z.im) ≠ 0 := by
      simpa [Complex.normSq_apply, jj] using hns0
    push_cast
    field_simp
    ring

/-- For `det M > 0`: `0 < (mob M z).im ↔ 0 < z.im`. -/
theorem mob_im_pos_iff {M : Mat2} (hM : 0 < M.det) (z : ℂ) : 0 < (mob M z).im ↔ 0 < z.im := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    rw [mob_im_eq] at h
    have h1 : (M.det : ℝ) * z.im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hM.le) hz
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h1 (Complex.normSq_nonneg _)))
  · exact fun hz => mob_im hM hz

/-! ### Rows -/

/-- If `det M` is a unit mod `L`, then `x ↦ x · M` (mod `L`) preserves additive orders. -/
theorem addOrderOf_rowAct (L : ℕ) [NeZero L] (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod L))
    (x : PVec L) : addOrderOf (rowAct L x M) = addOrderOf x := by
  have hdet : (matN L M).det = ((M.det : ℤ) : ZMod L) := by
    unfold matN
    have := (Int.castRingHom (ZMod L)).map_det M
    simpa [RingHom.mapMatrix_apply] using this.symm
  have hu : IsUnit (matN L M).det := hdet ▸ hM
  let f : PVec L →+ PVec L :=
    { toFun := fun x => Matrix.vecMul x (matN L M)
      map_zero' := Matrix.zero_vecMul _
      map_add' := fun a b => Matrix.add_vecMul _ _ _ }
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : Matrix.vecMul (Matrix.vecMul a (matN L M)) (matN L M)⁻¹ =
        Matrix.vecMul (Matrix.vecMul b (matN L M)) (matN L M)⁻¹ := by
      show Matrix.vecMul (f a) _ = Matrix.vecMul (f b) _
      rw [hab]
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu,
      Matrix.vecMul_one, Matrix.vecMul_one] at h1
  exact addOrderOf_injective f hinj x

/-! ### Masks -/

/-- The mask of `Ψ`: `msk L Ψ x z = Ψ x z` if `x` is primitive (`addOrderOf x = L`) and `0 < z.im`,
and `0` otherwise. -/
def msk (L : ℕ) (Ψ : PVec L → ℂ → ℂ) : PVec L → ℂ → ℂ :=
  fun x z => if addOrderOf x = L ∧ 0 < z.im then Ψ x z else 0

/-- For `M` satisfying `GoodMat L`, `actF L w M` commutes with the mask:
`actF L w M (msk L Ψ) y z = msk L (actF L w M Ψ) y z`. -/
theorem actF_msk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (hM : GoodMat L M) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) : actF L w M (msk L Ψ) y z = msk L (actF L w M Ψ) y z := by
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · rw [msk, ite_eq_left h, actF_def, actF_def]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x = L := by rw [← addOrderOf_rowAct L M hM.2 x, hx]; exact h.1
    simp [msk, hx', (mob_im_pos_iff hM.1 z).mpr h.2]
  · rw [msk, ite_eq_right h, actF_def]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have : ¬ (addOrderOf x = L ∧ 0 < (mob M z).im) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [← hx, addOrderOf_rowAct L M hM.2 x]; exact h1,
        (mob_im_pos_iff hM.1 z).mp h2⟩
    simp [msk, this]

/-- For `ξ` satisfying `GoodAlg L`, `algActF L w ξ` commutes with the mask:
`algActF L w ξ (msk L Ψ) y z = msk L (algActF L w ξ Ψ) y z`. -/
theorem algActF_msk (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (hξ : GoodAlg L ξ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (msk L Ψ) y z = msk L (algActF L w ξ Ψ) y z := by
  simp only [algActF_def, linA]
  rw [Finset.sum_congr rfl fun M hM => by rw [actF_msk L w M (hξ M hM)]]
  unfold msk
  by_cases h : addOrderOf y = L ∧ 0 < z.im
  · simp [h, algActF_def, linA]
  · simp [h]

end RamanujanPeterssonGeneral.An4
