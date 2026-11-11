module

public import RamanujanPetersson.Nebentypus.ParityTraceRaw
public import RamanujanPetersson.Gamma0.Modular.Level.FixN
public import RamanujanPetersson.Modular.SymTraceHomog

/-!
# The signed fixed-point count as a class function

The primitive vectors `x ∈ (ZMod N)²` with `x · M = x` and those with `x · M = -x` are counted
separately, by `fixNPos N M` and `fixNNeg N M`, and combined into the signed count
`fixNParity N w M = (fixNPos N M + (-1)^w fixNNeg N M) / 2`, the diagonal sum of the kernel
`KfullParity N w M`. Replacing `M` by `-M` exchanges the two counts, so it multiplies the signed
count by `(-1)^w`; it multiplies `symTrace w (tr M) m` by the same sign. Hence the product
`gfunParity N w m s M = symTrace w (tr M) m · fixNParity N w (s M)` is constant on
`±SL₂(ℤ)`-conjugacy classes, and the trace of `[sI] ξ` on `VModParity N w` is expressed through it.

## Main definitions

* `fixNDir N negative M`: the number of primitive `x` with `x · M = -x` if `negative`, and with
  `x · M = x` otherwise; `fixNPos N M` and `fixNNeg N M` are its two values.
* `fixNParity N w M`: the signed count `(fixNPos N M + (-1)^w fixNNeg N M) / 2`.
* `gfunParity N w m s M`: the product `symTrace w (tr M) m · fixNParity N w (s M)`.

## Main results

* `sum_KfullParity`: `∑_y KfullParity N w M y y = fixNParity N w M`.
* `fixNParity_neg`: `fixNParity N w (-M) = (-1)^w fixNParity N w M`.
* `fixNParity_conj`: `fixNParity N w` is invariant under conjugation by `SL(2, ℤ)`.
* `gfunParity_pmConj`: `gfunParity N w m s` is constant on `PMConj`-classes.
* `trace_opVParity_class_raw`: the trace of `opVParity N w ([sI] ξ)` on `VModParity N w` is
  `s^w ∑_M ξ(M) gfunParity N w m s M - bdryTrParity N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when `w = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Finset
open RamanujanPeterssonGeneral
open ParityTrVN

/-- The number of primitive `v ∈ (ZMod N)²` (`addOrderOf v = N`) with `v · M = -v` if `negative`,
and with `v · M = v` otherwise. -/
def fixNDir (N : ℕ) [NeZero N] (negative : Bool) (M : Mat2) : ℕ :=
  #{v : PVec N |
    addOrderOf v = N ∧
      rowAct N v M = if negative then -v else v}

/-- The number of primitive `v ∈ (ZMod N)²` with `v · M = v`. -/
abbrev fixNPos (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  fixNDir N false M

/-- The number of primitive `v ∈ (ZMod N)²` with `v · M = -v`. -/
abbrev fixNNeg (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  fixNDir N true M

/-- The signed fixed-point count `(fixNPos N M + centralScalar w * fixNNeg N M) / 2`. -/
def fixNParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : ℂ :=
  ((fixNPos N M : ℂ) + centralScalar w * (fixNNeg N M : ℂ)) / 2

/-- `∑_y KfullParity N w M y y = fixNParity N w M`. -/
theorem sum_KfullParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    ∑ y, KfullParity N w M y y = fixNParity N w M := by
  classical
  have hpoint : ∀ y : PVec N,
      KfullParity N w M y y =
        ((if addOrderOf y = N ∧ rowAct N y M = y then 1 else 0) +
          centralScalar w *
            (if addOrderOf y = N ∧ rowAct N y M = -y then 1 else 0)) / 2 := by
    intro y
    by_cases hy : addOrderOf y = N <;>
      simp [KfullParity, hy]
  rw [show (∑ y, KfullParity N w M y y) =
      ∑ y,
        ((if addOrderOf y = N ∧ rowAct N y M = y then 1 else 0) +
          centralScalar w *
            (if addOrderOf y = N ∧ rowAct N y M = -y then 1 else 0)) / 2 by
      exact Finset.sum_congr rfl fun y _ => hpoint y]
  unfold fixNParity fixNPos fixNNeg fixNDir
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_boole
        (R := ℂ)
        (fun x : PVec N => addOrderOf x = N ∧ rowAct N x M = x)
        Finset.univ)
  · rw [← Finset.mul_sum]
    congr 1
    simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_boole
        (R := ℂ)
        (fun x : PVec N => addOrderOf x = N ∧ rowAct N x M = -x)
        Finset.univ)

/-- If `A * B = 1` and `B * A = 1`, then
`fixNDir N negative (B * M * A) = fixNDir N negative M`. -/
theorem fixNDir_conj_aux (N : ℕ) [NeZero N] (negative : Bool)
    (M A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    fixNDir N negative (B * M * A) = fixNDir N negative M := by
  classical
  have hinj : ∀ x y : PVec N, rowAct N x A = rowAct N y A → x = y :=
    fun x y hxy => by
      have h := congrArg (fun z => rowAct N z B) hxy
      simpa [rowAct_inv_left N _ A B h1] using h
  have key : ∀ u : PVec N,
      (rowAct N (rowAct N u A) (B * M * A) =
          if negative then -(rowAct N u A) else rowAct N u A) ↔
        (rowAct N u M = if negative then -u else u) := by
    intro u
    have e :
        rowAct N (rowAct N u A) (B * M * A) =
          rowAct N (rowAct N u M) A := by
      rw [rowAct_mul_fx, rowAct_mul_fx, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [e]
    constructor
    · intro h
      apply hinj
      rw [h]
      cases negative <;> simp [rowAct_neg_left]
    · intro h
      rw [h]
      cases negative <;> simp [rowAct_neg_left]
  unfold fixNDir
  refine Finset.card_nbij' (fun v => rowAct N v B)
    (fun v => rowAct N v A) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hv ⊢
    refine ⟨by
      rw [addOrderOf_rowAct N v B A h2 h1]
      exact hv.1, ?_⟩
    rw [← key, rowAct_inv_left N v B A h2]
    exact hv.2
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hu ⊢
    refine ⟨by
      rw [addOrderOf_rowAct N u A B h1 h2]
      exact hu.1, ?_⟩
    rw [key]
    exact hu.2
  · intro v _
    exact rowAct_inv_left N v B A h2
  · intro u _
    exact rowAct_inv_left N u A B h1

/-- `fixNPos N (-M) = fixNNeg N M`. -/
theorem fixNPos_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNPos N (-M) = fixNNeg N M := by
  classical
  unfold fixNPos fixNNeg fixNDir
  congr 1
  apply Finset.filter_congr
  intro v _
  simp [rowAct_neg_mat, neg_eq_iff_eq_neg]

/-- `fixNNeg N (-M) = fixNPos N M`. -/
theorem fixNNeg_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNNeg N (-M) = fixNPos N M := by
  classical
  unfold fixNPos fixNNeg fixNDir
  congr 1
  apply Finset.filter_congr
  intro v _
  simp [rowAct_neg_mat]

/-- `fixNParity N w (-M) = centralScalar w * fixNParity N w M`. -/
theorem fixNParity_neg (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    fixNParity N w (-M) = centralScalar w * fixNParity N w M := by
  unfold fixNParity
  rw [fixNPos_neg, fixNNeg_neg]
  field_simp
  calc
    (fixNNeg N M : ℂ) + centralScalar w * (fixNPos N M : ℂ) =
        centralScalar w * (fixNPos N M : ℂ) + (fixNNeg N M : ℂ) := by ring
    _ = centralScalar w * (fixNPos N M : ℂ) +
          (fixNNeg N M : ℂ) * (centralScalar w * centralScalar w) := by
            rw [centralScalar_mul_self, mul_one]
    _ = centralScalar w *
          ((fixNPos N M : ℂ) + (fixNNeg N M : ℂ) * centralScalar w) := by ring

/-- `fixNParity N w (γ⁻¹ M γ) = fixNParity N w M` for `γ ∈ SL(2, ℤ)`. -/
theorem fixNParity_conj (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) =
      fixNParity N w M := by
  unfold fixNParity fixNPos fixNNeg
  rw [fixNDir_conj_aux N false M γ.1
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      (sl_mul_inv γ) (sl_inv_mul γ),
    fixNDir_conj_aux N true M γ.1
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      (sl_mul_inv γ) (sl_inv_mul γ)]

/-- `fixNParity N w (s • γ⁻¹ M γ) = fixNParity N w (s • M)` for `γ ∈ SL(2, ℤ)`. -/
theorem fixNParity_smul_conj (N : ℕ) [NeZero N] (w : ℕ) (s : ℤ)
    (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        (s • ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1)) =
      fixNParity N w (s • M) := by
  rw [smul_conj, fixNParity_conj]

/-- `fixNParity N w (s • -(γ⁻¹ M γ)) = centralScalar w * fixNParity N w (s • M)` for
`γ ∈ SL(2, ℤ)`. -/
theorem fixNParity_smul_neg_conj (N : ℕ) [NeZero N] (w : ℕ) (s : ℤ)
    (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixNParity N w
        (s • (-((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1))) =
      centralScalar w * fixNParity N w (s • M) := by
  rw [smul_neg, smul_conj, fixNParity_neg, fixNParity_conj]

/-- `symTrace w (-a) q = centralScalar w * symTrace w a q`. -/
theorem symTrace_neg_parity (w : ℕ) (a q : ℤ) :
    (symTrace w (-a) q : ℂ) =
      centralScalar w * (symTrace w a q : ℂ) := by
  have h : symTrace w (-a) q = (-1 : ℤ) ^ w * symTrace w a q := by
    induction w using Nat.twoStepInduction with
    | zero => simp [symTrace]
    | one => simp [symTrace]
    | more w ih1 ih2 =>
      simp only [symTrace]
      rw [ih1, ih2]
      ring
  rw [h]
  simp [centralScalar]

/-- `gfunParity N w m s M = symTrace w (tr M) m * fixNParity N w (s • M)`. -/
def gfunParity (N : ℕ) [NeZero N] (w m s : ℕ) (M : Mat2) : ℂ :=
  (symTrace w M.trace m : ℂ) *
    fixNParity N w ((s : ℤ) • M)

/-- `gfunParity N w m s M' = gfunParity N w m s M` whenever `M' = ±γ⁻¹ M γ` for some `γ ∈ SL(2, ℤ)`
(`PMConj M M'`). -/
theorem gfunParity_pmConj (N : ℕ) [NeZero N] (w m s : ℕ)
    {M M' : Mat2} (h : PMConj M M') :
    gfunParity N w m s M' = gfunParity N w m s M := by
  unfold gfunParity
  obtain ⟨γ, hpos | hneg⟩ := h
  · rw [hpos, trace_conj, fixNParity_smul_conj]
  · rw [hneg, Matrix.trace_neg, trace_conj, symTrace_neg_parity,
      fixNParity_smul_neg_conj, mul_mul_mul_comm,
      centralScalar_mul_self, one_mul]

/-- Let `m ≥ 1` and `s ≥ 1` be coprime to `N`, and let `ξ` be supported on matrices of determinant
`m` and satisfy properties (A) and (B) of Popa–Zagier (`PropA m ξ`, `PropB ξ`). Then the trace of
`opVParity N w (hk (pScal s) * ξ)` on `VModParity N w` is
`s^w ∑_M ξ(M) gfunParity N w m s M - bdryTrParity N w s m`, plus `σ₁(m) - ∑_M ξ(M)` when
`w = 0`. -/
theorem trace_opVParity_class_raw
    (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N)
    (ξ : HeckeAlg)
    (hS : SupportedDet m ξ)
    (hA : PropA m ξ)
    (hB : PropB ξ) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * ξ)) =
      (s : ℂ) ^ w *
          ∑ M ∈ ξ.coeff.support,
            (ξ.coeff M : ℂ) * gfunParity N w m s M -
        bdryTrParity N w s m +
        if w = 0 then
          (ArithmeticFunction.sigma 1 m : ℂ) -
            ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ)
        else 0 := by
  rw [trace_opVParity_raw N w m hm1 hm s hs1 hs ξ hS hA hB]
  have key :
      ∑ M ∈ ξ.coeff.support,
          (ξ.coeff M : ℂ) *
            (fixNParity N w ((s : ℤ) • M) *
              (symTrace w ((s : ℤ) • M).trace
                ((s : ℤ) • M).det : ℂ)) =
        (s : ℂ) ^ w *
          ∑ M ∈ ξ.coeff.support,
            (ξ.coeff M : ℂ) * gfunParity N w m s M := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hd :
        ((s : ℤ) • M).det = ((s : ℤ) ^ 2 * m : ℤ) := by
      rw [Matrix.det_smul, hS M hM]
      simp
    have ht :
        ((s : ℤ) • M).trace = (s : ℤ) * M.trace := by
      rw [Matrix.trace_smul, smul_eq_mul]
    rw [hd, ht, symTrace_mul_sq]
    simp only [gfunParity]
    push_cast
    ring
  simp_rw [sum_KfullParity]
  rw [key]

end RamanujanPeterssonNebentypus
