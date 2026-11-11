module

public import RamanujanPetersson.Nebentypus.ParityAction
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve

/-!
# Elements of `ℚ[M₂(ℤ)]` preserving `VNParity`, `WNParity` and `CNParity`

On `VNParity N w` the action `algActN N w` of `ℚ[M₂(ℤ)]` is a right action. An element supported on
matrices of determinant `m` coprime to `N` preserves `VNParity N w`; if it satisfies property (B)
of Popa–Zagier it preserves `WNParity N w`, and if it satisfies property (A) it preserves
`CNParity N w`. The coboundaries `CNParity N w` lie in `WNParity N w`. An element preserving
`WNParity N w` and `CNWParity N w` induces an operator `opVParity N w ξ` on `VModParity N w`.

## Main definitions

* `opVParity N w ξ`: the operator induced by `ξ` on `VModParity N w` (`0` unless `ξ` preserves
  `WNParity N w` and `CNWParity N w`).

## Main results

* `algActN_mul_parity`: `algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ)` on
  `VNParity N w`.
* `algActN_mem_WNParity`: property (B) implies that `ξ` preserves `WNParity N w`.
* `CNParity_le_WNParity`: `CNParity N w ≤ WNParity N w`.
* `algActN_mem_CNParity`: property (A) implies that `ξ` preserves `CNParity N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- `algActN N w 1` is the identity on `VNParity N w`. -/
theorem algActN_one_parity (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) : algActN N w 1 Φ = Φ := by
  have h1 : (1 : HeckeAlg) = hk 1 :=
    (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algActN_hk]
  ext1 y
  rw [actN_apply]
  simp [rowAct_one, Finset.filter_eq', polyActW_one w _ (hΦ y).1]

/-- On `VNParity N w`, `algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ)`. -/
theorem algActN_mul_parity (N : ℕ) [NeZero N] (w : ℕ)
    (ξ η : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction η using MonoidAlgebra.induction_on with
    | of M' =>
      have he : hk M * hk M' = hk (M * M') :=
        (map_mul (MonoidAlgebra.of ℚ Mat2) M M').symm
      rw [he, algActN_hk, algActN_hk, algActN_hk, actN_mul]
    | add x y hx hy =>
      rw [mul_add, algActN_add, algActN_add, LinearMap.add_apply,
        LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algActN_smul, algActN_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algActN_add, algActN_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algActN_smul, algActN_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hx]

/-- An element `ξ` supported on matrices of determinant `m`, with `m` coprime to `N`, maps
`VNParity N w` into itself. -/
theorem algActN_mem_VNParity_of_supp (N : ℕ) [NeZero N] (w m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ ∈ VNParity N w := by
  rw [algActN_eq_sum N w ξ ξ.coeff.support le_rfl,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _
    (actN_mem_VNParity N w M
      (det_unit_of_coprime N m hm M (hS M hM)) Φ hΦ)

/-- For `m` coprime to `N`, `T_m^∞ = heckeInfty m` maps `VNParity N w` into itself. -/
theorem algActN_heckeInfty_mem_VNParity (N : ℕ) [NeZero N]
    (w m : ℕ) (hm : m.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w (heckeInfty m) Φ ∈ VNParity N w := by
  unfold heckeInfty
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VNParity N w _ ?_ Φ hΦ
  rw [Nat.mem_divisors] at ha
  have hd : (!![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] : Mat2).det =
      (m : ℤ) := by
    rw [Matrix.det_fin_two_of]
    have he := Nat.mul_div_cancel' ha.1
    simp only [mul_zero, sub_zero]
    exact_mod_cast he
  exact det_unit_of_coprime N m hm _ hd

/-- On `VNParity N w`, the action of `[sI]` commutes with that of every `ξ`. -/
theorem algActN_comm_pScal_parity (N : ℕ) [NeZero N] (w s : ℕ)
    (ξ : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s)) (algActN N w ξ Φ) =
      algActN N w ξ (algActN N w (hk (pScal s)) Φ) := by
  rw [← algActN_mul_parity N w ξ _ Φ hΦ,
    ← algActN_mul_parity N w _ ξ Φ hΦ, pScal_commute]

/-- An element `ξ` supported on matrices of determinant `m` coprime to `N` and satisfying property
(B) of Popa–Zagier maps `WNParity N w` into itself. -/
theorem algActN_mem_WNParity (N : ℕ) [NeZero N] (w m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (hB : PropB ξ) :
    ∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w := by
  intro Φ hΦ
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨algActN_mem_VNParity_of_supp N w m hm ξ hS Φ hV, ?_⟩, ?_⟩
  · obtain ⟨η, hη⟩ := hB.1
    change algActN N w (1 + hk matS) (algActN N w ξ Φ) = 0
    rw [← algActN_mul_parity N w ξ _ Φ hV,
      algActN_pmEq_parity N w hη Φ hV,
      algActN_mul_parity N w _ η Φ hV, k2, map_zero]
  · obtain ⟨η, hη⟩ := hB.2
    change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w ξ Φ) = 0
    rw [← algActN_mul_parity N w ξ _ Φ hV,
      algActN_pmEq_parity N w hη Φ hV,
      algActN_mul_parity N w _ η Φ hV, k1, map_zero]

/-- `CNParity N w ≤ WNParity N w`. -/
theorem CNParity_le_WNParity (N : ℕ) [NeZero N] (w : ℕ) :
    CNParity N w ≤ WNParity N w := by
  rintro _ ⟨Q, hQ, rfl⟩
  have hV : Q ∈ VNParity N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hT' : actN N w RamanujanPeterssonGeneral.matTinv Q = Q := by
    have he := actN_mul N w matT RamanujanPeterssonGeneral.matTinv Q
    rw [matT_mul_matTinv] at he
    have hone : actN N w 1 Q = Q := by
      rw [← algActN_hk, ← hk_one_eq]
      exact algActN_one_parity N w Q hV
    rw [hone, hT] at he
    exact he.symm
  have hSV : algActN N w (hk matS - 1) Q ∈ VNParity N w := by
    rw [algActN_sub_apply, algActN_hk, algActN_one_parity N w Q hV]
    exact sub_mem
      (actN_mem_VNParity N w _ (by simp [matS]) Q hV) hV
  refine ⟨⟨hSV, ?_⟩, ?_⟩
  · change algActN N w (1 + hk matS)
      (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul_parity N w _ _ Q hV]
    have he : (hk matS - 1) * (1 + hk matS) =
        hk (matS * matS) - 1 := by
      rw [← hk_mul_hk]
      noncomm_ring
    rw [he, algActN_sub_apply, algActN_hk,
      algActN_one_parity N w Q hV, matS_mul_matS,
      actN_neg_mat_parity N w 1 Q (fun v => (hV v).2.2)]
    have hone : actN N w 1 Q = Q := by
      rw [← algActN_hk, ← hk_one_eq]
      exact algActN_one_parity N w Q hV
    rw [hone, sub_self]
  · change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul_parity N w _ _ Q hV]
    have h1 : PMEq
        ((hk matS - 1) * (1 + hk matU + hk (matU * matU)))
        ((hk RamanujanPeterssonGeneral.matTinv - 1) *
          (1 + hk matU + hk (matU * matU))) := by
      unfold PMEq
      rw [← sub_mul, sub_sub_sub_cancel_right]
      have he : (hk matS - hk RamanujanPeterssonGeneral.matTinv) *
          (1 + hk matU + hk (matU * matU)) =
          hk (-RamanujanPeterssonGeneral.matTinv) -
            hk RamanujanPeterssonGeneral.matTinv := by
        rw [sub_mul]
        simp only [mul_add, mul_one, hk_mul_hk]
        rw [matS_mul_UU, matS_mul_matU, matS_eq]
        abel
      rw [he, show
          hk (-RamanujanPeterssonGeneral.matTinv) -
              hk RamanujanPeterssonGeneral.matTinv =
            -(hk RamanujanPeterssonGeneral.matTinv -
              hk (-RamanujanPeterssonGeneral.matTinv)) by abel]
      exact Submodule.neg_mem _
        (Submodule.subset_span
          ⟨RamanujanPeterssonGeneral.matTinv, rfl⟩)
    rw [algActN_pmEq_parity N w h1 Q hV,
      algActN_mul_parity N w _ _ Q hV, algActN_sub_apply,
      algActN_hk, algActN_one_parity N w Q hV, hT', sub_self,
      map_zero]

/-- An element `ξ` supported on matrices of determinant `m ≥ 1` coprime to `N` and satisfying
property (A) of Popa–Zagier maps `CNParity N w` into itself. -/
theorem algActN_mem_CNParity (N : ℕ) [NeZero N] (w m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    ∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VNParity N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  obtain ⟨η, hη⟩ := hA
  have hkill : ∀ θ : HeckeAlg,
      algActN N w ((1 - hk matT) * θ) Q0 = 0 := by
    intro θ
    rw [algActN_mul_parity N w _ _ Q0 hV, algActN_sub_apply,
      algActN_hk, algActN_one_parity N w Q0 hV, hT, sub_self,
      map_zero]
  set Q1 := algActN N w (heckeInfty m) Q0 with hQ1
  have hQ1V : Q1 ∈ VNParity N w :=
    algActN_heckeInfty_mem_VNParity N w m hm Q0 hV
  refine ⟨Q1, ⟨hQ1V, ?_⟩, ?_⟩
  · obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
    have h1 := algActN_pmEq_parity N w hθ Q0 hV
    rw [hkill θ, algActN_mul_parity N w _ _ Q0 hV,
      algActN_sub_apply, algActN_hk,
      algActN_one_parity N w _ hQ1V] at h1
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  · have hPE : PMEq ((hk matS - 1) * ξ)
        (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) := by
      unfold PMEq
      unfold PMEq at hη
      have he : (hk matS - 1) * ξ -
            (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) =
          -((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
            (1 - hk matT) * η) := by
        noncomm_ring
      rw [he]
      exact Submodule.neg_mem _ hη
    rw [show algActN N w (hk matS - 1) Q1 =
          algActN N w (heckeInfty m * (hk matS - 1)) Q0 from
        (algActN_mul_parity N w _ _ Q0 hV).symm,
      show algActN N w ξ (algActN N w (hk matS - 1) Q0) =
          algActN N w ((hk matS - 1) * ξ) Q0 from
        (algActN_mul_parity N w _ _ Q0 hV).symm,
      algActN_pmEq_parity N w hPE Q0 hV, algActN_sub_apply,
      hkill, sub_zero]

/-- For `s` coprime to `N`, `[sI]` maps `WNParity N w` into itself. -/
theorem algActN_pScal_mem_WNParity (N : ℕ) [NeZero N] (w s : ℕ)
    (hs : s.Coprime N) :
    ∀ Φ ∈ WNParity N w,
      algActN N w (hk (pScal s)) Φ ∈ WNParity N w := by
  intro Φ hΦ
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [algActN_hk]
    exact actN_mem_VNParity N w _ (pScal_det_unit N s hs) Φ hV
  · change algActN N w (1 + hk matS)
      (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal_parity N w s _ Φ hV, k1, map_zero]
  · change algActN N w (1 + hk matU + hk (matU * matU))
      (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal_parity N w s _ Φ hV, k2, map_zero]

/-- For `s` coprime to `N`, `[sI]` maps `CNParity N w` into itself. -/
theorem algActN_pScal_mem_CNParity (N : ℕ) [NeZero N] (w s : ℕ)
    (hs : s.Coprime N) :
    ∀ Φ ∈ CNParity N w,
      algActN N w (hk (pScal s)) Φ ∈ CNParity N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VNParity N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  have hQ1V : algActN N w (hk (pScal s)) Q0 ∈ VNParity N w := by
    rw [algActN_hk]
    exact actN_mem_VNParity N w _ (pScal_det_unit N s hs) Q0 hV
  refine ⟨algActN N w (hk (pScal s)) Q0, ⟨hQ1V, ?_⟩, ?_⟩
  · have he : actN N w matT
        (algActN N w (hk (pScal s)) Q0) =
        algActN N w (hk (pScal s)) Q0 := by
      calc
        actN N w matT (algActN N w (hk (pScal s)) Q0) =
            algActN N w (hk matT)
              (algActN N w (hk (pScal s)) Q0) := by
                rw [algActN_hk N w matT]
        _ = algActN N w (hk (pScal s))
              (algActN N w (hk matT) Q0) :=
            (algActN_comm_pScal_parity N w s _ Q0 hV).symm
        _ = _ := by rw [algActN_hk N w matT, hT]
    change actN N w matT (algActN N w (hk (pScal s)) Q0) -
      algActN N w (hk (pScal s)) Q0 = 0
    rw [he, sub_self]
  · exact (algActN_comm_pScal_parity N w s _ Q0 hV).symm

open Classical in
/-- The operator induced on `VModParity N w = WNParity N w ⧸ CNWParity N w` by the restriction
`restrictOp (WNParity N w) (algActN N w ξ)` of `algActN N w ξ` to `WNParity N w` (which is `0` if
`ξ` does not preserve `WNParity N w`), and `0` if that restriction does not preserve
`CNWParity N w`. -/
def opVParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) :
    VModParity N w →ₗ[ℂ] VModParity N w :=
  if h : CNWParity N w ≤
      (CNWParity N w).comap
        (restrictOp (WNParity N w) (algActN N w ξ)) then
    (CNWParity N w).mapQ (CNWParity N w)
      (restrictOp (WNParity N w) (algActN N w ξ)) h
  else 0

end RamanujanPeterssonNebentypus
