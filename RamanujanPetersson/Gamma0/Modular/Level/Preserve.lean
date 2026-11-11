module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.PreserveAux
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty

/-!
# `WN` and `CN` are Hecke-stable

Let `w` be even.

* An element `ξ` supported on a determinant prime to `N` and satisfying property (B) preserves
  `WN`.
* `CN ⊆ WN`, and an element `ξ` supported on a determinant `m ≥ 1` prime to `N` and satisfying
  property (A) preserves `CN`.
* The scalar matrices `[sI]`, `s` prime to `N`, preserve `WN` and `CN`.

## Main results

* `algActN_mem_WN`: property (B) and determinant prime to `N` imply that `ξ` preserves `WN`.
* `CN_le_WN`: `CN ⊆ WN`.
* `algActN_mem_CN`: property (A) and determinant prime to `N` imply that `ξ` preserves `CN`.
* `algActN_pScal_mem_WN`, `algActN_pScal_mem_CN`: `[sI]` preserves `WN` and `CN`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `w` even, an element `ξ` supported on a determinant `m` prime to `N` and satisfying
property (B) maps `WN` into `WN`. -/
theorem algActN_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨algActN_mem_VN_of_supp N w hw m hm ξ hS Φ hV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w ξ Φ) = 0
    obtain ⟨η, hη⟩ := hB.1
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ η Φ hV, k2,
      map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w ξ Φ) = 0
    obtain ⟨η, hη⟩ := hB.2
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ η Φ hV, k1,
      map_zero]

/-- For `w` even, `CN ≤ WN`. -/
theorem CN_le_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) : CN N w ≤ WN N w := by
  rintro _ ⟨Q, hQ, rfl⟩
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hT' : actN N w matTinv Q = Q := by
    have := actN_mul N w matT matTinv Q
    rw [matT_mul_matTinv, actN_one_apply N w Q hV, hT] at this
    exact this.symm
  have hSV : algActN N w (hk matS - 1) Q ∈ VN N w := by
    rw [algActN_sub_apply, algActN_hk, algActN_one N w Q hV]
    exact sub_mem (actN_mem_VN N w hw _ (by simp [matS]) Q hV) hV
  refine ⟨⟨hSV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have : (hk matS - 1) * (1 + hk matS) = hk (matS * matS) - 1 := by
      rw [← hk_mul_hk]; noncomm_ring
    rw [this, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, matS_mul_matS]
    rw [actN_neg_mat N w hw 1 Q (fun v => (hV v).2.2), actN_one_apply N w Q hV, sub_self]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have h1 : PMEq ((hk matS - 1) * (1 + hk matU + hk (matU * matU)))
        ((hk matTinv - 1) * (1 + hk matU + hk (matU * matU))) := by
      unfold PMEq
      rw [← sub_mul, sub_sub_sub_cancel_right]
      have : (hk matS - hk matTinv) * (1 + hk matU + hk (matU * matU)) =
          hk (-matTinv) - hk matTinv := by
        rw [sub_mul]
        simp only [mul_add, mul_one, hk_mul_hk]
        rw [matS_mul_UU, matS_mul_matU, matS_eq]
        abel
      rw [this, show hk (-matTinv) - hk matTinv = -(hk matTinv - hk (-matTinv)) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨matTinv, rfl⟩)
    rw [algActN_pmEq N w hw h1 Q hV, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
      algActN_one N w Q hV, hT', sub_self, map_zero]

/-- For `w` even, an element `ξ` supported on a determinant `m ≥ 1` prime to `N` and satisfying
property (A) maps `CN` into `CN`. -/
theorem algActN_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    ∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  obtain ⟨η, hη⟩ := hA
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q0 = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk, algActN_one N w Q0 hV, hT,
      sub_self, map_zero]
  set Q1 := algActN N w (heckeInfty m) Q0 with hQ1
  have hQ1V : Q1 ∈ VN N w := algActN_heckeInfty_mem_VN N w hw m hm Q0 hV
  refine ⟨Q1, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT Q1 - Q1 = 0
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
    have h1 := algActN_pmEq N w hw hθ Q0 hV
    rw [hkill θ, algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk,
      algActN_one N w _ hQ1V] at h1
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  · have hPE : PMEq ((hk matS - 1) * ξ) (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) := by
      unfold PMEq
      unfold PMEq at hη
      have e : (hk matS - 1) * ξ - (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) =
          -((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) - (1 - hk matT) * η) := by
        noncomm_ring
      rw [e]; exact Submodule.neg_mem _ hη
    rw [show algActN N w (hk matS - 1) Q1 = algActN N w (heckeInfty m * (hk matS - 1)) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm,
      show algActN N w ξ (algActN N w (hk matS - 1) Q0) = algActN N w ((hk matS - 1) * ξ) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm, algActN_pmEq N w hw hPE Q0 hV, algActN_sub_apply, hkill,
      sub_zero]

/-- For `w` even and `s` prime to `N`, `[sI]` maps `WN` into `WN`. -/
theorem algActN_pScal_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ WN N w, algActN N w (hk (pScal s)) Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [algActN_hk]
    exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Φ hV
  · show algActN N w (1 + hk matS) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k1, map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k2, map_zero]

/-- For `w` even and `s` prime to `N`, `[sI]` maps `CN` into `CN`. -/
theorem algActN_pScal_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ CN N w, algActN N w (hk (pScal s)) Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  have hQ1V : algActN N w (hk (pScal s)) Q0 ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q0 hV
  refine ⟨algActN N w (hk (pScal s)) Q0, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT (algActN N w (hk (pScal s)) Q0) - algActN N w (hk (pScal s)) Q0 = 0
    have : actN N w matT (algActN N w (hk (pScal s)) Q0) = algActN N w (hk (pScal s)) Q0 := by
      calc actN N w matT (algActN N w (hk (pScal s)) Q0)
          = algActN N w (hk matT) (algActN N w (hk (pScal s)) Q0) := by rw [algActN_hk N w matT]
        _ = algActN N w (hk (pScal s)) (algActN N w (hk matT) Q0) :=
            (algActN_comm_pScal N w s _ Q0 hV).symm
        _ = _ := by rw [algActN_hk N w matT, hT]
    rw [this, sub_self]
  · exact (algActN_comm_pScal N w s _ Q0 hV).symm

end RamanujanPeterssonGeneral
