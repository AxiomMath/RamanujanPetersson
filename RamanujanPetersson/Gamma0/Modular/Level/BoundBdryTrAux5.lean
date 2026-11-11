module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux4
public import RamanujanPetersson.Gamma0.Modular.Level.Preserve
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty

/-!
# `[sI]` and `T_m^∞` preserve `IndT`

For even `w`, the operators `[sI]` with `s` prime to `N` and `T_m^∞` with `m ≥ 1` prime to `N` map
the `T`-invariant families `IndT N w` into themselves.

## Main results

* `IndT_pScal_bdtr`: `[sI]` maps `IndT N w` into itself.
* `IndT_heckeInfty_bdtr`: `T_m^∞` maps `IndT N w` into itself.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For even `w` and `s` coprime to `N`, `[sI]` maps `IndT N w` into itself. -/
theorem IndT_pScal_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N)
    {Q : FunN N} (hQ : Q ∈ IndT N w) : algActN N w (hk (pScal s)) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hQ1V : algActN N w (hk (pScal s)) Q ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (hk (pScal s)) Q) - algActN N w (hk (pScal s)) Q = 0
  have := algActN_comm_pScal N w s (hk matT) Q hV
  rw [algActN_hk N w matT, hT] at this
  rw [← this, sub_self]

/-- For even `w` and `m ≥ 1` coprime to `N`, `T_m^∞` maps `IndT N w` into itself. -/
theorem IndT_heckeInfty_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    algActN N w (heckeInfty m) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, hT,
      sub_self, map_zero]
  have hQ1V : algActN N w (heckeInfty m) Q ∈ VN N w :=
    algActN_heckeInfty_mem_VN N w hw m hm Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (heckeInfty m) Q) - algActN N w (heckeInfty m) Q = 0
  obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := algActN_pmEq N w hw hθ Q hV
  rw [hkill θ, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
    algActN_one N w _ hQ1V] at h1
  exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm

end RamanujanPeterssonGeneral
