module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWWN
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWInv
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty

/-!
# `IndT`, `CN` and the map `Q ↦ Q|(S - 1)`

For `w` even, `m ≥ 1` and `m`, `s` prime to `N`, the element `[sI] T_m^∞` preserves the
`T`-invariant families `IndT`, and for `ξ` with property (A), the map `Q ↦ Q|(S - 1)` intertwines
`[sI] T_m^∞` on `IndT` with `[sI] ξ`: `(Q|[sI]T_m^∞)|(S - 1) = (Q|(S - 1))|[sI]ξ`.

## Main results

* `scalInfty_mem_IndT_trw`: `[sI] T_m^∞` maps `IndT` into `IndT`.
* `intertwine_trw`: `(Q|[sI]T_m^∞)|(S - 1) = (Q|(S - 1))|[sI]ξ` for `Q ∈ IndT`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- `algActN N w (∑ i ∈ s, g i) = ∑ i ∈ s, algActN N w (g i)`. -/
theorem algActN_finset_sum_trw {ι : Type*} (s : Finset ι) (g : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, g i) = ∑ i ∈ s, algActN N w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero_trw]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]

/-- For `w` even and `m` prime to `N`, `T_m^∞` maps `VN` into `VN`. -/
theorem heckeInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have hdvd : a ∣ m := (Nat.mem_divisors.1 ha).1
  have : (!![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] : Mat2).det = m := by
    rw [Matrix.det_fin_two_of]
    have : (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
    linarith
  rw [this]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm

/-- Every family in `IndT` is fixed by `T`. -/
theorem IndT_actN_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : actN N w matT Q = Q := by
  have := hQ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at this
  exact this

/-- `1 - T` acts as `0` on `IndT`. -/
theorem IndT_one_sub_T_trw (Q : FunN N) (hQ : Q ∈ IndT N w) : algActN N w (1 - hk matT) Q = 0 := by
  rw [algActN_one_sub_trw N w Q hQ.1, IndT_actN_T_trw N w Q hQ, sub_self]

/-- A family in `VN` on which `1 - T` acts as `0` lies in `IndT`. -/
theorem mem_IndT_of_trw (Q : FunN N) (hV : Q ∈ VN N w) (h : algActN N w (1 - hk matT) Q = 0) :
    Q ∈ IndT N w := by
  refine ⟨hV, ?_⟩
  rw [algActN_one_sub_trw N w Q hV, sub_eq_zero] at h
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact h.symm

/-- For `w` even and `m`, `s` prime to `N`, `[sI] T_m^∞` maps `VN` into `VN`. -/
theorem scalInfty_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (Q : FunN N) (hQ : Q ∈ VN N w) : algActN N w (hk (pScal s) * heckeInfty m) Q ∈ VN N w := by
  rw [algActN_scal_mul_trw N w s _ Q hQ]
  exact heckeInfty_mem_VN_trw N w hw m hm _ (actN_pScal_mem_VN_trw N w hw s hs Q hQ)

/-- For `w` even, `m ≥ 1`, and `m`, `s` prime to `N`, `[sI] T_m^∞` maps `IndT` into `IndT`. -/
theorem scalInfty_mem_IndT_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndT N w := by
  refine mem_IndT_of_trw N w _ (scalInfty_mem_VN_trw N w hw m hm s hs Q hQ.1) ?_
  obtain ⟨η, hη⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := PMEq.mul_left_trw (hk (pScal s)) hη
  have e : hk (pScal s) * ((1 - hk matT) * η) = (1 - hk matT) * (hk (pScal s) * η) := by
    rw [← mul_assoc, hk_pScal_mul_comm_trw s (1 - hk matT), mul_assoc]
  rw [e] at h1
  rw [← algActN_mul N w _ _ Q hQ.1, mul_assoc, algActN_pmEq N w hw h1 Q hQ.1,
    algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]

/-- `y ([sI] z) = [sI] (y z)`. -/
theorem scal_lc_trw (s : ℕ) (y z : HeckeAlg) :
    y * (hk (pScal s) * z) = hk (pScal s) * (y * z) := by
  rw [← mul_assoc, ← hk_pScal_mul_comm_trw s y, mul_assoc]

/-- `(y [sI]) z = [sI] (y z)`. -/
theorem scal_rc_trw (s : ℕ) (y z : HeckeAlg) :
    (y * hk (pScal s)) * z = hk (pScal s) * (y * z) := by
  rw [← hk_pScal_mul_comm_trw s y, mul_assoc]

/-- The identity
`(S - 1) [sI] ξ - [sI] T (S - 1) = -[sI] ((1 - S) ξ - T (1 - S) - (1 - T) η) - (1 - T) [sI] η`. -/
theorem intertwine_alg_trw (s : ℕ) (ξ T η : HeckeAlg) :
    (hk matS - 1) * (hk (pScal s) * ξ) - (hk (pScal s) * T) * (hk matS - 1) =
      -(hk (pScal s) * ((1 - hk matS) * ξ - T * (1 - hk matS) - (1 - hk matT) * η)) -
        (1 - hk matT) * (hk (pScal s) * η) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, scal_lc_trw]
  noncomm_ring

/-- For `w` even, `ξ` with property (A) for `m`, and `Q ∈ IndT`:
`(Q|[sI]T_m^∞)|(S - 1) = (Q|(S - 1))|[sI]ξ`. -/
theorem intertwine_trw (hw : Even w) (m : ℕ) (s : ℕ) (ξ : HeckeAlg) (hA : PropA m ξ)
    (Q : FunN N) (hQ : Q ∈ IndT N w) :
    algActN N w (hk matS - 1) (algActN N w (hk (pScal s) * heckeInfty m) Q) =
      algActN N w (hk (pScal s) * ξ) (algActN N w (hk matS - 1) Q) := by
  obtain ⟨η, hη⟩ := hA
  rw [← algActN_mul N w _ _ Q hQ.1, ← algActN_mul N w _ _ Q hQ.1]
  have h := intertwine_alg_trw s ξ (heckeInfty m) η
  have hD : hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * η) ∈ pmSpan := mul_mem_pmSpan_trw _ _ hη
  have h0 : algActN N w (hk (pScal s) * ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
      (1 - hk matT) * η)) Q = 0 := algActN_of_pmEq_zero_trw N w hw (by simpa [PMEq] using hD) Q hQ.1
  have h2 : algActN N w ((1 - hk matT) * (hk (pScal s) * η)) Q = 0 := by
    rw [algActN_mul N w _ _ Q hQ.1, IndT_one_sub_T_trw N w Q hQ, map_zero]
  have h3 := congrArg (fun x => algActN N w x Q) h
  simp only [algActN_sub_trw, algActN_neg_trw, LinearMap.sub_apply, LinearMap.neg_apply, h0, h2] at h3
  exact (sub_eq_zero.1 (by simpa using h3)).symm

end

end RamanujanPeterssonGeneral
