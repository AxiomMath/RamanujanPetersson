module

public import RamanujanPetersson.Nebentypus.ParityTraceWWN
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWInd

/-!
# The action of `[sI] T_m^∞` on `IndTParity`

`IndTParity N w` is the kernel of `1 - T` on `VNParity N w`. For `m ≥ 1` and `s` coprime to `N`,
`[sI] T_m^∞` maps `IndTParity N w` into itself, and if `ξ` satisfies property (A) of Popa–Zagier,
then `S - 1` intertwines `[sI] T_m^∞` on `IndTParity N w` with `[sI] ξ`.

## Main results

* `mem_IndTParity_of`: an element of `VNParity N w` killed by `1 - T` lies in `IndTParity N w`.
* `scalInfty_mem_IndTParity`: `[sI] T_m^∞` maps `IndTParity N w` into itself.
* `intertwine_parity`: `(Q | [sI] T_m^∞) | (S - 1) = (Q | (S - 1)) | [sI] ξ` for
  `Q ∈ IndTParity N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- For `m` coprime to `N`, `T_m^∞ = heckeInfty m` maps `VNParity N w` into itself. -/
theorem heckeInfty_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w (heckeInfty m) Φ ∈ VNParity N w :=
  algActN_heckeInfty_mem_VNParity N w m hm Φ hΦ

/-- `actN N w matT Q = Q` for `Q ∈ IndTParity N w`. -/
theorem IndTParity_actN_T (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    actN N w matT Q = Q := by
  have h := hQ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] at h
  exact h

/-- `algActN N w (1 - hk matT) Q = 0` for `Q ∈ IndTParity N w`. -/
theorem IndTParity_one_sub_T (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (1 - hk matT) Q = 0 := by
  rw [algActN_one_sub_parity N w Q hQ.1,
    IndTParity_actN_T N w Q hQ, sub_self]

/-- An element of `VNParity N w` killed by `1 - T` lies in `IndTParity N w`. -/
theorem mem_IndTParity_of (Q : FunN N) (hV : Q ∈ VNParity N w)
    (h : algActN N w (1 - hk matT) Q = 0) :
    Q ∈ IndTParity N w := by
  refine ⟨hV, ?_⟩
  rw [algActN_one_sub_parity N w Q hV, sub_eq_zero] at h
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact h.symm

/-- For `m` and `s` coprime to `N`, `[sI] T_m^∞ = hk (pScal s) * heckeInfty m` maps `VNParity N w`
into itself. -/
theorem scalInfty_mem_VNParity (m : ℕ) (hm : m.Coprime N)
    (s : ℕ) (hs : s.Coprime N) (Q : FunN N)
    (hQ : Q ∈ VNParity N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ VNParity N w := by
  rw [algActN_scal_mul_parity N w s _ Q hQ]
  exact heckeInfty_mem_VNParity N w m hm _
    (actN_pScal_mem_VNParity_trw N w s hs Q hQ)

/-- For `m ≥ 1` and `s` coprime to `N`, `[sI] T_m^∞ = hk (pScal s) * heckeInfty m` maps
`IndTParity N w` into itself. -/
theorem scalInfty_mem_IndTParity (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N)
    (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndTParity N w := by
  refine mem_IndTParity_of N w _
    (scalInfty_mem_VNParity N w m hm s hs Q hQ.1) ?_
  obtain ⟨η, hη⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := PMEq.mul_left_trw (hk (pScal s)) hη
  have he : hk (pScal s) * ((1 - hk matT) * η) =
      (1 - hk matT) * (hk (pScal s) * η) := by
    rw [← mul_assoc, hk_pScal_mul_comm_trw s (1 - hk matT),
      mul_assoc]
  rw [he] at h1
  rw [← algActN_mul_parity N w _ _ Q hQ.1, mul_assoc,
    algActN_pmEq_parity N w h1 Q hQ.1,
    algActN_mul_parity N w _ _ Q hQ.1,
    IndTParity_one_sub_T N w Q hQ, map_zero]

/-- If `ξ` satisfies property (A) of Popa–Zagier, then for `Q ∈ IndTParity N w` the action of
`S - 1` on `Q | [sI] T_m^∞` equals the action of `[sI] ξ` on `Q | (S - 1)`. -/
theorem intertwine_parity (m s : ℕ) (ξ : HeckeAlg) (hA : PropA m ξ)
    (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    algActN N w (hk matS - 1)
        (algActN N w (hk (pScal s) * heckeInfty m) Q) =
      algActN N w (hk (pScal s) * ξ)
        (algActN N w (hk matS - 1) Q) := by
  obtain ⟨η, hη⟩ := hA
  rw [← algActN_mul_parity N w _ _ Q hQ.1,
    ← algActN_mul_parity N w _ _ Q hQ.1]
  have halg := intertwine_alg_trw s ξ (heckeInfty m) η
  have hD : hk (pScal s) *
      ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
        (1 - hk matT) * η) ∈ pmSpan :=
    mul_mem_pmSpan_trw _ _ hη
  have h0 : algActN N w
      (hk (pScal s) *
        ((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) -
          (1 - hk matT) * η)) Q = 0 :=
    algActN_of_pmEq_zero_parity N w
      (by simpa [PMEq] using hD) Q hQ.1
  have h2 : algActN N w
      ((1 - hk matT) * (hk (pScal s) * η)) Q = 0 := by
    rw [algActN_mul_parity N w _ _ Q hQ.1,
      IndTParity_one_sub_T N w Q hQ, map_zero]
  have h3 := congrArg (fun x => algActN N w x Q) halg
  simp only [algActN_sub_trw, algActN_neg_trw,
    LinearMap.sub_apply, LinearMap.neg_apply, h0, h2] at h3
  exact (sub_eq_zero.1 (by simpa using h3)).symm

end RamanujanPeterssonNebentypus
