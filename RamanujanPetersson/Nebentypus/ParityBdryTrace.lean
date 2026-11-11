module

public import RamanujanPetersson.Nebentypus.ParityBoundaryExact
public import RamanujanPetersson.Nebentypus.ParityTraceWInd
public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTr

/-!
# The trace of `[sI] T_m^∞` on `IndTParity`

Every value of an element of `IndTParity N w` is a constant polynomial, and taking constant terms
identifies `IndTParity N w` with the space `KBParity N w` of functions `c : (ZMod N)² → ℂ`
supported on the primitive vectors, invariant under the shear `y ↦ y · T`, and with
`c(-y) = (-1)^w c(y)`. The trace of an operator preserving `IndTParity N w` is computed on
`KBParity N w` with the projector `projBParity N w`, which averages over the shears and over
`y ↦ -y` against `(-1)^w`. For `N ≥ 3`, `m ≥ 1` and `s m` a unit mod `N`, this evaluates the trace
`bdryTrParity N w s m` of `[sI] T_m^∞` as
`∑_{a ∣ m} (m/a) (s (m/a))^w muNParity N w (s a) (s (m/a))`.

## Main definitions

* `KBParity N w`: the functions `c : (ZMod N)² → ℂ` supported on the primitive vectors with
  `c(y · T) = c(y)` and `c(-y) = (-1)^w c(y)`.
* `projBParity N w`: the projector onto `KBParity N w`.

## Main results

* `IndTParity_const`: every value of an element of `IndTParity N w` is a constant polynomial.
* `trace_IndTParity`: the trace on `IndTParity N w` of an operator `g`, in terms of an operator `f`
  on functions that agrees with `g` on constant terms.
* `bdryTrParity_eq`: the formula for `bdryTrParity N w s m` above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- The functions `c : PVec N → ℂ` that vanish at every `y` with `addOrderOf y ≠ N` and satisfy
`c (sigB_bdtr N 1 y) = c y` (invariance under `y ↦ y · T`) and `c (-y) = centralScalar w * c y`. -/
def KBParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FnB_bdtr N) where
  carrier := {c |
    (∀ y, addOrderOf y ≠ N → c y = 0) ∧
    (∀ y, c (sigB_bdtr N 1 y) = c y) ∧
    ∀ y, c (-y) = centralScalar w * c y}
  add_mem' {a b} ha hb :=
    ⟨fun y h => by simp [ha.1 y h, hb.1 y h],
      fun y => by simp [ha.2.1 y, hb.2.1 y],
      fun y => by simp [ha.2.2 y, hb.2.2 y, mul_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => by simp⟩
  smul_mem' r {a} ha :=
    ⟨fun y h => by simp [ha.1 y h],
      fun y => by simp [ha.2.1 y],
      fun y => by simp [ha.2.2 y]; ring⟩

open Classical in
/-- The projector onto `KBParity N w`: `c` is sent to the function equal at a primitive `y` to
`(2N)⁻¹ ∑_{k : ZMod N} (c (sigB_bdtr N k y) + centralScalar w * c (-sigB_bdtr N k y))`, and to `0`
at the other `y`. -/
def projBParity (N : ℕ) [NeZero N] (w : ℕ) :
    FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := if addOrderOf y = N then
    (1 / (2 * (N : ℂ))) *
      ∑ k : ZMod N,
        (c (sigB_bdtr N k y) +
          centralScalar w * c (-sigB_bdtr N k y))
    else 0
  map_add' a b := by
    ext y
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' r a := by
    ext y
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · simp [h]

/-- `projBParity N w c ∈ KBParity N w`. -/
theorem projBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    (c : FnB_bdtr N) : projBParity N w c ∈ KBParity N w := by
  classical
  refine ⟨fun y h => by simp [projBParity, h], fun y => ?_, fun y => ?_⟩
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk,
      addOrderOf_sigB_bdtr]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => ?_
    simp [sigB_sigB_bdtr]
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk,
      addOrderOf_neg]
    by_cases h : addOrderOf y = N
    · simp only [h, ite_true]
      rw [← mul_assoc, mul_comm (centralScalar w) (1 / (2 * (N : ℂ))),
        mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sigB_neg_bdtr, neg_neg]
      calc
        c (-sigB_bdtr N k y) + centralScalar w * c (sigB_bdtr N k y) =
            centralScalar w * c (sigB_bdtr N k y) +
              c (-sigB_bdtr N k y) *
                (centralScalar w * centralScalar w) := by
                  rw [centralScalar_mul_self, mul_one]
                  ring
        _ = centralScalar w *
              (c (sigB_bdtr N k y) +
                centralScalar w * c (-sigB_bdtr N k y)) := by ring
    · rw [ite_eq_right h, ite_eq_right h]
      simp

/-- An element of `KBParity N w` is invariant under every shear `sigB_bdtr N k`. -/
theorem KBParity_sig (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) (k : ZMod N)
    (y : PVec N) : c (sigB_bdtr N k y) = c y := by
  have hn : ∀ n : ℕ, c (sigB_bdtr N (n : ZMod N) y) = c y := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have he := sigB_sigB_bdtr N 1 (n : ZMod N) y
      rw [add_comm] at he
      push_cast
      rw [← he, hc.2.1, ih]
  simpa using hn k.val

/-- `projBParity N w` is the identity on `KBParity N w`. -/
theorem projBParity_of_mem (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    projBParity N w c = c := by
  classical
  ext y
  by_cases h : addOrderOf y = N
  · simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    simp only [KBParity_sig N w hc, hc.2.2, ← mul_assoc,
      centralScalar_mul_self, one_mul, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [projBParity, h, hc.1 y h]

/-- Every value `Q x` of an element `Q` of `IndTParity N w` is a constant polynomial. -/
theorem IndTParity_const (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) (x : PVec N) :
    Q x = C ((Q x).coeff 0) := by
  have hsig : ∀ z : PVec N, Q (sigB_bdtr N 1 z) =
      (Q z).comp (X + C (1 : ℂ)) := by
    intro z
    have h1 : actN N w matT Q = Q := by
      have ht := hQ.2
      simpa [sub_eq_zero] using ht
    have he := actN_matT_sig_bdtr N w Q z
    rw [h1] at he
    rw [he, polyActW_shift_bdtr w matT (by simp [matT])
      (by simp [matT]) (by simp [matT]) _ (hQ.1 z).1]
    simp [matT]
  have hn : ∀ n : ℕ,
      Q (sigB_bdtr N (n : ZMod N) x) =
        (Q x).comp (X + C (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have he := sigB_sigB_bdtr N 1 (n : ZMod N) x
      rw [add_comm] at he
      push_cast
      rw [← he, hsig, ih, comp_assoc]
      simp only [add_comp, X_comp, C_comp]
      congr 1
      simp only [map_natCast, C_add, add_assoc, C_1]
      rw [add_comm (1 : ℂ[X]) _]
  have he := hn N
  simp only [ZMod.natCast_self, sigB_zero_bdtr] at he
  exact const_of_comp_bdtr N (NeZero.ne N) _ he.symm

/-- `iotaB_bdtr N` maps `KBParity N w` into `IndTParity N w`. -/
theorem iotaBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    iotaB_bdtr N c ∈ IndTParity N w := by
  classical
  have hV : iotaB_bdtr N c ∈ VNParity N w := by
    intro v
    refine ⟨?_, fun h => by simp [iotaB_apply_bdtr, h], ?_⟩
    · rw [iotaB_apply_bdtr]
      split_ifs
      · exact mem_degreeLT.2
          ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos w))
      · exact zero_mem _
    · simp [iotaB_apply_bdtr, hc.2.2 v, centralScalar]
  rw [mem_IndTParity_iff]
  refine ⟨hV, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, y = sigB_bdtr N 1 x :=
    ⟨sigB_bdtr N (-1) y, by
      rw [sigB_sigB_bdtr]
      simp [sigB_zero_bdtr]⟩
  rw [actN_matT_sig_bdtr,
    polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT])
      (by simp [matT]) _ (hV x).1]
  simp only [iotaB_apply_bdtr, addOrderOf_sigB_bdtr, hc.2.1]
  split_ifs <;> simp

/-- `rhoB_bdtr N` maps `IndTParity N w` into `KBParity N w`. -/
theorem rhoBParity_mem (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) :
    rhoB_bdtr N Q ∈ KBParity N w := by
  refine ⟨fun y h => by simp [rhoB_apply_bdtr, (hQ.1 y).2.1 h],
    fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, Q y = C a :=
      ⟨_, IndTParity_const N w hQ y⟩
    have hs : Q (sigB_bdtr N 1 y) =
        (Q y).comp (X + C (1 : ℂ)) := by
      have h1 : actN N w matT Q = Q := by
        have ht := hQ.2
        simpa [sub_eq_zero] using ht
      have he := actN_matT_sig_bdtr N w Q y
      rw [h1] at he
      rw [he, polyActW_shift_bdtr w matT (by simp [matT])
        (by simp [matT]) (by simp [matT]) _ (hQ.1 y).1]
      simp [matT]
    simp [rhoB_apply_bdtr, hs, ha]
  · simp [rhoB_apply_bdtr, (hQ.1 y).2.2]

/-- `iotaB_bdtr N (rhoB_bdtr N Q) = Q` for `Q ∈ IndTParity N w`. -/
theorem iotaB_rhoBParity (N : ℕ) [NeZero N] (w : ℕ)
    {Q : FunN N} (hQ : Q ∈ IndTParity N w) :
    iotaB_bdtr N (rhoB_bdtr N Q) = Q := by
  classical
  funext y
  by_cases hy : addOrderOf y = N
  · simp only [iotaB_apply_bdtr, hy, ite_true, rhoB_apply_bdtr]
    exact (IndTParity_const N w hQ y).symm
  · simp [iotaB_apply_bdtr, hy, (hQ.1 y).2.1 hy]

/-- `iotaB_bdtr N` is injective on `KBParity N w`. -/
theorem iotaBParity_inj (N : ℕ) [NeZero N] (w : ℕ)
    {c c' : FnB_bdtr N} (hc : c ∈ KBParity N w)
    (hc' : c' ∈ KBParity N w)
    (h : iotaB_bdtr N c = iotaB_bdtr N c') : c = c' := by
  classical
  ext y
  by_cases hy : addOrderOf y = N
  · have he := congrFun h y
    simpa [iotaB_apply_bdtr, hy] using he
  · rw [hc.1 y hy, hc'.1 y hy]

/-- Let `g` preserve `IndTParity N w`, and let `f` satisfy `rhoB_bdtr N (g (iotaB_bdtr N c)) = f c`
for every `c ∈ KBParity N w`. Then the trace of `g` on `IndTParity N w` is
`∑_z f (projBParity N w (Pi.single z 1)) z`. -/
theorem trace_IndTParity (N : ℕ) [NeZero N] (w : ℕ)
    (g : FunN N →ₗ[ℂ] FunN N)
    (hg : ∀ Q ∈ IndTParity N w, g Q ∈ IndTParity N w)
    (f : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N)
    (hρ : ∀ c ∈ KBParity N w,
      rhoB_bdtr N (g (iotaB_bdtr N c)) = f c) :
    LinearMap.trace ℂ (IndTParity N w)
        (restrictOp (IndTParity N w) g) =
      ∑ z : PVec N, f (projBParity N w (Pi.single z 1)) z := by
  classical
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (IndTParity N w) :=
    Submodule.finiteDimensional_of_le (fun _ h => h.1)
  have hK : ∀ c ∈ KBParity N w,
      f c ∈ KBParity N w ∧
        g (iotaB_bdtr N c) = iotaB_bdtr N (f c) := by
    intro c hc
    have h1 := hg _ (iotaBParity_mem N w hc)
    refine ⟨?_, ?_⟩
    · rw [← hρ c hc]
      exact rhoBParity_mem N w h1
    · rw [← hρ c hc, iotaB_rhoBParity N w h1]
  let e : KBParity N w ≃ₗ[ℂ] IndTParity N w := LinearEquiv.ofBijective
    (LinearMap.codRestrict (IndTParity N w)
      ((iotaB_bdtr N).comp (KBParity N w).subtype)
      (fun c => iotaBParity_mem N w c.2))
    ⟨fun a b h => Subtype.ext
        (iotaBParity_inj N w a.2 b.2 (congrArg Subtype.val h)),
      fun q => ⟨⟨rhoB_bdtr N q, rhoBParity_mem N w q.2⟩,
        Subtype.ext (iotaB_rhoBParity N w q.2)⟩⟩
  have he : ∀ c : KBParity N w,
      (e c : FunN N) = iotaB_bdtr N c := fun c => rfl
  let fK : KBParity N w →ₗ[ℂ] KBParity N w :=
    f.restrict (fun c hc => (hK c hc).1)
  have hres : restrictOp (IndTParity N w) g = e.conj fK := by
    apply LinearMap.ext
    intro q
    obtain ⟨c, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply_apply]
    simp only [restrictOp, dite_eq_left hg]
    apply Subtype.ext
    simp only [LinearMap.restrict_coe_apply, he]
    rw [(hK c c.2).2, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, LinearMap.trace_conj']
  have hfp : ∀ x, (f ∘ₗ projBParity N w) x ∈ KBParity N w :=
    fun x => (hK _ (projBParity_mem N w x)).1
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem
    (KBParity N w) (f ∘ₗ projBParity N w) hfp
  have h3 : (f ∘ₗ projBParity N w).restrict (fun x _ => hfp x) = fK := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    simp [fK, projBParity_of_mem N w c.2]
  rw [h3] at h2
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basisFun ℂ (PVec N)), Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- For `c ∈ KBParity N w`, the constant terms of
`algActN N w (hk (pScal s) * heckeInfty m) (iotaB_bdtr N c)` are `fB_bdtr N w s m c`. -/
theorem rhoB_g_iota_Parity (N : ℕ) [NeZero N] (w s m : ℕ)
    {c : FnB_bdtr N} (hc : c ∈ KBParity N w) :
    rhoB_bdtr N
        (algActN N w (hk (pScal s) * heckeInfty m)
          (iotaB_bdtr N c)) =
      fB_bdtr N w s m c := by
  rw [pScal_mul_heckeInfty_bdtr, algActN_sum, LinearMap.sum_apply,
    map_sum, fB_bdtr, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algActN_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algActN_hk]
  classical
  ext y
  rw [rhoB_apply_bdtr, actN_apply, finset_sum_coeff]
  simp only [iotaB_apply_bdtr]
  have hsupp : ∀ x : PVec N,
      (polyActW w (MabB_bdtr s a b (m / a))
        (if addOrderOf x = N then C (c x) else 0)).coeff 0 =
      (((s * (m / a) : ℕ) : ℂ) ^ w) * c x := by
    intro x
    by_cases hx : addOrderOf x = N
    · rw [ite_eq_left hx, polyActW_C_upper_bdtr w _
        (by simp [MabB_bdtr]), coeff_C_zero]
      rw [mul_comm]
      rfl
    · rw [ite_eq_right hx, hc.1 x hx]
      simp
  simp only [hsupp, pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rfl

open Classical in
/-- `∑_z pushB_bdtr N M (projBParity N w (Pi.single z 1)) z` is
`(1/N) ∑_{k : ZMod N} fixNParity N w (M * TnB_bdtr k.val)`, where `TnB_bdtr j = T^(-j)`. -/
theorem sum_projBParity_push (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    ∑ z : PVec N,
        pushB_bdtr N M (projBParity N w (Pi.single z 1)) z =
      (1 / (N : ℂ)) *
        ∑ k : ZMod N,
          fixNParity N w (M * TnB_bdtr k.val) := by
  simp only [pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ F : PVec N → PVec N → ℂ,
      ∑ z : PVec N,
          ∑ x ∈ Finset.univ.filter (fun x => rowAct N x M = z), F z x =
        ∑ x : PVec N, F (rowAct N x M) x := by
    intro F
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  rw [h1 (fun z x => projBParity N w (Pi.single z 1) x)]
  simp only [projBParity, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  have h2 : ∀ x : PVec N,
      (if addOrderOf x = N then
        (1 / (2 * (N : ℂ))) * ∑ k : ZMod N,
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
       else 0) =
      ∑ k : ZMod N, (1 / (2 * (N : ℂ))) *
        (if addOrderOf x = N then
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
         else 0) := by
    intro x
    by_cases hx : addOrderOf x = N
    · simp [hx, Finset.mul_sum]
    · simp [hx]
  simp only [h2]
  rw [Finset.sum_comm]
  have hcount : ∀ k : ZMod N,
      (∑ x : PVec N,
        if addOrderOf x = N then
          ((if sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0) +
            centralScalar w *
              (if -sigB_bdtr N k x = rowAct N x M then (1 : ℂ) else 0))
        else 0) =
      (fixNPos N (M * TnB_bdtr k.val) : ℂ) +
        centralScalar w *
          (fixNNeg N (M * TnB_bdtr k.val) : ℂ) := by
    intro k
    have e1 : ∀ x : PVec N,
        (sigB_bdtr N k x = rowAct N x M) ↔
          rowAct N x (M * TnB_bdtr k.val) = x := by
      intro x
      rw [rowAct_mul, eq_comm, eq_sig_iff_bdtr]
    have e2 : ∀ x : PVec N,
        (-sigB_bdtr N k x = rowAct N x M) ↔
          rowAct N x (M * TnB_bdtr k.val) = -x := by
      intro x
      rw [rowAct_mul, eq_comm, ← sigB_neg_bdtr, eq_sig_iff_bdtr]
    simp only [e1, e2]
    have hsum :
        (∑ x : PVec N,
            if addOrderOf x = N then
              (if rowAct N x (M * TnB_bdtr k.val) = x then (1 : ℂ) else 0) +
                centralScalar w *
                  (if rowAct N x (M * TnB_bdtr k.val) = -x then (1 : ℂ) else 0)
            else 0) =
          (∑ x : PVec N,
              if addOrderOf x = N ∧
                  rowAct N x (M * TnB_bdtr k.val) = x then (1 : ℂ) else 0) +
            centralScalar w *
              ∑ x : PVec N,
                if addOrderOf x = N ∧
                    rowAct N x (M * TnB_bdtr k.val) = -x then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases ho : addOrderOf x = N <;>
        by_cases hp : rowAct N x (M * TnB_bdtr k.val) = x <;>
        by_cases hn : rowAct N x (M * TnB_bdtr k.val) = -x <;>
        simp [ho, hp, hn]
    rw [hsum]
    unfold fixNPos fixNNeg fixNDir
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    simp only [Finset.sum_filter, Finset.mem_univ, true_and, ite_true]
  simp_rw [← Finset.mul_sum, hcount]
  simp only [fixNParity]
  rw [← Finset.sum_div]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- If `A` is a unit mod `N`, then
`∑_{k : ZMod N} fixNParity N w ([[A, B], [0, D]] * TnB_bdtr k.val) = N muNParity N w A D`. -/
theorem sum_fixNParity_shift (N : ℕ) [NeZero N] (w : ℕ)
    (A B D : ℕ) (hA : IsUnit (A : ZMod N)) :
    ∑ k : ZMod N,
        fixNParity N w
          (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) =
      N * muNParity N w (A : ℤ) (D : ℤ) := by
  have step1 : ∀ k : ZMod N,
      fixNParity N w
          (!![(A : ℤ), (B : ℤ); 0, (D : ℤ)] * TnB_bdtr k.val) =
        fixNParity N w
          !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ);
            0, (D : ℤ)] := by
    intro k
    apply fixNParity_congr N w
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matN, TnB_bdtr, Matrix.mul_apply, Fin.sum_univ_two,
        ZMod.natCast_zmod_val] <;> ring
  simp_rw [step1]
  have hbij : Function.Bijective
      (fun k : ZMod N => (B : ZMod N) - k * A) := by
    apply Finite.injective_iff_bijective.1
    intro k k' h
    simp only [sub_right_inj] at h
    exact (hA.mul_left_inj).1 h
  rw [Fintype.sum_bijective _ hbij
    (fun k => fixNParity N w
      !![(A : ℤ), ((((B : ZMod N) - k * A).val : ℕ) : ℤ); 0, (D : ℤ)])
    (fun r : ZMod N => fixNParity N w
      !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)]) (fun k => rfl)]
  have hreindex :
      ∑ r : ZMod N,
          fixNParity N w
            !![(A : ℤ), ((r.val : ℕ) : ℤ); 0, (D : ℤ)] =
        ∑ b ∈ Finset.range N,
          fixNParity N w
            !![(A : ℤ), ((b : ℕ) : ℤ); 0, (D : ℤ)] := by
    refine Finset.sum_nbij' (fun r : ZMod N => r.val)
      (fun b : ℕ => (b : ZMod N)) ?_ ?_ ?_ ?_ ?_
    · intro r _
      exact Finset.mem_range.2 (ZMod.val_lt r)
    · intro b _
      exact Finset.mem_univ _
    · intro r _
      simp
    · intro b hb
      exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hb)
    · intro r _
      rfl
  rw [hreindex]
  unfold muNParity
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- For `N ≥ 3`, `m ≥ 1` and `s m` a unit mod `N`,
`bdryTrParity N w s m = ∑_{a ∣ m} (m/a) (s (m/a))^w muNParity N w (s a) (s (m/a))`. -/
theorem bdryTrParity_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    bdryTrParity N w s m =
      ∑ a ∈ m.divisors,
        ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
          muNParity N w ((s * a : ℕ) : ℤ)
            ((s * (m / a) : ℕ) : ℤ) := by
  classical
  have hcop : (s * m).Coprime N :=
    (ZMod.isUnit_iff_coprime (s * m) N).1 hs
  have hsc : s.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).1
  have hmc : m.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).2
  have hg : ∀ Q ∈ IndTParity N w,
      algActN N w (hk (pScal s) * heckeInfty m) Q ∈
        IndTParity N w :=
    fun Q hQ => scalInfty_mem_IndTParity N w m hm hmc s hsc Q hQ
  unfold bdryTrParity
  rw [trace_IndTParity N w _ hg (fB_bdtr N w s m)
    (fun c hc => rhoB_g_iota_Parity N w s m hc)]
  have e1 : ∀ z : PVec N,
      fB_bdtr N w s m (projBParity N w (Pi.single z 1)) z =
        ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
          ((s * (m / a) : ℕ) : ℂ) ^ w *
            pushB_bdtr N (MabB_bdtr s a b (m / a))
              (projBParity N w (Pi.single z 1)) z := by
    intro z
    simp [fB_bdtr, LinearMap.sum_apply, Finset.sum_apply]
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  have hadvd : a ∣ m := Nat.dvd_of_mem_divisors ha
  have hA : IsUnit (((s * a : ℕ)) : ZMod N) := by
    refine isUnit_of_dvd_unit ?_ hs
    exact Nat.cast_dvd_cast (Nat.mul_dvd_mul_left s hadvd)
  have hterm : ∀ b ∈ Finset.range (m / a),
      ∑ z : PVec N,
        ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a))
            (projBParity N w (Pi.single z 1)) z =
      ((s * (m / a) : ℕ) : ℂ) ^ w *
        muNParity N w ((s * a : ℕ) : ℤ)
          ((s * (m / a) : ℕ) : ℤ) := by
    intro b _
    rw [← Finset.mul_sum, sum_projBParity_push N w]
    have he := sum_fixNParity_shift N w (s * a) (s * b)
      (s * (m / a)) hA
    simp only [MabB_bdtr]
    rw [he]
    have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

end RamanujanPeterssonNebentypus
