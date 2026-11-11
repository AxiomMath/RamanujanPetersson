module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundMu
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeInfty
public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux10

/-!
# The explicit formula for `bdryTr`

For `N ≥ 3`, even `w`, `m ≥ 1` and `s m` a unit mod `N`, the trace `bdryTr N w s m` of `[sI] T_m^∞`
on the `T`-invariant families `IndT N w` is `∑_{a ∣ m} (m/a) (s (m/a))^w muN N (s a) (s (m/a))`.

## Main results

* `bdryTr_eq`: `bdryTr N w s m = ∑_{a ∣ m} (m/a) (s (m/a))^w muN N (s a) (s (m/a))`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `N ≥ 3`, even `w`, `m ≥ 1` and `s m` a unit mod `N`,
`bdryTr N w s m = ∑_{a ∣ m} (m/a) (s (m/a))^w muN N (s a) (s (m/a))`. -/
theorem bdryTr_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (s m : ℕ) (hm : 1 ≤ m)
    (hs : IsUnit ((s * m : ℕ) : ZMod N)) :
    bdryTr N w s m =
      ∑ a ∈ m.divisors, ((m / a : ℕ) : ℂ) * (((s * (m / a) : ℕ) : ℂ)) ^ w *
        (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
  classical
  have hcop : (s * m).Coprime N := (ZMod.isUnit_iff_coprime (s * m) N).1 hs
  have hsc : s.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).1
  have hmc : m.Coprime N := (Nat.coprime_mul_iff_left.1 hcop).2
  have hg : ∀ Q ∈ IndT N w, algActN N w (hk (pScal s) * heckeInfty m) Q ∈ IndT N w := by
    intro Q hQ
    rw [algActN_mul N w _ _ Q hQ.1]
    exact IndT_heckeInfty_bdtr N w hw m hm hmc (IndT_pScal_bdtr N w hw s hsc hQ)
  unfold bdryTr
  rw [trace_IndT_bdtr N w _ hg (fB_bdtr N w s m) (fun c hc => rhoB_g_iota_bdtr N w s m hc)]
  have e1 : ∀ z : PVec N, fB_bdtr N w s m (projB_bdtr N (Pi.single z 1)) z =
      ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a)) (projB_bdtr N (Pi.single z 1)) z := by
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
      ∑ z : PVec N, ((s * (m / a) : ℕ) : ℂ) ^ w *
          pushB_bdtr N (MabB_bdtr s a b (m / a)) (projB_bdtr N (Pi.single z 1)) z =
        ((s * (m / a) : ℕ) : ℂ) ^ w * (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
    intro b _
    rw [← Finset.mul_sum, sum_proj_push_bdtr N hN]
    have h := sum_fixN_shift_bdtr N (s * a) (s * b) (s * (m / a)) hA
    have h' : ∑ k : ZMod N, (fixN N (MabB_bdtr s a b (m / a) * TnB_bdtr k.val) : ℂ) =
        (N : ℂ) * (muN N ((s * a : ℕ) : ℤ) ((s * (m / a) : ℕ) : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) h
      push_cast at this
      exact this
    rw [h']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end RamanujanPeterssonGeneral
