module

public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRel
public import RamanujanPetersson.Gamma0.Modular.Level.Trace
public import RamanujanPetersson.Gamma0.Modular.Level.Bound

/-!
# The trace of `heckeSeq` on `VMod`

For `N ≥ 3`, `w` even and a prime `p ∤ N`, the trace of
`heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` on `VMod N w` is
`-∑_{|t| ≤ 2pⁿ} h_w(t, pⁿ) ellN N p n t + bdryCombo N w p n`.

## Main results

* `trace_opV_pzT`: the trace of `[sI] T̃_m` on `VMod N w`.
* `trace_heckeSeq`: the trace of `heckeSeq` on `VMod N w`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `k ≥ 1`, `pzT k` is the Popa–Zagier element `pzElem k`. -/
lemma pzT_eq (k : ℕ) (hk1 : 1 ≤ k) : pzT k = pzElem k hk1 := by simp [pzT, hk1]

/-- `pScal 1 = 1`. -/
lemma pScal_one : pScal 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal]

/-- `HNs N s t n = 0` unless `t² < 4n`. -/
lemma HNs_eq_zero (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : ¬ t ^ 2 < 4 * n) :
    HNs N s t n = 0 := by
  have : (4 * (n : ℤ) - t ^ 2) ≤ 0 := by omega
  simp [HNs, Finset.Icc_eq_empty_of_lt (by omega : (4 * (n : ℤ) - t ^ 2) < 1)]

/-- For `N ≥ 3`, `w` even, and `m, s ≥ 1` prime to `N`:
`tr([sI] T̃_m | VMod N w) = s^w · (-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m) + nonEll N w s m`.
-/
lemma trace_opV_pzT (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) :
    LinearMap.trace ℂ (VMod N w) (opV N w (hk (pScal s) * pzT m)) =
      (s : ℂ) ^ w * -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N s t m : ℂ) + nonEll N w s m := by
  rw [pzT_eq m hm1]
  exact trace_opV N hN w hw m hm1 hm s hs1 hs _ (pzElem_supported m hm1) (pzElem_propA m hm1)
    (pzElem_propB m hm1) (pzElem_propC m hm1)

/-- For `N ≥ 3`, `w` even, and `m ≥ 1` prime to `N`:
`tr(T̃_m | VMod N w) = -∑_{|t| ≤ 2m} symTrace w t m · HNs N 1 t m + nonEll N w 1 m`. -/
lemma trace_opV_pzT_one (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m.Coprime N) :
    LinearMap.trace ℂ (VMod N w) (opV N w (pzT m)) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) * (HNs N 1 t m : ℂ) + nonEll N w 1 m := by
  have := trace_opV_pzT N hN w hw m hm1 hm 1 le_rfl (Nat.coprime_one_left N)
  rw [pScal_one, show hk (1 : Mat2) = 1 from map_one (MonoidAlgebra.of ℚ Mat2), one_mul] at this
  simpa using this

/-- For `p, m ≥ 1` and `pm ≤ P`, the sum over `|t| ≤ 2P` of `g(t) · p HNs N p (t/p) m`, restricted
to `p ∣ t`, is `∑_{|t'| ≤ 2m} g(pt') · p HNs N p t' m`. -/
lemma sum_reindex_p (N : ℕ) [NeZero N] (p m P : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) (hP : p * m ≤ P)
    (g : ℤ → ℂ) :
    ∑ t ∈ Finset.Icc (-(2 * P : ℤ)) (2 * P),
        g t * (if (p : ℤ) ∣ t then (p : ℂ) * (HNs N p (t / p) m : ℂ) else 0) =
      ∑ t' ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), g (p * t') * ((p : ℂ) * (HNs N p t' m : ℂ)) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp
  have hPm : (p : ℤ) * m ≤ P := by exact_mod_cast hP
  have hsub : (Finset.Icc (-(2 * m : ℤ)) (2 * m)).image (fun t' => (p : ℤ) * t') ⊆
      Finset.Icc (-(2 * P : ℤ)) (2 * P) := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_Icc] at ht ⊢
    obtain ⟨t', ⟨h1, h2⟩, rfl⟩ := ht
    constructor <;> nlinarith
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hp0 h)]
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hp0]
  · intro t ht hnt
    split_ifs with hd
    · obtain ⟨t', rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hp0, HNs_eq_zero]
      · simp
      · intro hlt
        apply hnt
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨t', ⟨?_, ?_⟩, rfl⟩
        · by_contra hc; push Not at hc
          have : (2 * (m : ℤ)) < -t' := by omega
          nlinarith
        · by_contra hc; push Not at hc
          nlinarith
    · simp

/-- `symTr (w + 2) q t = symTrace w t q`. -/
lemma symTr_eq (w q : ℕ) (t : ℤ) : symTr ((w : ℤ) + 2) q t = symTrace w t q := by
  simp [symTr]

/-- For `N ≥ 3`, `w` even, a prime `p ∤ N` and `n ≥ 1`, the trace of
`heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` on `VMod N w` is
`-∑_{|t| ≤ 2pⁿ} symTr (w + 2) pⁿ t · ellN N p n t + bdryCombo N w p n`. -/
lemma trace_heckeSeq (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace ℂ (VMod N w)
        (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n) =
      -∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ) + bdryCombo N w p n := by
  have hpc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have := trace_opV_pzT_one N hN w hw p hp1 hpc
    simp only [heckeSeq, bdryCombo, ellN, symTr_eq, pow_one]
    simp only [show ¬ (2 ≤ 1) by omega, and_false, ite_false, sub_zero]
    simpa using this
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp1
    have e1 := trace_opV_pzT_one N hN w hw (p ^ (k + 2)) (Nat.one_le_pow _ _ hp1)
      (Nat.Coprime.pow_left _ hpc)
    have e2 := trace_opV_pzT N hN w hw (p ^ k) hpk (Nat.Coprime.pow_left _ hpc) p hp1 hpc
    rw [heckeSeq_opV N w hw p hpN (k + 2) (by omega), map_sub, map_smul, e1]
    simp only [Nat.add_sub_cancel] 
    rw [e2]
    have hell : ∀ t : ℤ, (ellN N p (k + 2) t : ℂ) = (HNs N 1 t (p ^ (k + 2)) : ℂ) -
        if (p : ℤ) ∣ t then (p : ℂ) * (HNs N p (t / p) (p ^ k) : ℂ) else 0 := by
      intro t
      simp only [ellN, show 2 ≤ k + 2 by omega, and_true, Nat.add_sub_cancel]
      split_ifs <;> push_cast <;> simp
    simp only [hell, mul_sub, Finset.sum_sub_distrib, symTr_eq]
    have hre := sum_reindex_p N p (p ^ k) (p ^ (k + 2)) hp1 hpk (by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (by nlinarith))
      (fun t => (symTrace w t ((p ^ (k + 2) : ℕ) : ℤ) : ℂ))
    simp only [Nat.cast_pow] at hre e1 e2 ⊢
    rw [hre]
    simp only [bdryCombo, show 2 ≤ k + 2 by omega, ite_true, Nat.add_sub_cancel]
    have hs : ∀ t' : ℤ, (symTrace w ((p : ℤ) * t') ((p : ℤ) ^ (k + 2)) : ℂ) =
        (p : ℂ) ^ w * (symTrace w t' ((p : ℤ) ^ k) : ℂ) := by
      intro t'
      have := symTrace_mul_sq w (p : ℤ) t' ((p : ℤ) ^ k)
      rw [show ((p : ℤ) ^ 2 * (p : ℤ) ^ k) = (p : ℤ) ^ (k + 2) by ring] at this
      rw [this]; push_cast; ring
    simp only [hs, Finset.mul_sum, smul_eq_mul]
    have h3 : ∑ x ∈ Finset.Icc (-(2 * (p : ℤ) ^ k)) (2 * (p : ℤ) ^ k),
        (p : ℂ) ^ w * (symTrace w x ((p : ℤ) ^ k) : ℂ) * ((p : ℂ) * (HNs N p x (p ^ k) : ℂ)) =
        (p : ℂ) * ((p : ℂ) ^ w * ∑ x ∈ Finset.Icc (-(2 * (p : ℤ) ^ k)) (2 * (p : ℤ) ^ k),
          (symTrace w x ((p : ℤ) ^ k) : ℂ) * (HNs N p x (p ^ k) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3]
    ring

end RamanujanPeterssonGeneral
