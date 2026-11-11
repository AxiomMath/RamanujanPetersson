module

public import RamanujanPetersson.Nebentypus.ParityHeckeRel
public import RamanujanPetersson.Nebentypus.ParityNonEllDefs
public import RamanujanPetersson.Nebentypus.ParityDeuring
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeModuleAux

/-!
# The trace of `heckeSeq` on `VModParity`

For `N ≥ 3` and a prime `p ∤ N`, the trace of
`heckeSeq (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) p (w + 2) n` on `VModParity N w` is
`-∑_{|t| ≤ 2pⁿ} symTr (w + 2) pⁿ t · ellNParity N w p n t + bdryComboParity N w p n` for every
`n ≥ 1`.

## Main results

* `trace_opVParity_pzT`: the trace of `opVParity N w ([sI] pzT m)` on `VModParity N w`.
* `trace_heckeSeq_parity`: the trace of `heckeSeq` above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- For `N ≥ 3` and `m, s ≥ 1` coprime to `N`, the trace of `opVParity N w (hk (pScal s) * pzT m)`
on `VModParity N w` is
`-s^w ∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + nonEllParity N w s m`.
-/
lemma trace_opVParity_pzT
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s.Coprime N) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (hk (pScal s) * pzT m)) =
      (s : ℂ) ^ w *
        -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w s t m +
        nonEllParity N w s m := by
  rw [pzT_eq m hm1]
  exact trace_opVParity N hN w m hm1 hm s hs1 hs _
    (pzElem_supported m hm1)
    (pzElem_propA m hm1)
    (pzElem_propB m hm1)
    (pzElem_propC m hm1)

/-- For `N ≥ 3` and `m ≥ 1` coprime to `N`, the trace of `opVParity N w (pzT m)` on
`VModParity N w` is `-∑_{|t| ≤ 2m} symTrace w t m HNsParity N w 1 t m + nonEllParity N w 1 m`. -/
lemma trace_opVParity_pzT_one
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) :
    LinearMap.trace ℂ (VModParity N w)
        (opVParity N w (pzT m)) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
          (symTrace w t m : ℂ) *
            HNsParity N w 1 t m +
        nonEllParity N w 1 m := by
  have h := trace_opVParity_pzT N hN w m hm1 hm
    1 le_rfl (Nat.coprime_one_left N)
  rw [pScal_one,
    show hk (1 : Mat2) = 1 from
      map_one (MonoidAlgebra.of ℚ Mat2),
    one_mul] at h
  simpa using h

/-- For a prime `p`, `m ≥ 1` and `p m ≤ P`, the sum over `|t| ≤ 2P` of `g t` times
`p HNsParity N w p (t/p) m` (the term being `0` unless `p ∣ t`) equals the sum over `|t'| ≤ 2m` of
`g (p t') p HNsParity N w p t' m`. -/
lemma sum_reindex_p_parity
    (N : ℕ) [NeZero N] (w p m P : ℕ)
    [Fact p.Prime]
    (hp : 1 ≤ p) (hm : 1 ≤ m) (hP : p * m ≤ P)
    (g : ℤ → ℂ) :
    ∑ t ∈ Finset.Icc (-(2 * P : ℤ)) (2 * P),
        g t *
          (if (p : ℤ) ∣ t then
            (p : ℂ) *
              HNsParity N w p (t / p) m
          else 0) =
      ∑ t' ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
        g (p * t') *
          ((p : ℂ) * HNsParity N w p t' m) := by
  have hp0 : (p : ℤ) ≠ 0 := by
    exact_mod_cast (by omega : p ≠ 0)
  have hpos : (0 : ℤ) < p := by
    exact_mod_cast hp
  have hPm : (p : ℤ) * m ≤ P := by
    exact_mod_cast hP
  have hsub :
      (Finset.Icc (-(2 * m : ℤ)) (2 * m)).image
          (fun t' => (p : ℤ) * t') ⊆
        Finset.Icc (-(2 * P : ℤ)) (2 * P) := by
    intro t ht
    simp only [Finset.mem_image, Finset.mem_Icc] at ht ⊢
    obtain ⟨t', ⟨h1, h2⟩, rfl⟩ := ht
    constructor <;> nlinarith
  rw [← Finset.sum_subset hsub,
    Finset.sum_image
      (fun a _ b _ h => mul_left_cancel₀ hp0 h)]
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hp0]
  · intro t ht hnt
    split_ifs with hd
    · obtain ⟨t', rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hp0,
        HNsParity_eq_zero]
      · simp
      · by_contra hlt
        push Not at hlt
        apply hnt
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨t', ⟨?_, ?_⟩, rfl⟩
        · by_contra hc
          push Not at hc
          have : (2 * (m : ℤ)) < -t' := by omega
          nlinarith
        · by_contra hc
          push Not at hc
          nlinarith
    · simp

/-- For `N ≥ 3`, a prime `p ∤ N` and `n ≥ 1`, the trace of
`heckeSeq (opVParity N w (pzT p)) (opVParity N w (Dalg p w)) p (w + 2) n` on `VModParity N w` is
`-∑_{|t| ≤ 2pⁿ} symTr (w + 2) pⁿ t * ellNParity N w p n t + bdryComboParity N w p n`. -/
theorem trace_heckeSeq_parity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.trace ℂ (VModParity N w)
        (heckeSeq (opVParity N w (pzT p))
          (opVParity N w (Dalg p w)) p
          ((w : ℤ) + 2) n) =
      -∑ t ∈ Finset.Icc
          (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
          ellNParity N w p n t +
        bdryComboParity N w p n := by
  have hpc : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have ht :=
      trace_opVParity_pzT_one N hN w p hp1 hpc
    simp only [heckeSeq, bdryComboParity, ellNParity,
      symTr_add_two_eq_symTrace, pow_one]
    simp only [show ¬ (2 ≤ 1) by omega, and_false,
      ite_false, sub_zero]
    simpa using ht
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 :=
      ⟨n - 2, by omega⟩
    have hpj : 1 ≤ p ^ j :=
      Nat.one_le_pow _ _ hp1
    have e1 := trace_opVParity_pzT_one N hN w
      (p ^ (j + 2)) (Nat.one_le_pow _ _ hp1)
      (Nat.Coprime.pow_left _ hpc)
    have e2 := trace_opVParity_pzT N hN w
      (p ^ j) hpj (Nat.Coprime.pow_left _ hpc)
      p hp1 hpc
    rw [heckeSeq_opVParity N w p hpN
      (j + 2) (by omega), map_sub, map_smul, e1]
    simp only [Nat.add_sub_cancel]
    rw [e2]
    have hell : ∀ t : ℤ,
        ellNParity N w p (j + 2) t =
          HNsParity N w 1 t (p ^ (j + 2)) -
            if (p : ℤ) ∣ t then
              (p : ℂ) *
                HNsParity N w p (t / p) (p ^ j)
            else 0 := by
      intro t
      simp only [ellNParity,
        show 2 ≤ j + 2 by omega, and_true,
        Nat.add_sub_cancel]
    simp only [hell, mul_sub, Finset.sum_sub_distrib,
      symTr_add_two_eq_symTrace]
    have hre := sum_reindex_p_parity N w p
      (p ^ j) (p ^ (j + 2)) hp1 hpj
      (by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _
          (by nlinarith))
      (fun t =>
        (symTrace w t
          ((p ^ (j + 2) : ℕ) : ℤ) : ℂ))
    simp only [Nat.cast_pow] at hre e1 e2 ⊢
    rw [hre]
    simp only [bdryComboParity,
      show 2 ≤ j + 2 by omega, ite_true,
      Nat.add_sub_cancel]
    have hs : ∀ t' : ℤ,
        (symTrace w ((p : ℤ) * t')
            ((p : ℤ) ^ (j + 2)) : ℂ) =
          (p : ℂ) ^ w *
            (symTrace w t' ((p : ℤ) ^ j) : ℂ) := by
      intro t'
      have he := symTrace_mul_sq w
        (p : ℤ) t' ((p : ℤ) ^ j)
      rw [show
          (p : ℤ) ^ 2 * (p : ℤ) ^ j =
            (p : ℤ) ^ (j + 2) by ring]
        at he
      rw [he]
      push_cast
      ring
    simp only [hs, Finset.mul_sum, smul_eq_mul]
    have h3 :
        ∑ x ∈ Finset.Icc
            (-(2 * (p : ℤ) ^ j))
            (2 * (p : ℤ) ^ j),
          (p : ℂ) ^ w *
              (symTrace w x ((p : ℤ) ^ j) : ℂ) *
            ((p : ℂ) * HNsParity N w p x (p ^ j)) =
          (p : ℂ) *
            ((p : ℂ) ^ w *
              ∑ x ∈ Finset.Icc
                  (-(2 * (p : ℤ) ^ j))
                  (2 * (p : ℤ) ^ j),
                (symTrace w x ((p : ℤ) ^ j) : ℂ) *
                  HNsParity N w p x (p ^ j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h3]
    ring

end RamanujanPeterssonNebentypus
