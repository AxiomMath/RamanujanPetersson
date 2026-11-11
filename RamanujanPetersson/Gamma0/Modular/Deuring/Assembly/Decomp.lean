module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Torsion
public import RamanujanPetersson.Modular.TraceCount

/-!
# Grouping ordinary equations by trace and index

Let `q = pⁿ`. Every Weierstrass equation `a ∈ F_q⁵` with `Δ ≠ 0` and `p ∤ a_W` has `|a_W| ≤ 2q`,
its index `f = endIndexW W ≥ 1` satisfies `f² ∣ 4q - a_W²`, and, for `p ∤ N`, its number of points
of exact order `N` is `fixPlus N (ordMat a_W q f)`. A sum over these equations therefore regroups
as a sum over the pairs `(t, f)`, weighted by `ellCount t f`.

## Main results

* `sum_ord_eq_sum_ellCount`: `∑_a g(a_W) levelPointCount W N` equals
  `∑_{p ∤ t} ∑_{f² ∣ 4q - t²} g(t) fixPlus N (ordMat t q f) ellCount t f`.
* `card_ord_eq_sum_ellCount`: the number of these equations is
  `∑_{p ∤ t} ∑_{f² ∣ 4q - t²} ellCount t f`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

private lemma isElliptic_of_delta {F : Type*} [Field F] (a : Fin 5 → F)
    (h : (weierstrassOfCoeffs a).Δ ≠ 0) : (weierstrassOfCoeffs a).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr h⟩

/-- The sum of `H a_W (endIndexW W)` over the equations `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∤ a_W`
equals the sum over `|t| ≤ 2pⁿ` with `p ∤ t` and over `1 ≤ f ≤ 4pⁿ - t²` with `f² ∣ 4pⁿ - t²` of
`H t f * ellCount (GaloisField p n) t f`. -/
private lemma sum_ord_regroup (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) {R : Type*}
    [CommSemiring R] (H : ℤ → ℕ → R) :
    ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        H (traceFrob (weierstrassOfCoeffs a)) (endIndexW (weierstrassOfCoeffs a)) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          H t f * (ellCount (GaloisField p n) t f : R) := by
  classical
  set S : Finset (Fin 5 → GaloisField p n) := (univ : Finset (Fin 5 → GaloisField p n)).filter
        (fun a => (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    with hS
  set T : Finset (Σ _ : ℤ, ℕ) := ((Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter
      (fun t => ¬ (p : ℤ) ∣ t)).sigma
    (fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
      (fun f => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2))
    with hT
  let key : (Fin 5 → GaloisField p n) → (Σ _ : ℤ, ℕ) := fun a =>
    ⟨traceFrob (weierstrassOfCoeffs a), endIndexW (weierstrassOfCoeffs a)⟩
  have hmaps : ∀ a ∈ S, key a ∈ T := by
    intro a ha
    simp only [hS, mem_filter, mem_univ, true_and] at ha
    haveI := isElliptic_of_delta a ha.1
    obtain ⟨h1, h2, h3, -⟩ := endIndexW_spec p n hn (weierstrassOfCoeffs a) ha.2
    have habs := abs_le.mp (abs_traceFrob_le (weierstrassOfCoeffs a))
    have hc : (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]; push_cast; rfl
    have hle : ((endIndexW (weierstrassOfCoeffs a) : ℕ) : ℤ) ≤
        4 * (p : ℤ) ^ n - traceFrob (weierstrassOfCoeffs a) ^ 2 := by
      have := Int.le_of_dvd h3 h2
      have h0 : (endIndexW (weierstrassOfCoeffs a) : ℤ) ≤ (endIndexW (weierstrassOfCoeffs a) : ℤ) ^ 2 := by
        nlinarith
      omega
    simp only [hT, key, mem_sigma, mem_filter, mem_Icc]
    refine ⟨⟨⟨?_, ?_⟩, ha.2⟩, ⟨?_, ?_⟩, h2⟩
    · omega
    · omega
    · exact h1
    · omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := hk
  simp only [hT, mem_sigma, mem_filter, mem_Icc] at hk'
  rw [Finset.sum_congr rfl (g := fun _ => H k.1 k.2)]
  · simp only [sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 2
    unfold ellCount
    congr 1
    ext a
    simp only [hS, mem_filter, mem_univ, true_and, key]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have := Sigma.mk.inj_iff.mp h2
      exact ⟨h1, this.1, by simpa using this.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, by rw [h2]; exact hk'.1.2⟩, ?_⟩
      ext
      · exact h2
      · simp [h3]
  · intro a ha
    simp only [mem_filter] at ha
    rw [← ha.2]

/-- For `p ∤ N` and `g : ℤ → ℤ`, the sum over the `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∤ a_W` of
`g a_W * levelPointCount W N` equals the sum over `|t| ≤ 2pⁿ` with `p ∤ t` and over the natural
numbers `1 ≤ f ≤ 4pⁿ - t²` with `f² ∣ 4pⁿ - t²` of
`g t * fixPlus N (ordMat t (p ^ n) f) * ellCount (GaloisField p n) t f`; here `W` is the curve of
`a` and `a_W = traceFrob W`. -/
theorem sum_ord_eq_sum_ellCount (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (N : ℕ) [NeZero N]
    (hpN : ¬ p ∣ N) (g : ℤ → ℤ) :
    ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) * (ellCount (GaloisField p n) t f : ℤ) := by
  classical
  refine Eq.trans (Finset.sum_congr rfl (g := fun a => (fun t f => g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ)) (traceFrob (weierstrassOfCoeffs a)) (endIndexW (weierstrassOfCoeffs a))) ?_) ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    haveI := isElliptic_of_delta a ha.1
    simp only
    rw [levelPointCount_eq_fixPlus p n hn N hpN (weierstrassOfCoeffs a) ha.2]
  · rw [sum_ord_regroup p n hn (fun t f => g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ))]

/-- The number of `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∤ a_W` is the sum over `|t| ≤ 2pⁿ` with `p ∤ t`
and over the natural numbers `1 ≤ f ≤ 4pⁿ - t²` with `f² ∣ 4pⁿ - t²` of
`ellCount (GaloisField p n) t f`. -/
theorem card_ord_eq_sum_ellCount (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    #{a : Fin 5 → GaloisField p n |
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)} =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
        ∑ f ∈ Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat with ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
          ellCount (GaloisField p n) t f := by
  classical
  have := sum_ord_regroup p n hn (R := ℕ) (fun _ _ => 1)
  simpa using this

end RamanujanPeterssonGeneral
