module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.XiSplit

/-!
# Kronecker–Hurwitz relation: `Ξ₊` as the support of `W` on `A N`

The map `xiPt (t, (a, b, c)) = (b, c, a, (t + b) / 2)` sends a reduced form `[a, b, c]` with
`b ≥ 0` and `4ac - b² = 4N - t²` to the tuple of the matrix `[[(t - b)/2, -c], [a, (t + b)/2]]`, of
trace `t` and determinant `N`. It is injective on `Ξ₊ = XiP N` and its image is the support of `W`
on `A N`, so that `∑_{(t, (a, b, c)) ∈ XiP N} wt b a c = ∑ᶠ x ∈ A N, W x` for `N ≥ 1`.

## Main definitions

* `KH.xiPt`: the map `(t, (a, b, c)) ↦ (b, c, a, (t + b) / 2)`.

## Main results

* `KH.xiPt_mem_A`: `xiPt` maps `XiP N` into `A N`.
* `KH.xiPt_injOn`: `xiPt` is injective on `XiP N`.
* `KH.XiP_sum`: `∑_{(t, (a, b, c)) ∈ XiP N} wt b a c = ∑ᶠ x ∈ A N, W x` for `N ≥ 1`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset Function

/-- `xiPt (t, (a, b, c)) = (p, q, k, j) = (b, c, a, (t + b) / 2)`; when `t + b` is even, this is
the tuple of the matrix `[[(t - b)/2, -c], [a, (t + b)/2]]` of trace `t`. -/
def xiPt (z : ℤ × ℤ × ℤ × ℤ) : Pt := ⟨z.2.2.1, z.2.2.2, z.2.1, (z.1 + z.2.2.1) / 2⟩

/-- `xiPt` maps `XiP N` into `A N`. -/
theorem xiPt_mem_A {N : ℕ} {z : ℤ × ℤ × ℤ × ℤ} (hz : z ∈ XiP N) : xiPt z ∈ A N := by
  obtain ⟨t, a, b, c⟩ := z
  obtain ⟨hz, _⟩ := mem_filter.1 hz
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only at hr he
  have hp := parity (N := N) he
  have := red_bounds hr
  refine ⟨by simp [xiPt]; omega, ?_⟩
  simp only [Pt.det, xiPt]
  obtain ⟨j, hj⟩ : ∃ j, t + b = 2 * j := ⟨(t + b) / 2, by omega⟩
  have hj' : (t + b) / 2 = j := by omega
  rw [hj']
  have : t = 2 * j - b := by omega
  subst this
  have h4 : 4 * (a * c - j * b + j ^ 2) = 4 * (N : ℤ) := by linear_combination he
  change a * c - j * b + j ^ 2 = N
  omega

/-- `xiPt` is injective on `XiP N`. -/
theorem xiPt_injOn (N : ℕ) : Set.InjOn xiPt (XiP N : Set (ℤ × ℤ × ℤ × ℤ)) := by
  rintro ⟨t, a, b, c⟩ hz ⟨t', a', b', c'⟩ hz' h
  have p1 := parity (N := N) (mem_Xi.1 (mem_filter.1 hz).1).2.2.2
  have p2 := parity (N := N) (mem_Xi.1 (mem_filter.1 hz').1).2.2.2
  simp only [xiPt, Pt.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at p1 p2
  have : t = t' := by omega
  subst this; subst h1; subst h2; subst h3; rfl

/-- For `N ≥ 1`, `∑_{(t, (a, b, c)) ∈ XiP N} wt b a c = ∑ᶠ x ∈ A N, W x`. -/
theorem XiP_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ z ∈ XiP N, wt z.2.2.1 z.2.1 z.2.2.2 = ∑ᶠ x ∈ A N, W x := by
  symm
  rw [finsum_mem_eq_sum_of_inter_support_eq W (t := (XiP N).image xiPt),
    sum_image (fun a ha b hb h => xiPt_injOn N ha hb h)]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨hk, hd⟩, hne⟩
      refine ⟨?_, hne⟩
      have hw := wt_ne_zero hne
      simp only [Pt.det] at hd
      rw [mem_coe, mem_image]
      refine ⟨(2 * x.j - x.p, (x.k, x.p, x.q)), ?_, ?_⟩
      · have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
        have ht2 : (2 * x.j - x.p) ^ 2 = 4 * (N : ℤ) - (4 * x.k * x.q - x.p ^ 2) := by
          rw [← hd]; ring
        have hD : 3 * x.k ≤ 4 * x.k * x.q - x.p ^ 2 := by nlinarith
        have hD3 : 3 * x.q ≤ 4 * x.k * x.q - x.p ^ 2 := by nlinarith
        have hDN : 4 * x.k * x.q - x.p ^ 2 ≤ 4 * (N : ℤ) := by nlinarith [sq_nonneg (2 * x.j - x.p)]
        have hT : (2 * x.j - x.p) ^ 2 ≤ 4 * (N : ℤ) := by nlinarith
        have hT' : |2 * x.j - x.p| ≤ 2 * N := by
          apply abs_le_of_sq_le_sq' _ (by omega) |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
          nlinarith
        have hTl := abs_le.1 hT'
        simp only [XiP, mem_filter, mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
        refine ⟨⟨hTl, ⟨⟨hk, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          ⟨hk, ?_, hw.2.2, ?_⟩, ?_⟩, hw.1⟩
        · rw [abs_of_nonneg hw.1]; exact hw.2.1
        · intro _; exact hw.1
        · rw [ht2]; ring
      · apply Pt.ext' <;> simp [xiPt]
    · rintro ⟨hx, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨xiPt_mem_A hz, hne⟩

end RamanujanPetersson.KH
