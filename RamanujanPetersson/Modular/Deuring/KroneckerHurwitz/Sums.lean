module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Omega
public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Arith

/-!
# Kronecker–Hurwitz relation: evaluating the root and `j = 0` sums

For `N ≥ 1`, the roots `R N` and the tuples `Z N` with `j = 0` are parametrised by a positive
divisor `g` of `N` and an integer `p` (`rootPt`, `zPt`), so that their weight sums become finite
sums over `g ∈ Dv N` and `p ∈ [-N, N]`. The total weight of `A N` is
`∑ᶠ x ∈ A N, W x = ∑_{g ∈ Dv N} Fg g (N / g)`.

## Main definitions

* `KH.Dv`: the positive divisors of `N`, as integers.
* `KH.rootPt`: the parametrisation `(g, p) ↦ (p, p - g + N / g, g, g)` of the roots.
* `KH.zPt`: the parametrisation `(g, p) ↦ (p, N / g, g, 0)` of `Z N`.

## Main results

* `KH.R_sum`: `∑ᶠ x ∈ R N, kf x = ∑_{g ∈ Dv N} ∑_{p ∈ [-N, N]} kap p (p - g + N / g) g`.
* `KH.Z_sum`: `∑ᶠ x ∈ Z N, W x = ∑_{g ∈ Dv N} ∑_{p ∈ [-N, N]} wt p g (N / g)`.
* `KH.A_sum`: `∑ᶠ x ∈ A N, W x = ∑_{g ∈ Dv N} Fg g (N / g)`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset Function

/-- The positive divisors of `N`, as integers. -/
def Dv (N : ℕ) : Finset ℤ := (Nat.divisors N).image (Nat.cast : ℕ → ℤ)

/-- For `N ≠ 0`, `g ∈ Dv N ↔ 0 < g ∧ g ∣ N`. -/
theorem mem_Dv {N : ℕ} (hN : N ≠ 0) {g : ℤ} : g ∈ Dv N ↔ 0 < g ∧ g ∣ (N : ℤ) := by
  simp only [Dv, mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨n, ⟨hn, _⟩, rfl⟩
    exact ⟨by have := Nat.pos_of_dvd_of_pos hn (Nat.pos_of_ne_zero hN); exact_mod_cast this,
      Int.natCast_dvd_natCast.2 hn⟩
  · rintro ⟨hg, hd⟩
    lift g to ℕ using hg.le
    exact ⟨g, ⟨Int.natCast_dvd_natCast.1 hd, hN⟩, rfl⟩

/-- For `N ≠ 0`, every `g ∈ Dv N` satisfies `g ≤ N`. -/
theorem Dv_le {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : g ≤ N := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  exact Int.le_of_dvd (by omega) h2

/-- `rootPt N (g, p) = (p, p - g + N / g, g, g)`; as `g` runs over `Dv N` and `p` over `ℤ`, these
are exactly the roots `R N`. -/
def rootPt (N : ℕ) (x : ℤ × ℤ) : Pt := ⟨x.2, x.2 - x.1 + (N : ℤ) / x.1, x.1, x.1⟩

/-- `zPt N (g, p) = (p, N / g, g, 0)`; as `g` runs over `Dv N` and `p` over `ℤ`, these are exactly
the tuples of `Z N`. -/
def zPt (N : ℕ) (x : ℤ × ℤ) : Pt := ⟨x.2, (N : ℤ) / x.1, x.1, 0⟩

/-- `rootPt N` is injective. -/
theorem rootPt_injOn (N : ℕ) : Injective (rootPt N) := by
  intro x y h
  simp only [rootPt, Pt.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.1

/-- `zPt N` is injective. -/
theorem zPt_injOn (N : ℕ) : Injective (zPt N) := by
  intro x y h
  simp only [zPt, Pt.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.1

/-- For `N ≥ 1`, `∑ᶠ x ∈ R N, kf x = ∑_{g ∈ Dv N} ∑_{p ∈ [-N, N]} kap p (p - g + N / g) g`. -/
theorem R_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ R N, kf x =
      ∑ g ∈ Dv N, ∑ p ∈ Icc (-(N : ℤ)) N, kap p (p - g + (N : ℤ) / g) g := by
  have hN0 : N ≠ 0 := by omega
  rw [finsum_mem_eq_sum_of_inter_support_eq kf
    (t := (Dv N ×ˢ Icc (-(N : ℤ)) N).image (rootPt N)),
    sum_image (fun a _ b _ h => rootPt_injOn N h), sum_product]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨⟨hk, hj, hd⟩, hkj⟩, hne⟩
      refine ⟨?_, hne⟩
      have hc := kap_ne_zero hne
      simp only [Pt.det] at hd
      have hdv : x.k ∣ (N : ℤ) := ⟨x.q - x.p + x.k, by rw [← hd, hkj]; ring⟩
      have hkN : x.k ≤ N := Int.le_of_dvd (by omega) hdv
      have hq : x.q = x.p - x.k + (N : ℤ) / x.k := by
        have : (N : ℤ) / x.k = x.q - x.p + x.k := by
          rw [← hd, hkj]
          rw [show x.j * x.q - x.j * x.p + x.j ^ 2 = x.j * (x.q - x.p + x.j) by ring]
          exact Int.mul_ediv_cancel_left _ (by omega)
        omega
      have hmN : (N : ℤ) / x.k ≤ N := Int.ediv_le_self _ (by omega)
      have hm1 : 1 ≤ (N : ℤ) / x.k := by
        have : (N : ℤ) / x.k = x.q - x.p + x.k := by
          rw [← hd, hkj]
          rw [show x.j * x.q - x.j * x.p + x.j ^ 2 = x.j * (x.q - x.p + x.j) by ring]
          exact Int.mul_ediv_cancel_left _ (by omega)
        have h3 : 0 < x.q - x.p + x.k := by nlinarith
        omega
      rw [mem_coe, mem_image]
      refine ⟨(x.k, x.p), ?_, ?_⟩
      · simp only [mem_product, mem_Icc]
        exact ⟨(mem_Dv hN0).2 ⟨hk, hdv⟩, by omega, by omega⟩
      · apply Pt.ext' <;> simp [rootPt] <;> omega
    · rintro ⟨hx, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := hx
      rw [mem_product] at hgp
      obtain ⟨hg, hp⟩ := hgp
      obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
      refine ⟨⟨hg0, hg0, ?_⟩, rfl⟩
      simp only [Pt.det, rootPt]
      have : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
      linear_combination this

/-- For `N ≥ 1`, `∑ᶠ x ∈ Z N, W x = ∑_{g ∈ Dv N} ∑_{p ∈ [-N, N]} wt p g (N / g)`. -/
theorem Z_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ Z N, W x = ∑ g ∈ Dv N, ∑ p ∈ Icc (-(N : ℤ)) N, wt p g ((N : ℤ) / g) := by
  have hN0 : N ≠ 0 := by omega
  rw [finsum_mem_eq_sum_of_inter_support_eq W
    (t := (Dv N ×ˢ Icc (-(N : ℤ)) N).image (zPt N)), sum_image (fun a _ b _ h => zPt_injOn N h),
    sum_product]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨hk, hj, hd⟩, hne⟩
      refine ⟨?_, hne⟩
      have hc := wt_ne_zero hne
      simp only [Pt.det, hj] at hd
      have hdv : x.k ∣ (N : ℤ) := ⟨x.q, by rw [← hd]; ring⟩
      have hkN : x.k ≤ N := Int.le_of_dvd (by omega) hdv
      have hq : x.q = (N : ℤ) / x.k := by
        rw [← hd]
        rw [show x.k * x.q - 0 * x.p + 0 ^ 2 = x.k * x.q by ring]
        exact (Int.mul_ediv_cancel_left _ (by omega)).symm
      rw [mem_coe, mem_image]
      refine ⟨(x.k, x.p), ?_, ?_⟩
      · simp only [mem_product, mem_Icc]
        exact ⟨(mem_Dv hN0).2 ⟨hk, hdv⟩, by omega, by omega⟩
      · apply Pt.ext' <;> simp [zPt] <;> omega
    · rintro ⟨hx, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := hx
      rw [mem_product] at hgp
      obtain ⟨hg, hp⟩ := hgp
      obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
      refine ⟨hg0, rfl, ?_⟩
      simp only [Pt.det, zPt]
      have : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
      linear_combination this

/-- For `N ≥ 1`, `∑ᶠ x ∈ A N, W x = ∑_{g ∈ Dv N} Fg g (N / g)`. -/
theorem A_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ A N, W x = ∑ g ∈ Dv N, Fg g ((N : ℤ) / g) := by
  have hN0 : N ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  rw [A_split h1, forest_sum h1, R_sum hN, Z_sum hN, ← sum_add_distrib]
  refine sum_congr rfl (fun g hg => ?_)
  obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
  have hgN := Dv_le hN0 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
  have hm1 : 1 ≤ (N : ℤ) / g := by
    by_contra hc
    have : (N : ℤ) / g ≤ 0 := by omega
    nlinarith
  have hmN : (N : ℤ) / g ≤ N := Int.ediv_le_self _ (by omega)
  rw [← sum_add_distrib, ← arith_sum g ((N : ℤ) / g) hg0 hm1, sum_add_distrib]
  congr 1
  · refine (sum_subset ?_ ?_).symm
    · intro p hp; simp only [mem_Icc] at hp ⊢; omega
    · intro p _ hp
      simp only [mem_Icc, not_and_or, not_le] at hp
      simp only [kap]; rw [ite_eq_right (by omega)]
  · refine (sum_subset ?_ ?_).symm
    · intro p hp; simp only [mem_Icc] at hp ⊢; omega
    · intro p _ hp
      simp only [mem_Icc, not_and_or, not_le] at hp
      simp only [wt]; rw [ite_eq_right (by omega)]

end RamanujanPetersson.KH
