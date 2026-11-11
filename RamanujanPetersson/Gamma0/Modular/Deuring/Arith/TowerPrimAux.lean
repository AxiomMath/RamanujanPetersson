module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs
public import RamanujanPetersson.Modular.Deuring.HurwitzPrimeSq
public import RamanujanPetersson.Modular.Deuring.PrimForms

/-!
# From the Hecke relation to the primitive class numbers

The Hecke relation `H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N/p²)` (for `N ≡ 0, 3 (mod 4)`) implies
`H'(p² Z) = (p - (-Z/p)) H'(Z)`, by induction on `Z` using `H(X) = ∑_{f² ∣ X} H'(X/f²)`, where
`H = hurwitz` and `H' = hurwitzPrim`.

## Main definitions

* `HeckeRel p`: the Hecke relation at the prime `p`.
* `ScSet p Z`: the integers `1 ≤ f ≤ Z` with `f² ∣ Z` and `p ∤ f`.

## Main results

* `hurwitz_split`: `H(Z) = ∑_{f ∈ ScSet p Z} H'(Z/f²) + [p² ∣ Z] H(Z/p²)`.
* `prim_sq_mul_of_hecke`: the Hecke relation at `p` implies `H'(p² Z) = (p - (-Z/p)) H'(Z)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- The Hecke relation at the prime `p`: `H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N / p²)` for every
`N > 0` with `N ≡ 0` or `3 mod 4`, the last term only when `p² ∣ N`. -/
def HeckeRel (p : ℕ) : Prop :=
  ∀ N : ℤ, 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
    hurwitz ((p : ℤ) ^ 2 * N) = ((p : ℚ) + 1 - kronSym (-N) p) * hurwitz N -
      if (p : ℤ) ^ 2 ∣ N then (p : ℚ) * hurwitz (N / (p : ℤ) ^ 2) else 0

/-- `hurwitzPrim N = 0` when `N ≡ 1` or `2 mod 4`. -/
theorem hurwitzPrim_eq_zero_of_mod (N : ℤ) (h : N % 4 = 1 ∨ N % 4 = 2) : hurwitzPrim N = 0 := by
  unfold hurwitzPrim
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨-, -, hd, -⟩ := hx
  exfalso
  rcases Int.emod_two_eq_zero_or_one x.2.1 with hb | hb
  · obtain ⟨k, hk⟩ : ∃ k, x.2.1 = 2 * k := ⟨x.2.1 / 2, by omega⟩
    have : N = 4 * (x.1 * x.2.2 - k ^ 2) := by rw [← hd, hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x.2.1 = 2 * k + 1 := ⟨x.2.1 / 2, by omega⟩
    have : N = 4 * (x.1 * x.2.2 - k ^ 2 - k) - 1 := by rw [← hd, hk]; ring
    omega

/-- `kronSym (-Z) p = 0` when `p ∣ Z`. -/
theorem kronSym_eq_zero_of_dvd (p : ℕ) (hp : p.Prime) (Z : ℤ) (h : (p : ℤ) ∣ Z) :
    kronSym (-Z) p = 0 := by
  by_cases h2 : p = 2
  · subst h2
    have h' : (2 : ℤ) ∣ -Z := (dvd_neg).2 (by exact_mod_cast h)
    simp only [kronSym, ite_true, h']
  · simp only [kronSym, h2, ite_false]
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp.ne_zero, fun h1 => ?_⟩
    have h2 : (p : ℤ) ∣ ((-Z).gcd (p : ℤ) : ℤ) :=
      Int.dvd_coe_gcd ((dvd_neg).2 h) dvd_rfl
    rw [h1] at h2
    have := Int.eq_one_of_dvd_one (by positivity) h2
    have := hp.one_lt
    omega

/-- `kronSym (-(f² Z)) p = kronSym (-Z) p` when `p ∤ f`. -/
theorem kronSym_sq_mul (p : ℕ) (hp : p.Prime) (f Z : ℤ) (hf : ¬ (p : ℤ) ∣ f) :
    kronSym (-(f ^ 2 * Z)) p = kronSym (-Z) p := by
  by_cases h2 : p = 2
  · subst h2
    have hf2 : f % 2 = 1 := by
      by_contra hc
      exact hf (by push_cast; omega)
    have hm : ∃ m, f ^ 2 = 8 * m + 1 := by
      refine ⟨(f ^ 2 - 1) / 8, ?_⟩
      have : f ^ 2 % 8 = 1 := by
        have : f % 8 = 1 ∨ f % 8 = 3 ∨ f % 8 = 5 ∨ f % 8 = 7 := by omega
        rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
      omega
    obtain ⟨m, hm⟩ := hm
    have e : -(f ^ 2 * Z) = -Z - 8 * (m * Z) := by rw [hm]; ring
    simp only [kronSym, ite_true]
    rw [e]
    split_ifs <;> omega
  · simp only [kronSym, h2, ite_false]
    rw [neg_eq_neg_one_mul, neg_eq_neg_one_mul Z, ← mul_assoc, mul_comm (-1) (f ^ 2), mul_assoc,
      jacobiSym.mul_left]
    have hcop : f.gcd (p : ℤ) = 1 := by
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      exact Int.isCoprime_iff_gcd_eq_one.1 ((Prime.coprime_iff_not_dvd hpp).2 hf).symm
    rw [jacobiSym.sq_one' hcop, one_mul]

/-- If `N > 0`, `f ≥ 1` and `f² ∣ N`, then `f ≤ N`. -/
theorem sqdvd_le (N f : ℤ) (hN : 0 < N) (hf : 1 ≤ f) (h : f ^ 2 ∣ N) : f ≤ N := by
  have := Int.le_of_dvd hN h; nlinarith

/-- The square of an odd integer is `4 m + 1` for some `m`. -/
theorem sq_eq_of_odd (f : ℤ) (hf : f % 2 = 1) : ∃ m : ℤ, f ^ 2 = 4 * m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
  exact ⟨k ^ 2 + k, by rw [hk]; ring⟩

/-- The integers `1 ≤ f ≤ Z` with `f² ∣ Z` and `p ∤ f`. -/
def ScSet (p : ℕ) (Z : ℤ) : Finset ℤ :=
  ((Finset.Icc (1 : ℤ) Z).filter (fun f => f ^ 2 ∣ Z)).filter (fun f => ¬ (p : ℤ) ∣ f)

/-- For `Y > 0`, the sum of `F f` over the `1 ≤ f ≤ p² Y` with `f² ∣ p² Y` and `p ∣ f` is the sum
of `F (p g)` over the `1 ≤ g ≤ Y` with `g² ∣ Y`. -/
theorem sum_dvd_part (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) (F : ℤ → ℚ) :
    ∑ f ∈ ((Finset.Icc (1 : ℤ) ((p : ℤ) ^ 2 * Y)).filter (fun f => f ^ 2 ∣ (p : ℤ) ^ 2 * Y)).filter
        (fun f => (p : ℤ) ∣ f), F f =
      ∑ g ∈ (Finset.Icc (1 : ℤ) Y).filter (fun g => g ^ 2 ∣ Y), F ((p : ℤ) * g) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) ≤ p := hp0
  symm
  refine Finset.sum_nbij (fun g => (p : ℤ) * g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    have hgY : g ≤ Y := sqdvd_le Y g hY h1 h3
    have hpY : (p : ℤ) * Y ≤ (p : ℤ) ^ 2 * Y := by
      have : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hY.le
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ?_⟩, dvd_mul_right _ _⟩
    obtain ⟨k, hk⟩ := h3
    exact ⟨k, by rw [hk]; ring⟩
  · intro a _ b _ h
    exact mul_left_cancel₀ hp0.ne' h
  · intro f hf
    have hf' := Finset.mem_coe.1 hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨g, rfl⟩⟩ := hf'
    have hg1 : 1 ≤ g := by
      by_contra hc
      nlinarith
    have h4 : g ^ 2 ∣ Y := by
      have : (p : ℤ) ^ 2 * g ^ 2 ∣ (p : ℤ) ^ 2 * Y := by rw [← mul_pow]; exact h3
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hp0.ne')).1 this
    refine ⟨g, Finset.mem_coe.2 ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hg1, sqdvd_le Y g hY hg1 h4⟩, h4⟩

/-- For `Y > 0`, the integers `1 ≤ f ≤ p² Y` with `f² ∣ p² Y` and `p ∤ f` form `ScSet p Y`. -/
theorem ScSet_sq (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ((Finset.Icc (1 : ℤ) ((p : ℤ) ^ 2 * Y)).filter (fun f => f ^ 2 ∣ (p : ℤ) ^ 2 * Y)).filter
        (fun f => ¬ (p : ℤ) ∣ f) = ScSet p Y := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
    nlinarith
  ext f
  simp only [ScSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hcop : IsCoprime (f ^ 2) ((p : ℤ) ^ 2) := ((Prime.coprime_iff_not_dvd hpp).2 h4).symm.pow
    have h5 : f ^ 2 ∣ Y := hcop.dvd_of_dvd_mul_left h3
    exact ⟨⟨⟨h1, sqdvd_le Y f hY h1 h5⟩, h5⟩, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨h1, ?_⟩, dvd_mul_of_dvd_right h3 _⟩, h4⟩
    nlinarith

/-- For `Z > 0`, `H(Z) = ∑_{f ∈ ScSet p Z} H'(Z / f²) + [p² ∣ Z] H(Z / p²)`, with `H = hurwitz` and
`H' = hurwitzPrim`. -/
theorem hurwitz_split (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z) :
    hurwitz Z = ∑ f ∈ ScSet p Z, hurwitzPrim (Z / f ^ 2) +
      if (p : ℤ) ^ 2 ∣ Z then hurwitz (Z / (p : ℤ) ^ 2) else 0 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [hurwitz_eq_sum_prim Z hZ, ← Finset.sum_filter_add_sum_filter_not _ (fun f => (p : ℤ) ∣ f),
    add_comm]
  congr 1
  split_ifs with h
  · obtain ⟨W, rfl⟩ := h
    have hW : 0 < W := pos_of_mul_pos_right hZ (by positivity)
    rw [sum_dvd_part p hp W hW (fun f => hurwitzPrim ((p : ℤ) ^ 2 * W / f ^ 2)),
      Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hp0.ne'), hurwitz_eq_sum_prim W hW]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter] at hg
    obtain ⟨k, hk⟩ := hg.2
    have e : (p : ℤ) ^ 2 * W = ((p : ℤ) * g) ^ 2 * k := by rw [hk]; ring
    rw [e, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hp0.ne' (by
      rintro rfl; simp at hk; omega))), hk, Int.mul_ediv_cancel_left _ (by
      rintro h0; rw [pow_eq_zero_iff (by norm_num)] at h0; subst h0; simp at hk; omega)]
  · apply Finset.sum_eq_zero
    intro f hf
    exfalso
    simp only [Finset.mem_filter] at hf
    obtain ⟨⟨-, h2⟩, h3⟩ := hf
    exact h (dvd_trans (by rw [pow_two, pow_two]; exact mul_dvd_mul h3 h3) h2)

/-- `ScSet p (p² Y) = ScSet p Y` for `Y > 0`. -/
theorem ScSet_sq' (p : ℕ) (hp : p.Prime) (Y : ℤ) (hY : 0 < Y) :
    ScSet p ((p : ℤ) ^ 2 * Y) = ScSet p Y := ScSet_sq p hp Y hY

/-- If the Hecke relation holds at the prime `p`, then for every natural number `n` and `Z = n > 0`
such that `p ≠ 2` or `Z ≡ 0, 3 mod 4`,
`hurwitzPrim (p² Z) = (p - kronSym (-Z) p) * hurwitzPrim Z`. -/
theorem prim_sq_mul_of_hecke (p : ℕ) (hp : p.Prime) (hH : HeckeRel p) :
    ∀ n : ℕ, ∀ Z : ℤ, 0 < Z → Z = n → (p ≠ 2 ∨ Z % 4 = 0 ∨ Z % 4 = 3) →
      hurwitzPrim ((p : ℤ) ^ 2 * Z) = ((p : ℚ) - kronSym (-Z) p) * hurwitzPrim Z := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpZ : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hZ hZn hmod
  by_cases h4 : Z % 4 = 0 ∨ Z % 4 = 3
  · have hs1 := hurwitz_split p hp ((p : ℤ) ^ 2 * Z) (by positivity)
    rw [ScSet_sq' p hp Z hZ, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hpZ.ne'] at hs1
    have hs2 := hurwitz_split p hp Z hZ
    have hhe := hH Z hZ h4
    set V : ℚ := if (p : ℤ) ^ 2 ∣ Z then hurwitz (Z / (p : ℤ) ^ 2) else 0 with hV
    set χ : ℚ := (kronSym (-Z) p : ℚ) with hχ
    have hcast : (if (p : ℤ) ^ 2 ∣ Z then (p : ℚ) * hurwitz (Z / (p : ℤ) ^ 2) else 0) = p * V := by
      rw [hV]; split_ifs <;> simp
    rw [hcast] at hhe
    have h1 : (1 : ℤ) ∈ ScSet p Z := by
      simp only [ScSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨le_refl _, by omega⟩, by simp⟩, ?_⟩
      intro h
      have := Int.eq_one_of_dvd_one hp0.le h
      have := hp.one_lt
      omega
    have hrest : ∀ f ∈ (ScSet p Z).erase 1,
        hurwitzPrim ((p : ℤ) ^ 2 * Z / f ^ 2) = ((p : ℚ) - χ) * hurwitzPrim (Z / f ^ 2) := by
      intro f hf
      rw [Finset.mem_erase] at hf
      obtain ⟨hf1, hf⟩ := hf
      simp only [ScSet, Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨⟨hf2, -⟩, ⟨Z', hZ'⟩⟩, hpf⟩ := hf
      have hf2' : 2 ≤ f := by omega
      have hZ'pos : 0 < Z' := by
        by_contra hc
        have : f ^ 2 * Z' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        omega
      have hf4 : 4 ≤ f ^ 2 := by nlinarith
      have hlt : Z' < Z := by rw [hZ']; nlinarith
      have e1 : Z / f ^ 2 = Z' := by
        rw [hZ']; exact Int.mul_ediv_cancel_left _ (by positivity)
      have e2 : (p : ℤ) ^ 2 * Z / f ^ 2 = (p : ℤ) ^ 2 * Z' := by
        rw [hZ', show (p : ℤ) ^ 2 * (f ^ 2 * Z') = f ^ 2 * ((p : ℤ) ^ 2 * Z') by ring]
        exact Int.mul_ediv_cancel_left _ (by positivity)
      have hkr : kronSym (-Z') p = kronSym (-Z) p := by
        rw [hZ']; exact (kronSym_sq_mul p hp f Z' hpf).symm
      have hmod' : p ≠ 2 ∨ Z' % 4 = 0 ∨ Z' % 4 = 3 := by
        by_cases hp2 : p = 2
        · subst hp2
          have hfo : f % 2 = 1 := by
            by_contra hc
            exact hpf (by push_cast; omega)
          obtain ⟨m, hm⟩ := sq_eq_of_odd f hfo
          have : Z = Z' + 4 * (m * Z') := by rw [hZ', hm]; ring
          right; omega
        · exact Or.inl hp2
      have := ih Z'.toNat (by omega) Z' hZ'pos (by omega) hmod'
      rw [e1, e2, this, hkr]
    have hsum : ∑ f ∈ ScSet p Z, hurwitzPrim ((p : ℤ) ^ 2 * Z / f ^ 2) =
        hurwitzPrim ((p : ℤ) ^ 2 * Z) +
          ((p : ℚ) - χ) * (∑ f ∈ ScSet p Z, hurwitzPrim (Z / f ^ 2) - hurwitzPrim Z) := by
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1,
        Finset.sum_congr rfl hrest, ← Finset.mul_sum]
      simp
    have hχV : χ * V = 0 := by
      by_cases hpZ2 : (p : ℤ) ^ 2 ∣ Z
      · have : χ = 0 := by
          rw [hχ, kronSym_eq_zero_of_dvd p hp Z (dvd_trans (dvd_pow_self _ two_ne_zero) hpZ2)]
          simp
        rw [this, zero_mul]
      · rw [hV, ite_eq_right hpZ2, mul_zero]
    linear_combination -hsum - hs1 + hhe + ((p : ℚ) - χ) * hs2 - hχV
  · have hp2 : p ≠ 2 := by
      rcases hmod with h | h
      · exact h
      · exfalso; omega
    have hodd : (p : ℤ) % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact_mod_cast (by omega : p % 2 = 1)
    obtain ⟨m, hm⟩ := sq_eq_of_odd p hodd
    rw [hurwitzPrim_eq_zero_of_mod Z (by omega), hurwitzPrim_eq_zero_of_mod ((p : ℤ) ^ 2 * Z)
      (by rw [hm]; have : (4 * m + 1) * Z = Z + 4 * (m * Z) := by ring
          omega)]
    simp
