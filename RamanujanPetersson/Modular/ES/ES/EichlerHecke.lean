module

public import RamanujanPetersson.Modular.ES.ES.EichlerSeries

/-!
# `Δ̃|T_n^∞ = τ(n) Δ̃`

Expanding `Δ̃((az + b)/d) = ∑ c_m e^{2πim(az+b)/d}` and summing over `b < d` (roots of unity)
leaves the terms with `d ∣ m`; regrouping by `k = a m'` gives
`k⁻¹¹ e^{2πikz} ∑_{a | (n,k)} a¹¹ τ(nk/a²)`, which is `τ(n) τ(k) k⁻¹¹ e^{2πikz}` by `tau_mul_tau`.

## Main definitions

* `hv`: the term `τ(d m) m⁻¹¹ e^{2πi a m z}`.
* `hw`: the terms `hv` regrouped by `k = a m`.

## Main results

* `sum_roots`: `∑_{b < d} e^{2πimb/d}` is `d` if `d ∣ m` and `0` otherwise.
* `etilde_hecke`: `∑_{ad = n} d¹⁰ ∑_{b < d} Δ̃((az + b)/d) = τ(n) Δ̃(z)`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- `∑_{b < d} e^{2πimb/d}` is `d` if `d ∣ m` and `0` otherwise. -/
theorem sum_roots (d m : ℕ) (hd : 0 < d) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * m * b / d) =
      if d ∣ m then (d : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / d) with hζ
  have hpow : ∀ b : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * b / d) = ζ ^ b := by
    intro b
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpow]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases h : d ∣ m
  · obtain ⟨q, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, show 2 * (Real.pi : ℂ) * Complex.I * ((d * q : ℕ) : ℂ) / d =
          (q : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I q
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨j, hj⟩ := h1
      apply h
      have h2 : (m : ℂ) = (j * d : ℤ) := by
        have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp at hj
        push_cast
        linear_combination hj
      have h3 : (m : ℤ) = j * d := by exact_mod_cast h2
      exact ⟨j.toNat, by
        have : 0 ≤ j := by
          by_contra hneg
          rw [not_le] at hneg
          have : (j * d : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hd)
          omega
        zify; rw [Int.toNat_of_nonneg this, h3]; ring⟩
    have hζd : ζ ^ d = 1 := by
      rw [hζ, ← Complex.exp_nat_mul]
      rw [show (d : ℂ) * (2 * Real.pi * Complex.I * m / d) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    rw [ite_eq_right h, geom_sum_eq hne, hζd]
    simp

/-- `Im((a z + b)/d) > 0` for `Im z > 0` and `a, d > 0`. -/
theorem im_shift_pos (a d b : ℕ) (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    0 < (((a : ℂ) * z + b) / d).im := by
  have : (((a : ℂ) * z + b) / d).im = a * z.im / d := by
    rw [Complex.div_natCast_im]
    simp
  rw [this]
  have : (0 : ℝ) < a := by exact_mod_cast ha
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- `eterm m (w + b/d) = eterm m w · e^{2πimb/d}` for `d > 0`. -/
theorem eterm_shift (m b d : ℕ) (w : ℂ) (hd : 0 < d) :
    eterm m (w + b / d) = eterm m w * Complex.exp (2 * Real.pi * Complex.I * m * b / d) := by
  unfold eterm
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (2 * Real.pi * Complex.I * m * (w + b / d) : ℂ) =
      2 * Real.pi * Complex.I * m * w + 2 * Real.pi * Complex.I * m * b / d by field_simp]
  rw [Complex.exp_add]
  ring

/-- `∑_{b < d} Δ̃((a z + b)/d) = d ∑_{m'} eterm (d m') (a z / d)` for `a, d > 0` and `Im z > 0`. -/
theorem sum_etilde_shift (a d : ℕ) (ha : 0 < a) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    ∑ b ∈ Finset.range d, etilde (((a : ℂ) * z + b) / d) =
      d * ∑' m' : ℕ, eterm (d * m') ((a : ℂ) * z / d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold etilde
  rw [← Summable.tsum_finsetSum (fun b _ => (summable_eterm (im_shift_pos a d b ha hd hz)).of_norm)]
  have key : ∀ m : ℕ, ∑ b ∈ Finset.range d, eterm m (((a : ℂ) * z + b) / d) =
      if d ∣ m then (d : ℂ) * eterm m ((a : ℂ) * z / d) else 0 := by
    intro m
    have : ∀ b ∈ Finset.range d, eterm m (((a : ℂ) * z + b) / d) =
        eterm m ((a : ℂ) * z / d) * Complex.exp (2 * Real.pi * Complex.I * m * b / d) := by
      intro b _
      rw [← eterm_shift m b d _ hd]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_roots d m hd]
    split_ifs <;> simp [mul_comm]
  simp only [key]
  have hinj : Function.Injective (fun m' : ℕ => d * m') :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  rw [← tsum_mul_left]
  rw [← hinj.tsum_eq (f := fun m => if d ∣ m then (d : ℂ) * eterm m ((a : ℂ) * z / d) else 0)]
  · refine tsum_congr fun m' => ?_
    simp
  · intro m hm
    by_cases h : d ∣ m
    · obtain ⟨q, rfl⟩ := h
      exact ⟨q, rfl⟩
    · exact absurd (by simp [h]) hm

/-- The term `τ(d m) m⁻¹¹ e^{2πi a m z}`. -/
def hv (z : ℂ) (a d m : ℕ) : ℂ :=
  tau (d * m) * (m : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * ((a * m : ℕ) : ℂ) * z)

/-- `hv z a d m = d¹¹ eterm (d m) (a z / d)` for `a, d > 0`. -/
theorem hv_eq (z : ℂ) (a d m : ℕ) (_ha : 0 < a) (hd : 0 < d) :
    hv z a d m = (d : ℂ) ^ 11 * eterm (d * m) ((a : ℂ) * z / d) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold hv eterm
  push_cast
  rw [mul_zpow, show (2 * Real.pi * Complex.I * (d * m) * (a * z / d) : ℂ) =
      2 * Real.pi * Complex.I * (a * m) * z by field_simp]
  have : (d : ℂ) ^ 11 * (d : ℂ) ^ (-11 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hd']; simp
  calc _ = (tau (d * m) * (m : ℂ) ^ (-11 : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (a * m) * z)) *
        ((d : ℂ) ^ 11 * (d : ℂ) ^ (-11 : ℤ)) := by rw [this]; ring
    _ = _ := by ring

/-- `m ↦ hv z a d m` is summable for `Im z > 0` and `a, d > 0`. -/
theorem summable_hv (z : ℂ) (hz : 0 < z.im) (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    Summable (hv z a d) := by
  have hinj : Function.Injective (fun m' : ℕ => d * m') :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  have h1 : Summable (fun m => eterm m ((a : ℂ) * z / d)) := by
    refine (summable_eterm ?_).of_norm
    have := im_shift_pos a d 0 ha hd hz
    simpa using this
  have h2 := (h1.comp_injective hinj).mul_left ((d : ℂ) ^ 11)
  refine h2.congr fun m => ?_
  rw [hv_eq z a d m ha hd]
  rfl

/-- The terms `hv` regrouped by `k = a m`: `hw z n a k = hv z a (n/a) (k/a)` if `a ∣ k`, and `0`
otherwise. -/
def hw (z : ℂ) (n a k : ℕ) : ℂ := if a ∣ k then hv z a (n / a) (k / a) else 0

/-- `∑_{a ∣ n} hw z n a k = τ(n) eterm k z` for `n ≥ 1`. -/
theorem hw_sum (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∑ a ∈ n.divisors, hw z n a k = tau n * eterm k z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hw, hv, eterm, tau_zero]
  have hfilt : n.divisors.filter (· ∣ k) = (Nat.gcd n k).divisors := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  unfold hw
  have e : tau n * eterm k z = (tau n * tau k) *
      ((k : ℂ) ^ (-11 : ℤ) * Complex.exp (2 * Real.pi * Complex.I * k * z)) := by
    unfold eterm; ring
  rw [← Finset.sum_filter, hfilt, e, tau_mul_tau n k hn hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Nat.mem_divisors.mp ha
  have hak : a ∣ Nat.gcd n k := Nat.dvd_of_mem_divisors ha
  have han : a ∣ n := ha'.1.trans (Nat.gcd_dvd_left n k)
  have hakk : a ∣ k := ha'.1.trans (Nat.gcd_dvd_right n k)
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  unfold hv
  obtain ⟨n', rfl⟩ := han
  obtain ⟨k', rfl⟩ := hakk
  have h1 : a * n' / a = n' := Nat.mul_div_cancel_left _ hapos
  have h2 : a * k' / a = k' := Nat.mul_div_cancel_left _ hapos
  have h3 : a * n' * (a * k') / a ^ 2 = n' * k' := by
    rw [show a * n' * (a * k') = a ^ 2 * (n' * k') by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [h1, h2, h3]
  have hapos' : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  push_cast
  rw [mul_zpow]
  have : (a : ℂ) ^ 11 * (a : ℂ) ^ (-11 : ℤ) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hapos']; simp
  linear_combination (-(tau (n' * k') * (k' : ℂ) ^ (-11 : ℤ) *
    Complex.exp (2 * Real.pi * Complex.I * (a * k') * z))) * this

/-- Hecke equivariance of the Eichler integral: for `n ≥ 1` and `Im z > 0`,
`∑_{ad = n} d¹⁰ ∑_{b < d} Δ̃((az + b)/d) = τ(n) Δ̃(z)`, i.e. `Δ̃|T_n^∞ = τ(n) Δ̃`. -/
theorem etilde_hecke (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : 0 < z.im) :
    ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), (((n / a : ℕ) : ℂ)) ^ 10 *
        etilde (((a : ℂ) * z + b) / ((n / a : ℕ) : ℂ)) = tau n * etilde z := by
  have hcomp : ∀ a ∈ n.divisors, ∀ m' : ℕ, hw z n a (a * m') = hv z a (n / a) m' := by
    intro a ha m'
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    simp [hw, Nat.mul_div_cancel_left _ hapos]
  have hinj : ∀ a ∈ n.divisors, Function.Injective (fun m' : ℕ => a * m') := by
    intro a ha x y h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha) h
  have hsupp : ∀ a ∈ n.divisors, ∀ k, k ∉ Set.range (fun m' : ℕ => a * m') → hw z n a k = 0 := by
    intro a ha k hk
    unfold hw
    rw [ite_eq_right]
    rintro ⟨q, rfl⟩
    exact hk ⟨q, rfl⟩
  have hdpos : ∀ a ∈ n.divisors, 0 < n / a := fun a ha =>
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha)) (Nat.pos_of_mem_divisors ha)
  have hsum : ∀ a ∈ n.divisors, Summable (hw z n a) := by
    intro a ha
    rw [← (hinj a ha).summable_iff (hsupp a ha)]
    have : (hw z n a ∘ fun m' => a * m') = hv z a (n / a) := funext (hcomp a ha)
    rw [this]
    exact summable_hv z hz a (n / a) (Nat.pos_of_mem_divisors ha) (hdpos a ha)
  have step1 : ∀ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), (((n / a : ℕ) : ℂ)) ^ 10 *
        etilde (((a : ℂ) * z + b) / ((n / a : ℕ) : ℂ)) = ∑' k, hw z n a k := by
    intro a ha
    have hapos := Nat.pos_of_mem_divisors ha
    rw [← Finset.mul_sum, sum_etilde_shift a (n / a) hapos (hdpos a ha) hz,
      ← (hinj a ha).tsum_eq (fun k hk => by_contra fun h => hk (hsupp a ha k h))]
    simp only [hcomp a ha]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m' => ?_
    rw [hv_eq z a (n / a) m' hapos (hdpos a ha)]
    ring
  rw [Finset.sum_congr rfl step1, ← Summable.tsum_finsetSum hsum]
  unfold etilde
  rw [← tsum_mul_left]
  exact tsum_congr fun k => hw_sum z n hn k

end RamanujanPetersson
