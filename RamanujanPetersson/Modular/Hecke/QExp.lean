module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import RamanujanPetersson.Modular.Basic

/-!
# The `q`-expansion of the Hecke operator `T_m`

If `F(w) = ∑ aₙ qⁿ` on `ℍ` with `q = exp(2πiw)`, then
`m¹¹ ∑_{ad = m, 0 ≤ b < d} d⁻¹² F((az + b)/d) = ∑_N (∑_{d ∣ (m, N)} d¹¹ a_{mN/d²}) q^N`.

## Main results

* `hasSum_heckeFun_expr`: the `q`-expansion of `T_m F` in weight 12.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane Finset Function.Periodic

/-- `qParam 1 w = exp(2πi w)`. -/
lemma qParam_one_eq (w : ℂ) :
    Function.Periodic.qParam 1 w = Complex.exp (2 * Real.pi * Complex.I * w) := by
  simp [Function.Periodic.qParam]

/-- With `ζ = exp(2πi/D)`, `∑_{b < D} (ζⁿ)ᵇ` is `D` if `D ∣ n` and `0` otherwise. -/
lemma sum_root_pow (D n : ℕ) (hD : 0 < D) :
    ∑ b ∈ range D, (Complex.exp (2 * Real.pi * Complex.I / D) ^ n) ^ b =
      if D ∣ n then (D : ℂ) else 0 := by
  have hprim := Complex.isPrimitiveRoot_exp D hD.ne'
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  split_ifs with h
  · have : Complex.exp (2 * Real.pi * Complex.I / D) ^ n = 1 := (hprim.pow_eq_one_iff_dvd n).2 h
    simp [this]
  · have hne : Complex.exp (2 * Real.pi * Complex.I / D) ^ n ≠ 1 := fun h' =>
      h ((hprim.pow_eq_one_iff_dvd n).1 h')
    rw [geom_sum_eq hne]
    have : (Complex.exp (2 * Real.pi * Complex.I / D) ^ n) ^ D = 1 := by
      rw [← pow_mul, mul_comm n D, pow_mul, hprim.pow_eq_one, one_pow]
    simp [this]


/-- If `F(w) = ∑ aₙ qⁿ` on `ℍ` (`q = exp(2πiw)`) and `A, D > 0`, then
`∑_{b < D} F((Az + b)/D) = ∑_{A ∣ N} D a_{D(N/A)} q^N`. -/
lemma hasSum_hecke_piece (a : ℕ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ w : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (F w))
    (A D : ℕ) (hA : 0 < A) (hD : 0 < D) (z : ℍ) :
    HasSum (fun N : ℕ =>
        if A ∣ N then (D : ℂ) * a (D * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N else 0)
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hw : ∀ b : ℕ, 0 < (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)).im := by
    intro b
    have : (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)).im = (A * z.im) / D := by
      rw [Complex.div_natCast_im]; simp
    rw [this]; have := z.im_pos; positivity
  set Q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (A * (z : ℂ)) / D) with hQ
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / D) with hω
  have hq : ∀ b : ℕ,
      Function.Periodic.qParam 1 (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) = Q * ω ^ b := by
    intro b
    rw [qParam_one_eq, hQ, hω, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; field_simp
  have h1 : HasSum (fun n : ℕ => ∑ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n)
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) :=
    hasSum_sum (fun b _ => hF _)
  have h2 : (fun n : ℕ => ∑ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n) =
      fun n => if D ∣ n then (D : ℂ) * a n * Q ^ n else 0 := by
    funext n
    have : ∀ b ∈ range D, a n * Function.Periodic.qParam 1
      ((ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)) : ℍ) : ℂ) ^ n =
        a n * Q ^ n * (ω ^ n) ^ b := by
      intro b _
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hw b)]
      simp only [hq, mul_pow]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hω, sum_root_pow D n hD]
    split_ifs <;> ring
  rw [h2] at h1
  have hinj : Function.Injective (fun k : ℕ => D * k) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hD h
  have hQD : Q ^ D = Function.Periodic.qParam 1 (z : ℂ) ^ A := by
    rw [hQ, ← Complex.exp_nat_mul, qParam_one_eq, ← Complex.exp_nat_mul]
    congr 1; field_simp
  have h3 : HasSum
      (fun k : ℕ => (D : ℂ) * a (D * k) * Function.Periodic.qParam 1 (z : ℂ) ^ (A * k))
      (∑ b ∈ range D, F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / (D : ℂ)))) := by
    have h := (hinj.hasSum_iff (f := fun n : ℕ => if D ∣ n then (D : ℂ) * a n * Q ^ n else 0) (by
      intro n hn
      have : ¬ D ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
      simp [this])).2 h1
    convert h using 1
    funext k
    simp only [Function.comp, ite_eq_left (dvd_mul_right D k)]
    rw [pow_mul Q, hQD, ← pow_mul]
  have hinj' : Function.Injective (fun k : ℕ => A * k) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hA h
  refine (hinj'.hasSum_iff (f := fun N : ℕ =>
      if A ∣ N then (D : ℂ) * a (D * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N else 0)
      (by
        intro n hn
        have : ¬ A ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
        simp [this])).1 ?_
  convert h3 using 1
  funext k
  simp only [Function.comp, ite_eq_left (dvd_mul_right A k), Nat.mul_div_cancel_left _ hA]


/-- For `A ∣ m` with `m > 0`: `m¹¹ (m/A)⁻¹² (m/A) a_{(m/A)(N/A)} q^N = A¹¹ a_{mN/A²} q^N` if
`A ∣ N`, and both sides are `0` otherwise. -/
lemma hecke_coeff_term (m N A : ℕ) (hA : A ∣ m) (hm : 0 < m) (a : ℕ → ℂ) (q : ℂ) :
    (m : ℂ) ^ 11 * (((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
      (if A ∣ N then ((m / A : ℕ) : ℂ) * a ((m / A) * (N / A)) * q ^ N else 0)) =
    if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * q ^ N else 0 := by
  split_ifs with hN
  · obtain ⟨D, hD⟩ := hA
    obtain ⟨k, hk⟩ := hN
    have hApos : 0 < A := Nat.pos_of_dvd_of_pos ⟨D, hD⟩ hm
    have hDpos : 0 < D := by rcases Nat.eq_zero_or_pos D with h | h <;> simp_all
    have e1 : m / A = D := by rw [hD]; exact Nat.mul_div_cancel_left _ hApos
    have e2 : N / A = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hApos
    have e3 : m * N / A ^ 2 = D * k := by
      rw [hD, hk]
      have : A * D * (A * k) = A ^ 2 * (D * k) := by ring
      rw [this]; exact Nat.mul_div_cancel_left _ (by positivity)
    rw [e1, e2, e3, hD, hk]
    have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [zpow_neg, zpow_ofNat]
    push_cast
    field_simp
  · simp

/-- For `m > 0`, `∑_{d ∣ gcd(m, N)} g d = ∑_{A ∣ m} (if A ∣ N then g A else 0)`. -/
lemma gcd_divisors_sum (m N : ℕ) (hm : 0 < m) (g : ℕ → ℂ) :
    ∑ d ∈ (m.gcd N).divisors, g d = ∑ A ∈ m.divisors, if A ∣ N then g A else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp [Nat.dvd_gcd_iff, hm.ne']

/-- If `F(w) = ∑ aₙ qⁿ` on `ℍ` (`q = exp(2πiw)`) and `m ≥ 1`, then
`m¹¹ ∑_{ad = m, 0 ≤ b < d} d⁻¹² F((az + b)/d) = ∑_N (∑_{d ∣ (m, N)} d¹¹ a_{mN/d²}) q^N`. -/
lemma hasSum_heckeFun_expr (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ w : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 (w : ℂ) ^ n) (F w)) (z : ℍ) :
    HasSum (fun N : ℕ => (∑ d ∈ (m.gcd N).divisors, (d : ℂ) ^ 11 * a (m * N / d ^ 2)) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N)
      ((m : ℂ) ^ 11 * ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
        ((m / a : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a : ℕ) : ℂ)))) := by
  have hm0 : 0 < m := hm
  have key : ∀ A ∈ m.divisors, HasSum (fun N : ℕ =>
      if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * Function.Periodic.qParam 1 (z : ℂ) ^ N
      else 0)
      ((m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ)))) := by
    intro A hAm
    have hA : A ∣ m := (Nat.mem_divisors.1 hAm).1
    have hApos : 0 < A := Nat.pos_of_dvd_of_pos hA hm0
    have hDpos : 0 < m / A := Nat.div_pos (Nat.le_of_dvd hm0 hA) hApos
    have h := hasSum_hecke_piece a F hF A (m / A) hApos hDpos z
    have h' := h.mul_left ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ))
    have e1 : (fun N : ℕ =>
        if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) * Function.Periodic.qParam 1 (z : ℂ) ^ N
        else 0) =
        fun N => ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ)) *
          (if A ∣ N then
            ((m / A : ℕ) : ℂ) * a ((m / A) * (N / A)) * Function.Periodic.qParam 1 (z : ℂ) ^ N
          else 0) := by
      funext N
      rw [← hecke_coeff_term m N A hA hm0 a]; ring
    have e2 : (m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) =
        ((m : ℂ) ^ 11 * ((m / A : ℕ) : ℂ) ^ (-12 : ℤ)) *
          ∑ b ∈ range (m / A),
            F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) := by
      rw [← Finset.mul_sum, mul_assoc]
    rw [e1, e2]; exact h'
  have hs := hasSum_sum key
  have e1 : (fun N : ℕ => (∑ d ∈ (m.gcd N).divisors, (d : ℂ) ^ 11 * a (m * N / d ^ 2)) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N) =
      fun N => ∑ A ∈ m.divisors, (if A ∣ N then (A : ℂ) ^ 11 * a (m * N / A ^ 2) *
        Function.Periodic.qParam 1 (z : ℂ) ^ N else 0) := by
    funext N
    rw [gcd_divisors_sum m N hm0 (fun d => (d : ℂ) ^ 11 * a (m * N / d ^ 2)), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    split_ifs <;> simp
  have e2 : (m : ℂ) ^ 11 * ∑ a_1 ∈ m.divisors, ∑ b ∈ Finset.range (m / a_1),
      ((m / a_1 : ℕ) : ℂ) ^ (-12 : ℤ) *
        F (ofComplex (((a_1 : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / a_1 : ℕ) : ℂ))) =
      ∑ A ∈ m.divisors, (m : ℂ) ^ 11 * ∑ b ∈ Finset.range (m / A),
        ((m / A : ℕ) : ℂ) ^ (-12 : ℤ) *
          F (ofComplex (((A : ℂ) * (z : ℂ) + (b : ℂ)) / ((m / A : ℕ) : ℂ))) := by
    rw [Finset.mul_sum]
  rw [e1, e2]; exact hs

end RamanujanPetersson
