module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Upper triangular matrices modulo `(1 - T) ℚ[M₂(ℤ)]`

Let `R = ℚ[M₂(ℤ)]` and `Lleft = (1 - T) R`. Since `T [[A, c], [0, D]] = [[A, c + D], [0, D]]`, the
class of `[[A, c], [0, D]]` modulo `Lleft` depends only on `c` mod `D`. This gives
`T_n^∞ T ≡ T_n^∞` and `T_{p^(m+1)}^∞ T_p^∞ ≡ T_{p^(m+2)}^∞ + p [pI] T_{p^m}^∞` modulo `Lleft`.

## Main definitions

* `Lleft`: the left ideal `(1 - T) R`, as a `ℚ`-submodule.
* `Gm A c D`: the basis element `[[A, c], [0, D]]`.
* `rowP p m i`: the terms of `T_{p^(m+1)}^∞` with upper left entry `pⁱ`.

## Main results

* `Gm_shift`: `[[A, c + jD], [0, D]] ≡ [[A, c], [0, D]]` modulo `Lleft`.
* `heckeInfty_mul_T_class`: `T_n^∞ T ≡ T_n^∞` modulo `Lleft`.
* `prime_pow_class`: `T_{p^(m+1)}^∞ T_p^∞ ≡ T_{p^(m+2)}^∞ + p [pI] T_{p^m}^∞` modulo `Lleft`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The left ideal `(1 - T) R` of `R = ℚ[M₂(ℤ)]`, as a `ℚ`-submodule. -/
def Lleft : Submodule ℚ HeckeAlg := LinearMap.range (LinearMap.mulLeft ℚ (1 - hk matT))

/-- The basis element `[[A, c], [0, D]]` of `ℚ[M₂(ℤ)]`. -/
def Gm (A : ℕ) (c : ℤ) (D : ℕ) : HeckeAlg := hk !![(A : ℤ), c; 0, (D : ℤ)]

/-- `[[A, c], [0, D]] [[A', c'], [0, D']] = [[AA', Ac' + cD'], [0, DD']]`. -/
lemma Gm_mul (A : ℕ) (c : ℤ) (D : ℕ) (A' : ℕ) (c' : ℤ) (D' : ℕ) :
    Gm A c D * Gm A' c' D' = Gm (A * A') (A * c' + c * D') (D * D') := by
  unfold Gm
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `[T] = [[1, 1], [0, 1]]`. -/
lemma hk_matT : hk matT = Gm 1 1 1 := by
  unfold Gm matT; congr 1

/-- `T [[A, c], [0, D]] = [[A, c + D], [0, D]]`. -/
lemma T_mul_Gm (A : ℕ) (c : ℤ) (D : ℕ) : hk matT * Gm A c D = Gm A (c + D) D := by
  rw [hk_matT, Gm_mul]; congr 1 <;> simp

/-- If `x = (1 - T) η`, then `x ∈ Lleft`. -/
lemma mem_Lleft_of {x η : HeckeAlg} (h : x = (1 - hk matT) * η) : x ∈ Lleft :=
  ⟨η, h.symm⟩

/-- `[[A, c], [0, D]] - [[A, c + D], [0, D]] ∈ Lleft`. -/
lemma Gm_red (A : ℕ) (c : ℤ) (D : ℕ) : Gm A c D - Gm A (c + D) D ∈ Lleft := by
  refine mem_Lleft_of (η := Gm A c D) ?_
  rw [sub_mul, one_mul, T_mul_Gm]

/-- Modulo `Lleft`, `[[A, c + jD], [0, D]] ≡ [[A, c], [0, D]]` for every `j ∈ ℤ`. -/
lemma Gm_shift (A : ℕ) (c : ℤ) (D : ℕ) (j : ℤ) :
    Lleft.mkQ (Gm A (c + j * D) D) = Lleft.mkQ (Gm A c D) := by
  have key : ∀ c : ℤ, Lleft.mkQ (Gm A (c + D) D) = Lleft.mkQ (Gm A c D) := by
    intro c
    have := Gm_red A c D
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using neg_mem this
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := key (c + i * D)
    rw [show c + ((i : ℤ) + 1) * D = c + i * D + D by ring, this, ih]
  | pred i ih =>
    have := key (c + (-(i : ℤ) - 1) * D)
    rw [show c + (-(i : ℤ) - 1) * D + D = c + -(i : ℤ) * D by ring] at this
    rw [← this, ih]


/-- For `d > 0`, `∑_{b < d} f((s + b) mod d) = ∑_{b < d} f(b)`. -/
lemma sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d s : ℕ) (hd : 0 < d) :
    ∑ b ∈ range d, f ((s + b) % d) = ∑ b ∈ range d, f b := by
  have hinj : Set.InjOn (fun b => (s + b) % d) (range d : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    have : (s + x) ≡ (s + y) [MOD d] := hxy
    have := Nat.ModEq.add_left_cancel' s this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have himg : (range d).image (fun b => (s + b) % d) = range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨b, _, rfl⟩ := hx
      exact Nat.mod_lt _ hd
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]

/-- Modulo `Lleft`, `[[A, qn], [0, qd]] ≡ [[A, q (n mod d)], [0, qd]]`. -/
lemma Gm_mod (A q d : ℕ) (n : ℕ) :
    Lleft.mkQ (Gm A (q * n) (q * d)) = Lleft.mkQ (Gm A (q * (n % d : ℕ)) (q * d)) := by
  have h := Gm_shift A (q * (n % d : ℕ)) (q * d) (n / d : ℕ)
  rw [← h]
  congr 2
  have : (n % d : ℕ) + d * (n / d : ℕ) = n := Nat.mod_add_div n d
  have h2 : ((n % d : ℕ) : ℤ) + d * ((n / d : ℕ) : ℤ) = n := by exact_mod_cast this
  simp only [Nat.cast_mul]
  linear_combination (q : ℤ) * (-h2)

/-- For `d > 0`, modulo `Lleft`:
`∑_{b < d} [[A, q(s + b)], [0, qd]] ≡ ∑_{b < d} [[A, qb], [0, qd]]`. -/
lemma sum_Gm_shift (A q d s : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (∑ b ∈ range d, Gm A (q * (b : ℤ)) (q * d)) := by
  rw [map_sum, map_sum]
  have : ∀ b ∈ range d, Lleft.mkQ (Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (Gm A (q * (((s + b) % d : ℕ) : ℤ)) (q * d)) := fun b _ => Gm_mod A q d (s + b)
  rw [sum_congr rfl this]
  exact sum_range_shift (fun b => Lleft.mkQ (Gm A (q * (b : ℤ)) (q * d))) d s hd


/-- `T_n^∞ = ∑_{a ∣ n} ∑_{b < n/a} [[a, b], [0, n/a]]`. -/
lemma heckeInfty_eq (n : ℕ) :
    heckeInfty n = ∑ a ∈ n.divisors, ∑ b ∈ range (n / a), Gm a b (n / a) := rfl

/-- For `n ≥ 1`, `T_n^∞ T ≡ T_n^∞` modulo `Lleft`. -/
lemma heckeInfty_mul_T_class (n : ℕ) (hn : 1 ≤ n) :
    Lleft.mkQ (heckeInfty n * hk matT) = Lleft.mkQ (heckeInfty n) := by
  rw [heckeInfty_eq, Finset.sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun a ha => ?_
  have hd : 0 < n / a := Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha)
  rw [Finset.sum_mul, hk_matT]
  have : ∀ b ∈ range (n / a), Gm a b (n / a) * Gm 1 1 1 =
      Gm a (((1 : ℕ) : ℤ) * ((a + b : ℕ) : ℤ)) (1 * (n / a)) := by
    intro b _
    rw [Gm_mul]; congr 1 <;> simp
  rw [sum_congr rfl this, sum_Gm_shift a 1 (n / a) a hd, map_sum]
  simp


/-- For `d > 0`, modulo `Lleft`:
`∑_{b < d} ∑_{b' < p} [[pA, pA b' + bp], [0, dp]] ≡ p ∑_{c < d} [[pA, pc], [0, pd]]`. -/
lemma Yblock (p A d : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, ∑ b' ∈ range p,
        Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (p • ∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
  rw [sum_comm, map_sum]
  have h1 : ∀ b' ∈ range p, Lleft.mkQ (∑ b ∈ range d,
      Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
    intro b' _
    rw [← sum_Gm_shift (p * A) p d (A * b') hd]
    refine congrArg Lleft.mkQ (sum_congr rfl fun b _ => ?_)
    rw [mul_comm d p]
    congr 2
    push_cast; ring
  rw [sum_congr rfl h1, sum_const, card_range, map_nsmul]

/-- `∑_{b < N} ∑_{b' < p} f(b' + pb) = ∑_{c < pN} f(c)`. -/
lemma sum_range_mul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p N : ℕ) :
    ∑ b ∈ range N, ∑ b' ∈ range p, f (b' + p * b) = ∑ c ∈ range (p * N), f c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm]

/-- For `p` prime, `T_{p^k}^∞ = ∑_{i ≤ k} ∑_{b < p^(k-i)} [[pⁱ, b], [0, p^(k-i)]]`. -/
lemma heckeInfty_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    heckeInfty (p ^ k) = ∑ i ∈ range (k + 1), ∑ b ∈ range (p ^ (k - i)),
      Gm (p ^ i) b (p ^ (k - i)) := by
  rw [heckeInfty_eq, Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp [Nat.pow_div this hp.pos]


/-- For `p` prime, `T_p^∞ = ∑_{b < p} [[1, b], [0, p]] + [[p, 0], [0, 1]]`. -/
lemma heckeInfty_prime (p : ℕ) (hp : p.Prime) :
    heckeInfty p = (∑ b ∈ range p, Gm 1 b p) + Gm p 0 1 := by
  have := heckeInfty_pow p hp 1
  rw [pow_one] at this
  rw [this]
  simp [sum_range_succ]

/-- The terms of `T_{p^(m+1)}^∞` with upper left entry `pⁱ`:
`∑_{b < p^(m+1-i)} [[pⁱ, b], [0, p^(m+1-i)]]`. -/
def rowP (p m i : ℕ) : HeckeAlg :=
  ∑ b ∈ range (p ^ (m + 1 - i)), Gm (p ^ i) b (p ^ (m + 1 - i))

/-- For `i ≤ m + 1`, `rowP p m i · [[p, 0], [0, 1]]` equals
`∑_{b < p^(m+1-i)} [[p^(i+1), b], [0, p^(m+1-i)]]`. -/
lemma rowP_mul_diag (p m i : ℕ) (hi : i ≤ m + 1) :
    rowP p m i * Gm p 0 1 =
      ∑ b ∈ range (p ^ (m + 2 - (i + 1))), Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) := by
  have h : m + 2 - (i + 1) = m + 1 - i := by omega
  rw [h, rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ]

/-- `rowP p m i · ∑_{b' < p} [[1, b'], [0, p]]` equals
`∑_{b < p^(m+1-i)} ∑_{b' < p} [[pⁱ, pⁱ b' + bp], [0, p^(m+1-i) p]]`. -/
lemma rowP_mul_off (p m i : ℕ) :
    rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ b ∈ range (p ^ (m + 1 - i)), ∑ b' ∈ range p,
        Gm (p ^ i) (((p ^ i : ℕ) : ℤ) * b' + b * p) (p ^ (m + 1 - i) * p) := by
  rw [rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [Gm_mul]; congr 1 <;> simp

/-- For `p > 0` and `k ≤ m`, modulo `Lleft`, `rowP p m (k + 1) · ∑_{b' < p} [[1, b'], [0, p]]` is
congruent to `p [[p, 0], [0, p]] ∑_{c < p^(m-k)} [[p^k, c], [0, p^(m-k)]]`. -/
lemma rowP_succ_class (p m k : ℕ) (hp : 0 < p) (hk : k ≤ m) :
    Lleft.mkQ (rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p * ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
  have h : m + 1 - (k + 1) = m - k := by omega
  rw [rowP_mul_off, h]
  have := Yblock p (p ^ k) (p ^ (m - k)) (pow_pos hp _)
  rw [← pow_succ'] at this
  rw [this, Finset.mul_sum, Nat.cast_smul_eq_nsmul]
  congr 2
  refine sum_congr rfl fun c _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ']

/-- For `p > 0`,
`rowP p m 0 · ∑_{b' < p} [[1, b'], [0, p]] = ∑_{c < p^(m+2)} [[1, c], [0, p^(m+2)]]`. -/
lemma rowP_zero_class (p m : ℕ) (hp : 0 < p) :
    rowP p m 0 * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ c ∈ range (p ^ (m + 2 - 0)), Gm (p ^ 0) c (p ^ (m + 2 - 0)) := by
  rw [rowP_mul_off]
  simp only [Nat.sub_zero, pow_zero]
  have e2 : p ^ (m + 1) * p = p ^ (m + 2) := (pow_succ p (m + 1)).symm
  have := sum_range_mul_add (fun c : ℕ => Gm 1 (c : ℤ) (p ^ (m + 2))) p (p ^ (m + 1))
  rw [← pow_succ'] at this
  rw [e2, ← this]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  congr 1
  push_cast; ring


/-- For `p` prime, modulo `Lleft`: `T_{p^(m+1)}^∞ T_p^∞ ≡ T_{p^(m+2)}^∞ + p [pI] T_{p^m}^∞`. -/
lemma prime_pow_class (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Lleft.mkQ (heckeInfty (p ^ (m + 1)) * heckeInfty p) =
      Lleft.mkQ (heckeInfty (p ^ (m + 2)) +
        (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m))) := by
  have hLHS : heckeInfty (p ^ (m + 1)) * heckeInfty p =
      ∑ i ∈ range (m + 2), (rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) + rowP p m i * Gm p 0 1) := by
    rw [heckeInfty_pow p hp (m + 1), heckeInfty_prime p hp, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add]; rfl
  have hhk : hk (pScal p) = Gm p 0 p := rfl
  have hB : ∑ i ∈ range (m + 2), rowP p m i * Gm p 0 1 =
      ∑ i ∈ range (m + 2), ∑ b ∈ range (p ^ (m + 2 - (i + 1))),
        Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) :=
    sum_congr rfl fun i hi => rowP_mul_diag p m i (by simpa [Nat.lt_succ_iff] using hi)
  have hC : Lleft.mkQ (∑ k ∈ range (m + 1), rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p *
        ∑ k ∈ range (m + 1), ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
    rw [Finset.mul_sum, Finset.smul_sum, map_sum, map_sum]
    exact sum_congr rfl fun k hk' =>
      rowP_succ_class p m k hp.pos (by simpa [Nat.lt_succ_iff] using hk')
  rw [hLHS, heckeInfty_pow p hp (m + 2), heckeInfty_pow p hp m, hhk, sum_add_distrib,
    sum_range_succ' (fun i => rowP p m i * (∑ b' ∈ range p, Gm 1 b' p)) (m + 1), hB,
    sum_range_succ' _ (m + 2), rowP_zero_class p m hp.pos, map_add, map_add, hC]
  simp only [map_add]
  abel

end RamanujanPeterssonGeneral
