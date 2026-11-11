module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEnd
public import RamanujanPetersson.Modular.Deuring.Exists.SS.CM
public import RamanujanPetersson.Modular.Deuring.Exists.SS.HurwitzVal
public import RamanujanPetersson.Modular.Deuring.Lower.Ordinary
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Forms
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS

/-!
# The lower bound for `t = 0`, `n` odd

For `q = pⁿ` with `n` odd, `(q - 1)/2 · hurwitzP p (4q) ≤ traceCount F_q 0`. Let `X` be a complete
set of representatives of the curves of trace `0`, so that `traceCount 0 = (q - 1) ∑_X 1/#Aut`,
with `#Aut ≤ 2` on `X`. Take `x₁` with `End = ℤ[√-p]` (for `p ≡ 3 mod 4` the curve `y² = x³ + x`,
whose cubic has the single root `0`), and for `p ≡ 3 mod 4` also `x₂ : y² = x³ - x`, with `End` the
maximal order of `ℚ(√-p)`. Since `#Cl(End) ≤ #{z ∈ X | endIndex z = endIndex xᵢ}`
(`card_classGroup_le_of_sq_lt`) and `#Cl(O) = h` (`card_classGroup_eq_primFormCount`), at least
`h(-4p)` (resp. `h(-p)`) elements of `X` have `endIndex = endIndex xᵢ`, and
`endIndex x₁ ≠ endIndex x₂` (`endIndex² · 4p = 4q` against `endIndex² · p = 4q`). The value of
`hurwitzP p (4q)` (`hurwitzP_four_pow_odd`) concludes.

## Main results

* `card_filter_endIndex_ge`: at least `primFormCount (4m - s²)` representatives share the index of
  `x`.
* `traceCount_zero_ge_odd`: the lower bound for `t = 0` and `n` odd.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- Let `X` represent each nonsingular `(a, b)` over `F_{pⁿ}` of trace `0` up to `scaleAB`, with no
two elements of `X` related by `scaleAB`. If `x` has trace `0` and `End_F(E_x) = ℤ ⊕ ℤω` with
`ω² = sω - m`, `s² - 4m < 0`, then at least `primFormCount (4m - s²)` elements `z ∈ X` have
`endIndex z = endIndex x`. -/
lemma card_filter_endIndex_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = 0 → ∃ z ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u z = y)
    (hdist : ∀ z ∈ X, ∀ w ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u z = w → z = w)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic] (h0 : traceFrob (shortW x.1 x.2) = 0) (hn : 1 ≤ n)
    (ω : EndF x) (s m : ℤ)
    (hbasis : ∀ z : EndF x, ∃! uv : ℤ × ℤ, z = (uv.1 : EndF x) + (uv.2 : EndF x) * ω)
    (hω : ω ^ 2 = (s : EndF x) * ω - (m : EndF x)) (hd : s ^ 2 - 4 * m < 0) :
    primFormCount (4 * m - s ^ 2) ≤ #{z ∈ X | endIndex z = endIndex x} := by
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  have ht : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Fintype.card (GaloisField p n) : ℤ) := by
    rw [← traceFrob_eq_frobeniusTrace, h0, hcard]
    have hp0 : 0 < p := by omega
    have : (0 : ℤ) < (p : ℤ) ^ n := by positivity
    push_cast; nlinarith
  have h := card_classGroup_le_of_sq_lt (p := p) hp5 x hx ht X
    (fun y hy hty => hcomplete y hy (by rw [hty, h0])) hdist
  letI := commEnd (shortW x.1 x.2) ht
  have hL := card_classGroup_eq_primFormCount (EndF x) ω s m hbasis hω hd
  rw [hL] at h
  exact h

/-- `autCard x ≥ 1`: `u = 1` fixes every `x`. -/
lemma autCard_pos {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F × F) : 0 < autCard x := by
  unfold autCard
  refine Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [scaleAB]⟩⟩

/-- If `4a³ + 27b² ≠ 0` over `ZMod p`, the same holds for the images of `a, b` in
`GaloisField p n`. -/
lemma bc_nonsing (p n : ℕ) [Fact p.Prime] (x : ZMod p × ZMod p)
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) :
    4 * (bcAB p n x).1 ^ 3 + 27 * (bcAB p n x).2 ^ 2 ≠ 0 := by
  intro h
  apply hx
  apply (algebraMap (ZMod p) (GaloisField p n)).injective
  simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using h

/-- `-1` is not a square modulo a prime `p ≡ 3 mod 4`. -/
lemma not_isSquare_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : ¬ IsSquare (-1 : ZMod p) := by
  intro h
  have := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 h
  omega

/-- `ZMod p` does not have characteristic `2` for `p ≥ 5`. -/
lemma ringChar_ne_two (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

/-- For `e₁ ≠ e₂`, the elements of `X` with `f z = e₁` and those with `f z = e₂` are disjoint. -/
lemma disjoint_filter_ne {α : Type*} [DecidableEq α] (X : Finset α) (f : α → ℕ) (e₁ e₂ : ℕ)
    (h : e₁ ≠ e₂) : Disjoint (X.filter fun z => f z = e₁) (X.filter fun z => f z = e₂) := by
  rw [Finset.disjoint_filter]; intro z _ h1 h2; exact h (h1.symm.trans h2)

/-- For a prime `p ≥ 5` and `n` odd,
`(pⁿ - 1)/2 · hurwitzP p (4pⁿ) ≤ traceCount (GaloisField p n) 0`. -/
theorem traceCount_zero_ge_odd (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n) ≤ (traceCount (GaloisField p n) 0 : ℚ) := by
  have hn1 : 1 ≤ n := hn.pos
  obtain ⟨k, rfl⟩ := hn
  have hc : ∀ m : ℕ, 0 < m → m < p → ((m : ℕ) : GaloisField p (2 * k + 1)) ≠ 0 := fun m hm hmp h0 => by
    rw [CharP.cast_eq_zero_iff (GaloisField p (2 * k + 1)) p] at h0
    exact absurd (Nat.le_of_dvd hm h0) (by omega)
  have h2 : (2 : GaloisField p (2 * k + 1)) ≠ 0 := by simpa using hc 2 (by norm_num) (by omega)
  have h3 : (3 : GaloisField p (2 * k + 1)) ≠ 0 := by simpa using hc 3 (by norm_num) (by omega)
  obtain ⟨X, hX, hdist, hcomplete, hTC⟩ := exists_complete_reps_traceCount h2 h3 0
  have hcard : Fintype.card (GaloisField p (2 * k + 1)) = p ^ (2 * k + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p _ (by omega)
  rw [hurwitzP_four_pow_odd p hp5 k]
  have key : ∀ S ⊆ X, ((p : ℚ) ^ (2 * k + 1) - 1) / 2 * (S.card : ℚ) ≤
      (traceCount (GaloisField p (2 * k + 1)) 0 : ℚ) := by
    intro S hS
    rw [hTC, hcard]
    push_cast
    have hq : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have : (S.card : ℚ) / 2 ≤ ∑ x ∈ X, 1 / (autCard x : ℚ) := by
      calc (S.card : ℚ) / 2 = ∑ x ∈ S, (1 / 2 : ℚ) := by simp [Finset.sum_const]; ring
        _ ≤ ∑ x ∈ S, 1 / (autCard x : ℚ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := hX x (hS hx)
          have := autCard_le_two_of_traceFrob_zero p hp5 _ ⟨k, rfl⟩ x hx1 hx2
          have hp := autCard_pos x
          exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast this)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    nlinarith
  have hX' : ∀ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 → traceFrob (shortW x.1 x.2) = 0 →
      traceFrob (shortW (bcAB p (2 * k + 1) x).1 (bcAB p (2 * k + 1) x).2) = 0 := by
    intro x hx h0
    have := traceFrob_baseChange_of_traceFrob_eq_zero p hp5 x.1 x.2 hx h0 (2 * k + 1) (by omega)
    simpa using this
  have hell : ∀ x : ZMod p × ZMod p, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 →
      (shortW (bcAB p (2 * k + 1) x).1 (bcAB p (2 * k + 1) x).2).IsElliptic := fun x hx =>
    shortW_isElliptic h2 _ _ (bc_nonsing p _ x hx)
  have hpow : (0 : ℤ) < (p : ℤ) ^ (2 * k + 1) := by
    have : 0 < p := by omega
    positivity
  have hp0z : (0 : ℤ) < p := by omega
  by_cases hp4 : p % 4 = 3
  · rw [ite_eq_left hp4]
    have hc1 : traceFrob (shortW (1 : ZMod p) 0) = 0 :=
      traceFrob_shortW_a_zero_of_not_isSquare (ringChar_ne_two p hp5) (not_isSquare_neg_one p hp4) 1 one_ne_zero
    have hc2 : traceFrob (shortW (-1 : ZMod p) 0) = 0 :=
      traceFrob_shortW_a_zero_of_not_isSquare (ringChar_ne_two p hp5) (not_isSquare_neg_one p hp4) (-1) (neg_ne_zero.2 one_ne_zero)
    have hz2 : (2 : ZMod p) ≠ 0 := by
      have := ZMod.natCast_eq_zero_iff 2 p |>.not
      simpa using this.2 (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    have hn1 : 4 * (1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by
      simp only [one_pow, zero_pow two_ne_zero, mul_zero, add_zero, mul_one]
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero hz2 hz2
    have hn2 : 4 * (-1 : ZMod p) ^ 3 + 27 * (0 : ZMod p) ^ 2 ≠ 0 := by
      simpa using hn1
    let x₁ : ZMod p × ZMod p := (1, 0)
    let x₂ : ZMod p × ZMod p := (-1, 0)
    haveI := hell x₁ hn1
    haveI := hell x₂ hn2
    have hnon1 : ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
        X ^ 3 + x₁.1 * X + x₁.2 = (X - e₁) * (X - e₂) * (X - e₃) := by
      rintro ⟨e₁, e₂, e₃, he⟩
      have hr : ∀ e, (e = e₁ ∨ e = e₂ ∨ e = e₃) → e = 0 := by
        intro e hee
        have h0 : e ^ 3 + 1 * e + 0 = 0 := by
          have := he e
          rcases hee with rfl | rfl | rfl <;> simpa [x₁] using this
        have : e * (e ^ 2 + 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd ⟨e, by linear_combination -h⟩ (not_isSquare_neg_one p hp4)
      have := he 1
      rw [hr e₁ (Or.inl rfl), hr e₂ (Or.inr (Or.inl rfl)), hr e₃ (Or.inr (Or.inr rfl))] at this
      simp [x₁] at this
    have hsp2 : ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
        X ^ 3 + x₂.1 * X + x₂.2 = (X - e₁) * (X - e₂) * (X - e₃) :=
      ⟨0, 1, -1, fun X => by simp [x₂]; ring⟩
    obtain ⟨ω₁, hb₁, hω₁, hi₁⟩ := exists_endBasis_sqrt p hp5 (2 * k + 1) ⟨k, rfl⟩ x₁ hn1 hc1 (Or.inr hnon1)
    obtain ⟨ω₂, hb₂, hω₂, hi₂⟩ := exists_endBasis_half p hp5 hp4 (2 * k + 1) ⟨k, rfl⟩ x₂ hn2 hc2 hsp2
    have hF₁ := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₁)
      (bc_nonsing p _ x₁ hn1) (hX' x₁ hn1 hc1) (by omega) ω₁ 0 p hb₁ (by simpa using hω₁) (by nlinarith [hp0z])
    have hF₂ := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₂)
      (bc_nonsing p _ x₂ hn2) (hX' x₂ hn2 hc2) (by omega) ω₂ 1 ((p + 1) / 4) hb₂ (by simpa using hω₂) (by omega)
    have hne : endIndex (bcAB p (2 * k + 1) x₁) ≠ endIndex (bcAB p (2 * k + 1) x₂) := by
      intro h
      rw [h] at hi₁
      have e1 : ((endIndex (bcAB p (2 * k + 1) x₂) : ℕ) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ (2 * k + 1) := hi₁
      have e2 : ((endIndex (bcAB p (2 * k + 1) x₂) : ℕ) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ (2 * k + 1) := hi₂
      have hp0 : (0 : ℤ) < p := by omega
      nlinarith [sq_nonneg ((endIndex (bcAB p (2 * k + 1) x₂) : ℕ) : ℤ)]
    have hdisj := disjoint_filter_ne X endIndex _ _ hne
    have hm4 : 4 * (((p + 1) / 4 : ℤ)) - 1 ^ 2 = p := by omega
    rw [hm4] at hF₂
    have hm0 : 4 * (p : ℤ) - 0 ^ 2 = 4 * p := by ring
    rw [hm0] at hF₁
    have hk := key _ (Finset.union_subset (Finset.filter_subset _ X) (Finset.filter_subset _ X)
      : X.filter (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₁)) ∪
        X.filter (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₂)) ⊆ X)
    rw [Finset.card_union_of_disjoint hdisj] at hk
    refine le_trans ?_ hk
    have hq : (0 : ℚ) ≤ ((p : ℚ) ^ (2 * k + 1) - 1) / 2 := by
      have : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    apply mul_le_mul_of_nonneg_left _ hq
    push_cast
    have := (Nat.cast_le (α := ℚ)).2 (Nat.add_le_add hF₁ hF₂)
    push_cast at this
    exact this
  · rw [ite_eq_right hp4]
    obtain ⟨x₀, hx₀, h0₀⟩ := exists_traceFrob_zero_zmod p hp5
    haveI := hell x₀ hx₀
    obtain ⟨ω, hb, hω, hi⟩ := exists_endBasis_sqrt p hp5 (2 * k + 1) ⟨k, rfl⟩ x₀ hx₀ h0₀ (Or.inl (by
      rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega))
    have hF := card_filter_endIndex_ge p hp5 (2 * k + 1) X hcomplete hdist (bcAB p _ x₀)
      (bc_nonsing p _ x₀ hx₀) (hX' x₀ hx₀ h0₀) (by omega) ω 0 p hb (by simpa using hω) (by nlinarith [hp0z])
    have hm0 : 4 * (p : ℤ) - 0 ^ 2 = 4 * p := by ring
    rw [hm0] at hF
    have hk := key _ (Finset.filter_subset (fun z => endIndex z = endIndex (bcAB p (2 * k + 1) x₀)) X)
    refine le_trans ?_ hk
    have hq : (0 : ℚ) ≤ ((p : ℚ) ^ (2 * k + 1) - 1) / 2 := by
      have : (1 : ℚ) ≤ (p : ℚ) ^ (2 * k + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hF) hq

end RamanujanPetersson
