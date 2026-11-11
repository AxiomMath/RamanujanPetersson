module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeCoset
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeSlash
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.HeckeQExp

/-!
# The slash-operator form of the Hecke eigenvalue identity

Let `f ∈ S_k(Γ₀(N))` satisfy `IsHeckeEigenformAt f p c` for a prime `p`. Then
`∑ f ∣[k] [[a, b], [0, p/a]] = c · f`, the sum over the matrices of `T_p^∞ = heckeInfty p`, indexed
by `idx_an2 p`. If moreover `p ∤ N`, `y` is primitive (`addOrderOf y = N`) and, for each matrix
`Mᵢ` of `T_p^∞`, `xᵢ` is primitive with `xᵢ · Mᵢ = y`, then
`∑ᵢ (f ∣[k] liftSL N xᵢ) ∣[k] Mᵢ = c · f ∣[k] liftSL N y`.

## Main definitions

* `idx_an2 p`: the pairs `⟨a, b⟩` with `a ∈ p.divisors` and `b < p / a`, indexing the matrices of
  `T_p^∞`.

## Main results

* `hecke_slash_an2`: `∑ f ∣[k] [[a, b], [0, p/a]] = c · f`.
* `slash_term_an2`: `γx M = σ M' γy` with `σ ∈ Γ₀(N)` gives
  `(f ∣[k] γx) ∣[k] M = (f ∣[k] M') ∣[k] γy`.
* `sum_slash_coset_an2`: `∑ᵢ (f ∣[k] liftSL N xᵢ) ∣[k] Mᵢ = c · f ∣[k] liftSL N y`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane

/-- The pairs `⟨a, b⟩` with `a ∈ p.divisors` and `b < p / a`: the index set of the matrices
`[[a, b], [0, p/a]]` of `T_p^∞ = heckeInfty p`. -/
def idx_an2 (p : ℕ) : Finset (Σ _ : ℕ, ℕ) := p.divisors.sigma fun a => Finset.range (p / a)

/-- For `a ∣ p`, `det [[a, b], [0, p/a]] = p`. -/
theorem det_upM_an2 (p a b : ℕ) (ha : a ∣ p) : (upM_an2 a b (p / a)).det = p := by
  rw [upM_an2, Matrix.det_fin_two_of]
  have : a * (p / a) = p := Nat.mul_div_cancel' ha
  simp only [mul_zero, sub_zero]
  exact_mod_cast this

/-- The `(1, 0)` entry of `upM_an2 a b d` is `0`. -/
theorem upM_an2_10 (a b d : ℕ) : upM_an2 a b d 1 0 = 0 := rfl

/-- The `(1, 1)` entry of `upM_an2 a b d` is `d`. -/
theorem upM_an2_11 (a b d : ℕ) : upM_an2 a b d 1 1 = (d : ℤ) := rfl

/-- The `(0, 0)` entry of `upM_an2 a b d` is `a`. -/
theorem upM_an2_00 (a b d : ℕ) : upM_an2 a b d 0 0 = (a : ℤ) := rfl

/-- The `(0, 1)` entry of `upM_an2 a b d` is `b`. -/
theorem upM_an2_01 (a b d : ℕ) : upM_an2 a b d 0 1 = (b : ℤ) := rfl

/-- `jj (upM_an2 a b d) z = d`: the denominator `cz + d` of `[[a, b], [0, d]]` is `d`. -/
theorem jj_upM_an2 (a b d : ℕ) (z : ℂ) : jj (upM_an2 a b d) z = (d : ℂ) := by
  simp only [jj, upM_an2_10, upM_an2_11, Int.cast_zero, zero_mul, zero_add, Int.cast_natCast]

/-- For `a ∣ p`, `0 < p` and `M = [[a, b], [0, p/a]]`:
`(g ∣[k] glM_an2 M) v = g (glM_an2 M • v) · p^(k-1) · (p/a)^(-k)`. -/
theorem slash_upM_an2 (k : ℤ) (g : ℍ → ℂ) (p a b : ℕ) (ha : a ∣ p) (hp : 0 < p) (v : ℍ) :
    (g ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      g (glM_an2 (upM_an2 a b (p / a)) • v) * (p : ℂ) ^ (k - 1) * ((p / a : ℕ) : ℂ) ^ (-k) := by
  have hd := det_upM_an2 p a b ha
  rw [slash_glM_an2 k g _ (by rw [hd]; exact_mod_cast hp), hd, jj_upM_an2]
  simp

/-- For `0 < det M`, `glM_an2 M • τ = ofComplex (mob M τ)`: `glM_an2 M` acts on `ℍ` by
`z ↦ (az + b)/(cz + d)`. -/
theorem glM_smul_eq_ofComplex_an2 (M : Mat2) (h : 0 < M.det) (τ : ℍ) :
    glM_an2 M • τ = ofComplex (mob M τ) := by
  apply UpperHalfPlane.ext
  rw [coe_smul_glM_an2 M h, ofComplex_apply_of_im_pos (mob_im h τ.im_pos)]

/-- If `f ∈ S_k(Γ₀(N))` satisfies `IsHeckeEigenformAt f p c` for a prime `p`, then
`∑_{⟨a, b⟩ ∈ idx_an2 p} (f ∣[k] [[a, b], [0, p/a]])(v) = c · f(v)` for `v ∈ ℍ`. -/
theorem hecke_slash_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (c : ℂ) (he : IsHeckeEigenformAt f p c) (v : ℍ) :
    ∑ i ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) v = c * f v := by
  have hpp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have H := hecke_qexp_eigen_an2 N k f p c he v
  have hdet : ∀ a, a ∣ p → ∀ b, 0 < (upM_an2 a b (p / a)).det := fun a ha b => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.pos
  have hterm : ∀ a b, a ∣ p → (⇑f ∣[k] glM_an2 (upM_an2 a b (p / a))) v =
      f (ofComplex (((a : ℕ) * (v : ℂ) + (b : ℂ)) / ((p / a : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((p / a : ℕ) : ℂ) ^ (-k) := by
    intro a b ha
    rw [slash_upM_an2 k _ p a b ha hpp.pos, glM_smul_eq_ofComplex_an2 _ (hdet a ha b)]
    simp only [mob, jj_upM_an2, upM_an2_00, upM_an2_01, Int.cast_natCast]
  have h1 : ∀ b : ℕ, (⇑f ∣[k] glM_an2 (upM_an2 1 b p)) v =
      f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) * (p : ℂ) ^ (k - 1) *
        (p : ℂ) ^ (-k) := by
    intro b
    have := hterm 1 b (one_dvd p)
    rwa [Nat.div_one] at this
  have h2 : (⇑f ∣[k] glM_an2 (upM_an2 p 0 1)) v =
      f (ofComplex (((p : ℂ) * (v : ℂ) + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ))) * (p : ℂ) ^ (k - 1) *
        ((1 : ℕ) : ℂ) ^ (-k) := by
    have := hterm p 0 dvd_rfl
    rwa [Nat.div_self hpp.pos] at this
  have hq : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = 1 / p := by
    rw [← zpow_add₀ hp0]
    have : (k - 1) + -k = -1 := by ring
    rw [this]; simp
  unfold idx_an2
  rw [Finset.sum_sigma, hpp.divisors, Finset.sum_pair hpp.one_lt.ne]
  simp only [Nat.div_one, Nat.div_self hpp.pos, Finset.range_one, Finset.sum_singleton]
  rw [← H, Finset.sum_congr rfl (fun b _ => h1 b), h2]
  have e : ∀ b : ℕ, f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) *
      (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) =
      1 / (p : ℂ) * f (ofComplex ((((1 : ℕ) : ℂ) * (v : ℂ) + (b : ℂ)) / (p : ℂ))) := by
    intro b; rw [mul_assoc, hq]; ring
  rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum]
  simp only [Nat.cast_one, one_zpow, mul_one]
  ring

/-- Let `f ∈ S_k(Γ₀(N))`, `γx, γy ∈ SL₂(ℤ)`, `σ ∈ Γ₀(N)` and let `M, M'` be integer matrices of
nonzero determinant with `γx · M = σ · M' · γy`. Then
`(f ∣[k] γx) ∣[k] glM_an2 M = (f ∣[k] glM_an2 M') ∣[k] γy`. -/
theorem slash_term_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k)
    (γx γy σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 N) (M M' : Mat2) (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : (γx : Mat2) * M = (σ : Mat2) * M' * (γy : Mat2)) :
    ((⇑f ∣[k] γx) ∣[k] glM_an2 M) = ((⇑f ∣[k] glM_an2 M') ∣[k] γy) := by
  have hdet : ∀ g : SL(2, ℤ), (g : Mat2).det ≠ 0 := fun g => by simp
  have hσ' : ⇑f ∣[k] glM_an2 (σ : Mat2) = ⇑f := by
    rw [glM_an2_sl]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hσ)
  rw [ModularForm.SL_slash f, ModularForm.SL_slash, ← glM_an2_sl, ← glM_an2_sl,
    ← SlashAction.slash_mul, ← glM_an2_mul _ _ (hdet _) hM, h, glM_an2_mul _ _ (by
      rw [Matrix.det_mul]; exact mul_ne_zero (hdet _) hM') (hdet _), glM_an2_mul _ _ (hdet _) hM',
    SlashAction.slash_mul, SlashAction.slash_mul, hσ']

/-- For `0 < p`, `⟨a, b⟩ ∈ idx_an2 p ↔ a ∣ p ∧ b < p / a`. -/
theorem mem_idx_an2 (p a b : ℕ) (hp : 0 < p) : (⟨a, b⟩ : Σ _ : ℕ, ℕ) ∈ idx_an2 p ↔ a ∣ p ∧ b < p / a := by
  simp [idx_an2, Nat.mem_divisors, hp.ne']

/-- Let `f ∈ S_k(Γ₀(N))` satisfy `IsHeckeEigenformAt f p c` for a prime `p ∤ N`, let
`addOrderOf y = N`, and for each `i = ⟨a, b⟩ ∈ idx_an2 p` let `x i` have additive order `N` and
satisfy `x i · Mᵢ = y`, where `Mᵢ = [[a, b], [0, p/a]]`. Then
`∑ᵢ ((f ∣[k] liftSL N (x i)) ∣[k] glM_an2 Mᵢ)(τ) = c · (f ∣[k] liftSL N y)(τ)`. -/
theorem sum_slash_coset_an2 (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma0 N) k) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) (c : ℂ) (he : IsHeckeEigenformAt f p c) (y : PVec N)
    (hy : addOrderOf y = N) (x : (Σ _ : ℕ, ℕ) → PVec N)
    (hx : ∀ i ∈ idx_an2 p, addOrderOf (x i) = N ∧
      rowAct N (x i) (upM_an2 i.1 i.2 (p / i.1)) = y) (τ : ℍ) :
    ∑ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      c * (⇑f ∣[k] liftSL N y) τ := by
  have hpp : p.Prime := Fact.out
  have hmem : ∀ i ∈ idx_an2 p, i.1 ∣ p ∧ i.2 < p / i.1 := fun i hi => by
    obtain ⟨a, b⟩ := i
    exact (mem_idx_an2 p a b hpp.pos).1 hi
  have hex : ∀ i ∈ idx_an2 p, ∃ (σ : SL(2, ℤ)) (j : Σ _ : ℕ, ℕ), σ ∈ Gamma0 N ∧ j ∈ idx_an2 p ∧
      ((liftSL N (x i) : SL(2, ℤ)) : Mat2) * upM_an2 i.1 i.2 (p / i.1) =
        (σ : Mat2) * upM_an2 j.1 j.2 (p / j.1) * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
    intro i hi
    obtain ⟨σ0, a', b', hσ, ha', hb', h⟩ := exists_coset_an2 N p hpN y (x i) hy (hx i hi).1 i.1 i.2
      (hmem i hi).1 (hmem i hi).2 (hx i hi).2
    exact ⟨σ0, ⟨a', b'⟩, hσ, (mem_idx_an2 p a' b' hpp.pos).2 ⟨ha', hb'⟩, h⟩
  choose! σ ψ hσ hψ hh using hex
  have hdet : ∀ a b, a ∣ p → (upM_an2 a b (p / a)).det ≠ 0 := fun a b ha => by
    rw [det_upM_an2 p a b ha]; exact_mod_cast hpp.ne_zero
  have step1 : ∀ i ∈ idx_an2 p,
      ((⇑f ∣[k] liftSL N (x i)) ∣[k] glM_an2 (upM_an2 i.1 i.2 (p / i.1))) τ =
      ((⇑f ∣[k] glM_an2 (upM_an2 (ψ i).1 (ψ i).2 (p / (ψ i).1))) ∣[k] liftSL N y) τ := by
    intro i hi
    have hj := hmem (ψ i) (hψ i hi)
    rw [slash_term_an2 N k f _ _ (σ i) (hσ i hi) _ _ (hdet _ _ (hmem i hi).1) (hdet _ _ hj.1)
      (hh i hi)]
  rw [Finset.sum_congr rfl step1]
  have hinj : Set.InjOn ψ (idx_an2 p) := by
    intro i hi j hj hij
    have hi' := hmem i hi
    have hj' := hmem j hj
    have := coset_inj_an2 N p (x i) (x j) y i.1 i.2 j.1 j.2 (ψ i).1 (ψ i).2 hi'.1 hi'.2 hj'.1 hj'.2
      hpp.pos (σ i) (σ j) (hh i hi) (by rw [hij]; exact hh j hj)
    obtain ⟨a, b⟩ := i
    obtain ⟨a₂, b₂⟩ := j
    simp only at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have himg : (idx_an2 p).image ψ = idx_an2 p :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact hψ i hi) (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (f := fun j : Σ _ : ℕ, ℕ =>
      ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ) hinj, himg]
  have hsum : ∑ j ∈ idx_an2 p, ((⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1))) ∣[k] liftSL N y) τ =
      ((∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) ∣[k] liftSL N y) τ := by
    rw [SlashAction.sum_slash]
    simp [Finset.sum_apply]
  rw [hsum]
  have hfun : (∑ j ∈ idx_an2 p, (⇑f ∣[k] glM_an2 (upM_an2 j.1 j.2 (p / j.1)))) = c • ⇑f := by
    funext v
    rw [Finset.sum_apply, hecke_slash_an2 N k f p c he v]
    rfl
  rw [hfun, ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.smul_slash]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (liftSL N y))) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left]
    simp
  rw [hσ]
  rfl

end RamanujanPeterssonGeneral
