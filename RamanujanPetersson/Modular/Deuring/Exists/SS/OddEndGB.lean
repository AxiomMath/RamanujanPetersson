module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndTors

/-!
# If the cubic splits over `F_p`, `End ≠ ℤ[φ]`

`φ` fixes every `2`-torsion point `(x, 0)` (`x = ι e_i`, so `xᵖ = x`, and `φ (x, 0) = (xᵖ, 0ᵖ)`);
so every `α = u + vφ` acts on a `2`-torsion point `P` as `(u+v)•P ∈ {0, P}`. The three points
`(ι e_i, 0)` are distinct (`4a³+27b² ≠ 0`; with `e₁+e₂+e₃ = 0` etc. from the factorisation at
`X = 0, 1, -1`) and nonzero, so one is neither `0` nor `P`.

## Main results

* `not_all_poly_of_split`: if the endomorphisms act transitively on the nonzero `2`-torsion, not
  every endomorphism is `u + vφ`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

universe u

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny

/-- Let `X³ + aX + b = (X - e₁)(X - e₂)(X - e₃)` over `ZMod p` (`p ≥ 5`) with `4a³ + 27b² ≠ 0`,
`V = shortW (ι a) (ι b)`, and `φ ∈ End(V)` acting on points over an algebraically closed `K` by
`(x, y) ↦ (xᵖ, yᵖ)`. If some `P` with `2 • P = 0` is carried to every `Q` with `2 • Q = 0` by an
endomorphism of `V`, then not every endomorphism of `V` is `u + vφ` with `u, v ∈ ℤ`. -/
theorem not_all_poly_of_split (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {F : Type u} [Field F]
    (ι : ZMod p →+* F) (a b : ZMod p) (hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (V : WeierstrassCurve F) (hV : V = shortW (ι a) (ι b)) [V.IsElliptic]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    [(V.toAffine.map (algebraMap F K)).IsElliptic]
    (φ : Hom V.toAffine V.toAffine)
    (hφ : ∀ (x y : K) (h : (V.toAffine.map (algebraMap F K)).Nonsingular x y),
        ∃ h' : (V.toAffine.map (algebraMap F K)).Nonsingular (x ^ p) (y ^ p),
          (φ.map (algebraMap F K)).pointMap (Point.some x y h) = Point.some (x ^ p) (y ^ p) h')
    (e₁ e₂ e₃ : ZMod p)
    (hs : ∀ X : ZMod p, X ^ 3 + a * X + b = (X - e₁) * (X - e₂) * (X - e₃))
    (hgen : ∃ P : (V.toAffine.map (algebraMap F K)).Point, 2 • P = 0 ∧
      ∀ Q : (V.toAffine.map (algebraMap F K)).Point, 2 • Q = 0 →
        ∃ α : Hom V.toAffine V.toAffine, (α.map (algebraMap F K)).pointMap P = Q) :
    ¬ ∀ z : Hom V.toAffine V.toAffine, ∃ uv : ℤ × ℤ,
      z = ((uv.1 : ℤ) : Hom V.toAffine V.toAffine) +
        ((uv.2 : ℤ) : Hom V.toAffine V.toAffine) * φ := by
  intro H
  set κ : ZMod p →+* K := (algebraMap F K).comp ι with hκ
  have h2p : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply h2p
    apply κ.injective
    rw [map_ofNat, map_zero]
    exact h
  have hVK : V.toAffine.map (algebraMap F K) = shortW (κ a) (κ b) := by
    change V.map (algebraMap F K) = _
    rw [hV, shortW_map]; rfl
  have hd : 4 * (κ a) ^ 3 + 27 * (κ b) ^ 2 ≠ 0 := by
    intro h; apply hab; apply κ.injective
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]; exact h
  have hs0 := hs 0
  have hs1 := hs 1
  have hsm := hs (-1)
  have hsum : e₁ + e₂ + e₃ = 0 := by
    apply mul_left_cancel₀ h2p
    linear_combination hs1 + hsm - 2 * hs0
  have ha : a = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ := by
    apply mul_left_cancel₀ h2p
    linear_combination hs1 - hsm
  have hb : b = -(e₁ * e₂ * e₃) := by linear_combination hs0
  have hid : ∀ x : K, x ^ 3 + κ a * x + κ b = (x - κ e₁) * (x - κ e₂) * (x - κ e₃) := by
    intro x
    have h1 := congrArg κ hsum
    have h2' := congrArg κ ha
    have h3 := congrArg κ hb
    simp only [map_add, map_mul, map_neg, map_zero] at h1 h2' h3
    rw [h2', h3]
    linear_combination (x ^ 2) * h1
  have hrootK : ∀ i : ZMod p, i = e₁ ∨ i = e₂ ∨ i = e₃ →
      (κ i) ^ 3 + κ a * κ i + κ b = 0 := by
    intro i hi
    rw [hid]
    rcases hi with rfl | rfl | rfl <;> ring
  have hfix : ∀ Q : (V.toAffine.map (algebraMap F K)).Point, Q + Q = 0 →
      (φ.map (algebraMap F K)).pointMap Q = Q := by
    intro Q hQ
    rcases shortW_two_torsion h2 hVK hQ with rfl | ⟨x, hx, hxr, rfl⟩
    · exact Hom.pointMap_zero _
    · obtain ⟨h', he⟩ := hφ x 0 hx
      rw [he]
      have hx3 : (x - κ e₁) * (x - κ e₂) * (x - κ e₃) = 0 := by rw [← hid]; exact hxr
      have hxp : x ^ p = x := by
        rcases mul_eq_zero.1 hx3 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
          · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
        · rw [sub_eq_zero.1 h, ← map_pow, ZMod.pow_card]
      simp only [hxp, zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨P, hP2, hP⟩ := hgen
  have hPP : P + P = 0 := by rw [← two_nsmul]; exact hP2
  have hPfix := hfix P hPP
  have hzs : ∀ k : ℤ, k • P = 0 ∨ k • P = P := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · left; rw [mul_comm, mul_zsmul, two_zsmul, hPP, smul_zero]
    · right; rw [add_zsmul, mul_comm, mul_zsmul, two_zsmul, hPP, smul_zero, zero_add, one_zsmul]
  have hcast : ∀ (n : ℤ) (Q : (V.toAffine.map (algebraMap F K)).Point),
      ((n : Hom (V.toAffine.map (algebraMap F K)) (V.toAffine.map (algebraMap F K)))).pointMap Q
        = n • Q := by
    intro n Q
    rw [← Int.smul_one_eq_cast, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap]
  have hα : ∀ α : Hom V.toAffine V.toAffine, ∃ k : ℤ,
      (α.map (algebraMap F K)).pointMap P = k • P := by
    intro α
    obtain ⟨⟨u, v⟩, hα⟩ := H α
    refine ⟨u + v, ?_⟩
    have h := congrArg (Hom.mapRingHom (algebraMap F K)) hα
    simp only [map_mul, map_add, map_intCast, Hom.mapRingHom_apply] at h
    rw [h, Hom.add_pointMap, Hom.mul_def, Hom.comp_pointMap, hPfix, hcast, hcast, add_zsmul]
  have hQ : ∀ i : ZMod p, (i = e₁ ∨ i = e₂ ∨ i = e₃) →
      ∃ hn : (V.toAffine.map (algebraMap F K)).Nonsingular (κ i) 0,
        Point.some (κ i) 0 hn = P := by
    intro i hi
    have hn := shortW_nonsingular_of_root hVK hd (hrootK i hi)
    refine ⟨hn, ?_⟩
    obtain ⟨α, hαP⟩ := hP (Point.some (κ i) 0 hn) (by
      rw [two_nsmul]; exact shortW_some_add_self hVK hn)
    obtain ⟨k, hk⟩ := hα α
    rw [hk] at hαP
    rcases hzs k with h | h
    · rw [h] at hαP
      exact absurd hαP.symm (by simp)
    · rw [h] at hαP; exact hαP.symm
  obtain ⟨hn1, h1⟩ := hQ e₁ (Or.inl rfl)
  obtain ⟨hn2, h2'⟩ := hQ e₂ (Or.inr (Or.inl rfl))
  have hee : e₁ = e₂ := by
    have := (Point.some.inj (h1.trans h2'.symm)).1
    exact κ.injective this
  apply hab
  have he3 : e₃ = -(e₁ + e₂) := by linear_combination hsum
  rw [ha, hb, he3, ← hee]
  ring

end RamanujanPetersson
