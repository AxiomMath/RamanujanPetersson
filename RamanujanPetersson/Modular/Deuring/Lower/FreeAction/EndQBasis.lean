module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.QuadDuality
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTate
public import RamanujanPetersson.Modular.Deuring.Tate.EndFree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary

/-!
# A `ℤ`-basis `1, ω` of `End_F(E)` for `a_E² < 4q`

For an elliptic curve `E` over a finite field `F` with `a_E² < 4q`, `q = #F`, the ring `End_F(E)`
has a `ℤ`-basis of the form `1, ω`, and `ω` satisfies `ω² = sω - m` with
`s = deg (ω + 1) - deg ω - 1` and `m = deg ω` (Cayley–Hamilton). For ordinary `E` this gives a
`QBasis` of `O = End_F(E)` (`OrdinaryEnd hW`).

## Main results

* `exists_basis_one_omega`: for `a_E² < 4q`, `End_F(E)` has a `ℤ`-basis `1, ω`.
* `nonempty_qBasis_ordinaryEnd`: for ordinary `E`, `OrdinaryEnd hW` has a `QBasis`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F]

/-- For an elliptic curve `W` over a finite field `F` with `a_W² < 4q`, `q = #F`, there is
`ω ∈ End_F(W)` such that every `f ∈ End_F(W)` is `u + vω` for a unique pair `(u, v) ∈ ℤ × ℤ`. -/
theorem exists_basis_one_omega (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    ∃ ω : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! uv : ℤ × ℤ,
        f = (uv.1 : Hom W.toAffine W.toAffine) + (uv.2 : Hom W.toAffine W.toAffine) * ω := by
  classical
  obtain ⟨e₁, e₂, he⟩ := exists_basis_hom_of_sq_lt W ht
  obtain ⟨⟨a, b⟩, h1, -⟩ := he 1
  simp only at h1
  have hg : Int.gcd a b = 1 := by
    have hne : Int.gcd a b ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      simp only [Hom.one_def, zero_smul, add_zero] at h1
      exact one_ne_zero h1
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    set g : ℤ := (Int.gcd a b : ℤ) with hgdef
    have hg0 : g ≠ 0 := by simpa [hgdef] using hne
    have hu : g • (a' • e₁ + b' • e₂) = (1 : Hom W.toAffine W.toAffine) := by
      rw [h1, ha', hb', smul_add, smul_smul, smul_smul]
    obtain ⟨n, hn⟩ := Hom.mem_range_of_zsmul_mem_range (W := W.toAffine)
      (R := ℤ) (ι := Int.castRingHom _) (Int.cast_injective) (f := a' • e₁ + b' • e₂) (N := g)
      hg0 ⟨1, by rw [map_one]; exact hu.symm⟩
    have h2 : ((g * n : ℤ) : Hom W.toAffine W.toAffine) = 1 := by
      rw [← hu, ← hn]
      simp [zsmul_eq_mul]
    have h3 : g * n = 1 :=
      Int.cast_injective (α := Hom W.toAffine W.toAffine) (by rw [h2]; simp)
    have h4 : g = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h3
    omega
  have hbez := Int.gcd_eq_gcd_ab a b
  rw [hg] at hbez
  set d' := Int.gcdA a b with hd'
  set c : ℤ := -Int.gcdB a b with hc
  have hdet : a * d' - b * c = 1 := by
    rw [hc]; push_cast at hbez; linarith
  have key : ∀ u v : ℤ, (u : Hom W.toAffine W.toAffine) +
      (v : Hom W.toAffine W.toAffine) * (c • e₁ + d' • e₂) =
      (u * a + v * c) • e₁ + (u * b + v * d') • e₂ := by
    intro u v
    have hu : (u : Hom W.toAffine W.toAffine) = u • (1 : Hom W.toAffine W.toAffine) :=
      (zsmul_one u).symm
    have hv : (v : Hom W.toAffine W.toAffine) * (c • e₁ + d' • e₂) = v • (c • e₁ + d' • e₂) :=
      (zsmul_eq_mul (c • e₁ + d' • e₂) v).symm
    rw [hu, hv, h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_smul, add_smul]
    abel
  refine ⟨c • e₁ + d' • e₂, fun f => ?_⟩
  obtain ⟨⟨c1, c2⟩, hf, huniq⟩ := he f
  simp only at hf huniq
  refine ⟨(c1 * d' - c2 * c, c2 * a - c1 * b), ?_, ?_⟩
  · simp only
    rw [key, hf]
    have e1 : (c1 * d' - c2 * c) * a + (c2 * a - c1 * b) * c = c1 := by
      linear_combination c1 * hdet
    have e2 : (c1 * d' - c2 * c) * b + (c2 * a - c1 * b) * d' = c2 := by
      linear_combination c2 * hdet
    rw [e1, e2]
  · rintro ⟨u, v⟩ huv
    simp only at huv
    rw [key] at huv
    have := huniq (u * a + v * c, u * b + v * d') huv
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1', h2'⟩ := this
    simp only [Prod.mk.injEq]
    constructor
    · linear_combination d' * h1' - c * h2' - u * hdet
    · linear_combination a * h2' - b * h1' - v * hdet

variable {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- For an ordinary elliptic curve `W` over a finite field `F`, the ring `O = End_F(W)`
(`OrdinaryEnd hW`) has a `QBasis`: a `ℤ`-basis `1, ω` with `ω² = sω - m` for some `s, m ∈ ℤ`. -/
theorem nonempty_qBasis_ordinaryEnd (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsOrdinary p) : Nonempty (QBasis (OrdinaryEnd hW)) := by
  have := Fintype.ofFinite F
  have ht := sq_lt_four_card_of_isOrdinary W hW
  have ht' : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := ht
  obtain ⟨ω, hω⟩ := exists_basis_one_omega W ht'
  set φ := OrdinaryEnd.ringEquiv hW with hφ
  refine ⟨⟨φ.symm ω,
    QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1,
    (ω.degree : ℤ), ?_, ?_⟩⟩
  · intro z
    obtain ⟨uv, h, huniq⟩ := hω (φ z)
    refine ⟨uv, φ.injective ?_, fun uv' h' => huniq uv' ?_⟩
    · simpa [map_add, map_mul, map_intCast] using h
    · simpa [map_add, map_mul, map_intCast] using congrArg φ h'
  · apply φ.injective
    have h := Hom.mul_self_eq_polar_smul_sub_degree ω
    have e1 :
        (QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1 : ℤ) • ω =
          ((QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) ω 1 : ℤ) :
            Hom W.toAffine W.toAffine) * ω := zsmul_eq_mul _ _
    have e2 : ((ω.degree : ℤ)) • (1 : Hom W.toAffine W.toAffine) =
        ((ω.degree : ℤ) : Hom W.toAffine W.toAffine) := zsmul_one _
    rw [e1, e2] at h
    simpa [map_sub, map_mul, map_pow, map_intCast, pow_two] using h

end RamanujanPetersson
