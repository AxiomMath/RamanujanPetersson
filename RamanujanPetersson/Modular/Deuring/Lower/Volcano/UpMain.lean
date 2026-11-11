module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Compare
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpGeom
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpBasis

/-!
# Ascending `ℓ`-isogenies

Let `φ : E_x → E_y` be an isogeny of prime degree `ℓ ≠ p` between ordinary curves over
`GaloisField p n`, whose geometric kernel has order `ℓ` and is stable under `End_F(E_x)`, with
`endIndex x ∣ endIndex y ∣ ℓ · endIndex x`. If `End_F(E_x)` has a `ℤ`-basis `1, ω` with
`ω² = s ω - m` and some `r` has `ℓ ∣ s - 2r` and `ℓ² ∣ r² - s r + m`, then
`endIndex y = ℓ · endIndex x`.

## Main results

* `Up.hom_relations`: transport of an endomorphism and of its quadratic relation along an isogeny
  with a dual.
* `endIndex_eq_mul_core`: `endIndex y = ℓ · endIndex x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Up

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- Let `Φ : W₁ → W₂` and `Ψ : W₂ → W₁` satisfy `Ψ ∘ Φ = ℓ` and `Φ ∘ Ψ = ℓ` with `ℓ ≠ 0`. If
`β0 ∘ Φ = Φ ∘ ω0` and `ω0² = s ω0 - m`, then `Ψ ∘ β0 = ω0 ∘ Ψ` and `β0² = s β0 - m`. -/
theorem hom_relations {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (ℓ : ℕ)
    (hℓ : ℓ ≠ 0) (Φ : Hom W₁.toAffine W₂.toAffine) (Ψ : Hom W₂.toAffine W₁.toAffine)
    (hΨΦ : Ψ.comp Φ = ℓ • Hom.id W₁.toAffine) (hΦΨ : Φ.comp Ψ = ℓ • Hom.id W₂.toAffine)
    (ω0 : Hom W₁.toAffine W₁.toAffine) (β0 : Hom W₂.toAffine W₂.toAffine)
    (hβ : β0.comp Φ = Φ.comp ω0) (s m : ℤ)
    (hω0 : ω0.comp ω0 = s • ω0 - m • Hom.id W₁.toAffine) :
    Ψ.comp β0 = ω0.comp Ψ ∧
      β0.comp β0 = s • β0 - m • Hom.id W₂.toAffine := by
  have key : ∀ {V : WeierstrassCurve F} [V.IsElliptic] (Z : Hom W₂.toAffine V.toAffine),
      Z.comp Φ = 0 → Z = 0 := by
    intro V _ Z hZ
    have h1 : ℓ • Z = 0 := by
      have := congrArg (fun T => T.comp Ψ) hZ
      simp only [Hom.comp_assoc, hΦΨ, Hom.comp_nsmul, Hom.comp_id, Hom.zero_comp] at this
      exact this
    exact eq_zero_of_nsmul_eq_zero hℓ h1
  refine ⟨?_, ?_⟩
  · apply sub_eq_zero.1
    apply key
    rw [Hom.sub_comp, Hom.comp_assoc, hβ, ← Hom.comp_assoc, hΨΦ, Hom.comp_assoc, hΨΦ,
      Hom.comp_nsmul, Hom.comp_id, Hom.nsmul_comp, Hom.id_comp, sub_self]
  · apply sub_eq_zero.1
    apply key
    have e1 : (β0.comp β0).comp Φ = Φ.comp (ω0.comp ω0) := by
      rw [Hom.comp_assoc, hβ, ← Hom.comp_assoc, hβ, Hom.comp_assoc]
    rw [Hom.sub_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, e1, hω0, hβ,
      Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id]
    abel

end RamanujanPetersson.Up

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- Let `p ≥ 5`, `n ≥ 1`, `E_x` ordinary over `GaloisField p n`, `ℓ ≠ p` prime, and `φ : E_x → E_y`
an isogeny of degree `ℓ` whose geometric kernel has order `ℓ` and is stable under `End_F(E_x)`,
with `endIndex x ∣ endIndex y ∣ ℓ * endIndex x`. Let `1, ω` be a `ℤ`-basis of `End_F(E_x)` with
`ω² = s ω - m` and `(endIndex x)² (4m - s²) = 4pⁿ - t²`, `t` the trace of `E_x`. If `s - 2r = ℓ c`
and `r² - s r + m = ℓ² d`, then `endIndex y = ℓ * endIndex x`. -/
theorem endIndex_eq_mul_core (hp5 : 5 ≤ p) (hn : 1 ≤ n) (x y : GaloisField p n × GaloisField p n)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStable x (geomKer φ))
    (hdiv : endIndex x ∣ endIndex y ∧ endIndex y ∣ ℓ * endIndex x)
    (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (s m r c d : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hdisc : (endIndex x : ℤ) ^ 2 * (4 * m - s ^ 2) =
      4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2)
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    endIndex y = ℓ * endIndex x := by
  classical
  by_contra hne
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := nonsing_of_isElliptic x
  have hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 := nonsing_of_isElliptic y
  have hWy := isOrdinary_of_isogeny p n x y hW φ
  have hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  have heq : endIndex y = endIndex x := by
    obtain ⟨j, hj⟩ := hdiv.1
    obtain ⟨k, hk⟩ := hdiv.2
    have hj' : j ∣ ℓ := by
      have : endIndex x * j ∣ endIndex x * ℓ := by rw [← hj, mul_comm]; exact hdiv.2
      exact (Nat.mul_dvd_mul_iff_left hpos).1 this
    rcases (Nat.dvd_prime hℓ).1 hj' with h1 | h1
    · rw [hj, h1, mul_one]
    · exfalso; apply hne; rw [hj, h1, mul_comm]
  obtain ⟨ω', s', m', huniq', hω', hdisc'⟩ := exists_basis_endF p hp5 n hn y hy hWy
  have htr : traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) :=
    traceFrob_eq_of_isogeny x y φ
  have hΔ : 4 * m - s ^ 2 = 4 * m' - s' ^ 2 := by
    have h1 : (endIndex x : ℤ) ^ 2 * (4 * m' - s' ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2 := by
      rw [← heq, ← htr]; exact hdisc'
    have hne : (endIndex x : ℤ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hdisc.trans h1.symm)
  set Φ : Hom (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id (shortW x.1 x.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id (shortW y.1 y.2).toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  obtain ⟨β0, hβ0⟩ := exists_intertwiner_of_stable (p := p) x y φ ℓ hℓ hℓp hφ
    (OrdinaryEnd.ringEquiv hW ω) (fun P hP => hstab _ P hP)
  have hωrel : (OrdinaryEnd.ringEquiv hW ω).comp (OrdinaryEnd.ringEquiv hW ω) =
      s • OrdinaryEnd.ringEquiv hW ω - m • Hom.id (shortW x.1 x.2).toAffine := by
    have h1 := congrArg (OrdinaryEnd.ringEquiv hW) hω
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    rw [pow_two, Hom.mul_def, ← zsmul_eq_mul] at h1
    have e2 : ((m : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
        m • Hom.id (shortW x.1 x.2).toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2] at h1
    exact h1
  obtain ⟨hΨβ, hββ⟩ := Up.hom_relations ℓ hℓ.ne_zero Φ Ψ hΨΦ hΦΨ _ β0 hβ0 s m hωrel
  obtain ⟨B0, hB0def⟩ : ∃ B0, B0 = (OrdinaryEnd.ringEquiv hWy).symm β0 := ⟨_, rfl⟩
  have hεB0 : OrdinaryEnd.ringEquiv hWy B0 = β0 := by rw [hB0def]; simp
  have hB0sq : B0 ^ 2 = (s : OrdinaryEnd hWy) * B0 - (m : OrdinaryEnd hWy) := by
    apply (OrdinaryEnd.ringEquiv hWy).injective
    simp only [map_pow, map_sub, map_mul, map_intCast, hεB0]
    rw [pow_two, Hom.mul_def, hββ, ← zsmul_eq_mul]
    have e2 : ((m : ℤ) : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine) =
        m • Hom.id (shortW y.1 y.2).toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2]
  obtain ⟨⟨u3, v3⟩, hB0u⟩ := (huniq' B0).exists
  have hbB0 : Function.Bijective (coordMap B0) :=
    Up.coordMap_bijective_of_disc ω' B0 s' m' s m hω' hB0sq hΔ huniq' u3 v3 hB0u
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have hcop2 : (ℓ ^ 2).Coprime p := Nat.Coprime.pow_left 2 hcop
  obtain ⟨P, hP, hgenP⟩ := Up.torsion_gen hp5 x hW (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 ω hb r
  obtain ⟨Q, hQ, hgenQ⟩ := Up.torsion_gen hp5 y hWy (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 B0 hbB0 r
  have hnp : ¬ p ∣ ℓ ^ 2 := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop2.symm
  have hcardX : Nat.card (Up.tors (shortW x.1 x.2) (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  have hcardY : Nat.card (Up.tors (shortW y.1 y.2) (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  haveI hfinX : Finite (Up.tors (shortW x.1 x.2) (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardX]; exact pow_ne_zero 4 hℓ.ne_zero)
  haveI hfinY : Finite (Up.tors (shortW y.1 y.2) (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardY]; exact pow_ne_zero 4 hℓ.ne_zero)
  have hkX : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  have hkY : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  obtain ⟨gx, hgx⟩ : ∃ g, g = actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) := ⟨_, rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ g, g = actEnd (shortW y.1 y.2) ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) := ⟨_, rfl⟩
  have hγx : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2),
      Up.restrictTors gx (ℓ ^ 2) (Up.restrictTors gx (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gx (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sq x hW ω s m r hω z.1
    rw [← hgx, hc, hd] at this
    exact this
  have hγy : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2),
      Up.restrictTors gy (ℓ ^ 2) (Up.restrictTors gy (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gy (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sq y hWy B0 s m r hB0sq z.1
    rw [← hgy, hc, hd] at this
    exact this
  have hPmem : P ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hP)
  have hQmem : Q ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hQ)
  have hPc : ∀ z : Up.tors (shortW x.1 x.2) (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨P, hPmem⟩ : Up.tors (shortW x.1 x.2) (ℓ ^ 2)) +
        b • Up.restrictTors gx (ℓ ^ 2) ⟨P, hPmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenP z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • P + b • gx P
    rw [hgx]; exact hab
  have hQc : ∀ z : Up.tors (shortW y.1 y.2) (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨Q, hQmem⟩ : Up.tors (shortW y.1 y.2) (ℓ ^ 2)) +
        b • Up.restrictTors gy (ℓ ^ 2) ⟨Q, hQmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenQ z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • Q + b • gy Q
    rw [hgy]; exact hab
  have hcastd : ∀ {W : WeierstrassCurve (GaloisField p n)} [W.IsElliptic] (k : ℤ),
      (k : Hom W.toAffine W.toAffine) = k • Hom.id W.toAffine := fun k => by
    rw [← Hom.one_def, zsmul_one]
  have hcommΦ : Φ.comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) =
      ((OrdinaryEnd.ringEquiv hWy B0) -
        (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)).comp Φ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hβ0, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hcommΨ : Ψ.comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) =
      ((OrdinaryEnd.ringEquiv hW ω) -
        (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)).comp Ψ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hΨβ, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hΦpt : ∀ z : GeomPt (shortW x.1 x.2), act Φ (gx z) = gy (act Φ z) := by
    intro z
    have h1 := act_comp Φ (OrdinaryEnd.ringEquiv hW ω -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) z
    have h2 := act_comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) Φ z
    rw [hcommΦ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨpt : ∀ z : GeomPt (shortW y.1 y.2), act Ψ (gy z) = gx (act Ψ z) := by
    intro z
    have h1 := act_comp Ψ (OrdinaryEnd.ringEquiv hWy B0 -
      (r : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine)) z
    have h2 := act_comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) Ψ z
    rw [hcommΨ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨΦpt : ∀ z : GeomPt (shortW x.1 x.2), act Ψ (act Φ z) = (ℓ : ℤ) • z := by
    intro z
    rw [← act_comp, hΨΦ]
    show (actEnd (shortW x.1 x.2) (ℓ • Hom.id (shortW x.1 x.2).toAffine)) z = _
    rw [← Hom.one_def, map_nsmul, map_one]
    simp
  have hΦtors : ∀ z ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2), act Φ z ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hΨtors : ∀ z ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2), act Ψ z ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hGfin : Finite (geomKer φ) := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
  have hGmem : ∀ g, g ∈ geomKer φ ↔ act Φ g = 0 := fun g => by
    simp [geomKer, hΦ]
  have hGtors : ∀ g ∈ geomKer φ, (ℓ : ℤ) • g = 0 := by
    intro g hg
    rw [← hΨΦpt, (hGmem g).1 hg, map_zero]
  have hGtors2 : ∀ g ∈ geomKer φ, g ∈ Up.tors (shortW x.1 x.2) (ℓ ^ 2) := by
    intro g hg
    rw [Up.mem_tors]
    push_cast
    rw [pow_two, mul_smul, hGtors g hg, smul_zero]
  have hg : ∃ g : Up.tors (shortW x.1 x.2) (ℓ ^ 2), g ≠ 0 ∧
      Up.restrictTors (act Φ) (ℓ ^ 2) g = 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : geomKer φ = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      by_contra hne
      have h0 : Up.restrictTors (act Φ) (ℓ ^ 2) ⟨g, hGtors2 g hg⟩ = 0 :=
        Subtype.ext ((hGmem g).1 hg)
      have hne' : (⟨g, hGtors2 g hg⟩ : Up.tors (shortW x.1 x.2) (ℓ ^ 2)) ≠ 0 := by
        intro h; apply hne; have := congrArg Subtype.val h; simpa using this
      exact hcon _ hne' h0
    rw [hbot] at hker
    simp at hker
    exact hℓ.one_lt.ne' hker.symm
  have hh : ∃ h : Up.tors (shortW y.1 y.2) (ℓ ^ 2), h ≠ 0 ∧
      Up.restrictTors (act Ψ) (ℓ ^ 2) h = 0 := by
    have hcardℓ : Nat.card (Up.tors (shortW x.1 x.2) ℓ) = ℓ ^ 2 :=
      Up.card_tors _ _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop.symm)
    haveI : Finite (Up.tors (shortW x.1 x.2) ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [hcardℓ]; exact pow_ne_zero 2 hℓ.ne_zero)
    obtain ⟨e, he, heG⟩ : ∃ e ∈ Up.tors (shortW x.1 x.2) ℓ, e ∉ geomKer φ := by
      by_contra hcon
      push Not at hcon
      have hsub : Up.tors (shortW x.1 x.2) ℓ ≤ geomKer φ := fun e he => hcon e he
      have := Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub)
        (AddSubgroup.inclusion_injective hsub)
      rw [hcardℓ, hker] at this
      nlinarith [hℓ.two_le]
    have heℓ : (ℓ : ℤ) • e = 0 := Up.mem_tors.1 he
    have hΦe : act Φ e ≠ 0 := fun h => heG ((hGmem e).2 h)
    have hmem : act Φ e ∈ Up.tors (shortW y.1 y.2) (ℓ ^ 2) := by
      rw [Up.mem_tors, ← map_zsmul]
      push_cast
      rw [pow_two, mul_smul, heℓ, smul_zero, map_zero]
    refine ⟨⟨act Φ e, hmem⟩, fun h => hΦe (by simpa using congrArg Subtype.val h), ?_⟩
    apply Subtype.ext
    show act Ψ (act Φ e) = 0
    rw [hΨΦpt, heℓ]
  exact Up.up_contradiction ℓ hℓ c d hcardX hcardY hkX hkY
    (Up.restrictTors gx (ℓ ^ 2)) (Up.restrictTors gy (ℓ ^ 2)) hγx hγy
    ⟨P, hPmem⟩ ⟨Q, hQmem⟩ hPc hQc (Up.restrictTors (act Φ) (ℓ ^ 2))
    (Up.restrictTors (act Ψ) (ℓ ^ 2))
    (fun z => Subtype.ext (hΦpt z.1)) (fun z => Subtype.ext (hΨpt z.1))
    (fun z => Subtype.ext (hΨΦpt z.1)) hg hh

end RamanujanPetersson
