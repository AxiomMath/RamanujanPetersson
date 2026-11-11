module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Compare
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.UpGeom
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpBasis

/-!
# The quotient by an endomorphism-stable line ascends

Let `φ : W → W'` be an isogeny of prime degree `ℓ ≠ p` of elliptic curves over `GaloisField p n`,
with `W` ordinary, whose kernel has order `ℓ` and is stable under `End(W)`, and with
`endIndexW W ∣ endIndexW W' ∣ ℓ · endIndexW W`. If `End(W)` has a `ℤ`-basis `1, ω` with
`ω² = sω - m` and some integer `r` has `ℓ ∣ s - 2r` and `ℓ² ∣ r² - sr + m`, then
`endIndexW W' = ℓ · endIndexW W`.

## Main results

* `endIndex_eq_mul_coreW`: `endIndexW W' = ℓ · endIndexW W` under these hypotheses.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {p : ℕ} [Fact p.Prime] {n : ℕ} [DecidableEq (AlgebraicClosure (GaloisField p n))]
  [ExpChar (GaloisField p n) p]

/-- Let `φ : W → W'` be an isogeny of prime degree `ℓ ≠ p` of elliptic curves over
`GaloisField p n` (`n ≥ 1`), `W` ordinary, whose geometric kernel has order `ℓ` and is stable under
all endomorphisms of `W`, with `endIndexW W ∣ endIndexW W' ∣ ℓ · endIndexW W`. Let
`ω ∈ TauCeti.OrdinaryEnd hW` with `(x, y) ↦ x + yω` a bijection from `ℤ × ℤ`, `ω² = sω - m` and
`(endIndexW W)² (4m - s²) = 4pⁿ - (traceFrob W)²`. If `s - 2r = ℓc` and `r² - sr + m = ℓ²d`, then
`endIndexW W' = ℓ · endIndexW W`. -/
theorem endIndex_eq_mul_coreW (hn : 1 ≤ n) (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (φ : Isogeny W.toAffine W'.toAffine) (hφ : φ.degree = ℓ)
    (hker : Nat.card (geomKer φ) = ℓ) (hstab : EndStableW W (geomKer φ))
    (hdiv : endIndexW W ∣ endIndexW W' ∧ endIndexW W' ∣ ℓ * endIndexW W)
    (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (s m r c d : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hdisc : (endIndexW W : ℤ) ^ 2 * (4 * m - s ^ 2) =
      4 * (p : ℤ) ^ n - traceFrob W ^ 2)
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    endIndexW W' = ℓ * endIndexW W := by
  classical
  by_contra hne
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  have hpt : ¬ (p : ℤ) ∣ traceFrob W := by
    rw [traceFrob_eq_frobeniusTrace]
    exact (WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace p _).1 hW
  obtain ⟨hpos, -, -⟩ := endIndexW_spec p n hn W hpt
  have heq : endIndexW W' = endIndexW W := by
    obtain ⟨j, hj⟩ := hdiv.1
    obtain ⟨k, hk⟩ := hdiv.2
    have hj' : j ∣ ℓ := by
      have : endIndexW W * j ∣ endIndexW W * ℓ := by rw [← hj, mul_comm]; exact hdiv.2
      exact (Nat.mul_dvd_mul_iff_left hpos).1 this
    rcases (Nat.dvd_prime hℓ).1 hj' with h1 | h1
    · rw [hj, h1, mul_one]
    · exfalso; apply hne; rw [hj, h1, mul_comm]
  obtain ⟨ω', s', m', huniq', hω', hdisc'⟩ := exists_basis_endW p n hn W' hWy
  have htr : traceFrob W' = traceFrob W :=
    traceFrob_eq_of_isogeny_volc W W' φ
  have hΔ : 4 * m - s ^ 2 = 4 * m' - s' ^ 2 := by
    have h1 : (endIndexW W : ℤ) ^ 2 * (4 * m' - s' ^ 2) =
        4 * (p : ℤ) ^ n - traceFrob W ^ 2 := by
      rw [← heq, ← htr]; exact hdisc'
    have hne : (endIndexW W : ℤ) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (hdisc.trans h1.symm)
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  obtain ⟨β0, hβ0⟩ := exists_intertwiner_of_stableW (p := p) W W' φ ℓ hℓ hℓp hφ
    (OrdinaryEnd.ringEquiv hW ω) (fun P hP => hstab _ P hP)
  have hωrel : (OrdinaryEnd.ringEquiv hW ω).comp (OrdinaryEnd.ringEquiv hW ω) =
      s • OrdinaryEnd.ringEquiv hW ω - m • Hom.id W.toAffine := by
    have h1 := congrArg (OrdinaryEnd.ringEquiv hW) hω
    simp only [map_pow, map_sub, map_mul, map_intCast] at h1
    rw [pow_two, Hom.mul_def, ← zsmul_eq_mul] at h1
    have e2 : ((m : ℤ) : Hom W.toAffine W.toAffine) =
        m • Hom.id W.toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2] at h1
    exact h1
  obtain ⟨hΨβ, hββ⟩ := Up.hom_relations ℓ hℓ.ne_zero Φ Ψ hΨΦ hΦΨ _ β0 hβ0 s m hωrel
  obtain ⟨B0, hB0def⟩ : ∃ B0, B0 = (OrdinaryEnd.ringEquiv hWy).symm β0 := ⟨_, rfl⟩
  have hεB0 : OrdinaryEnd.ringEquiv hWy B0 = β0 := by rw [hB0def]; simp
  have hB0sq : B0 ^ 2 = (s : OrdinaryEnd hWy) * B0 - (m : OrdinaryEnd hWy) := by
    apply (OrdinaryEnd.ringEquiv hWy).injective
    simp only [map_pow, map_sub, map_mul, map_intCast, hεB0]
    rw [pow_two, Hom.mul_def, hββ, ← zsmul_eq_mul]
    have e2 : ((m : ℤ) : Hom W'.toAffine W'.toAffine) =
        m • Hom.id W'.toAffine := by rw [← Hom.one_def, zsmul_one]
    rw [e2]
  obtain ⟨⟨u3, v3⟩, hB0u⟩ := (huniq' B0).exists
  have hbB0 : Function.Bijective (coordMap B0) :=
    Up.coordMap_bijective_of_disc ω' B0 s' m' s m hω' hB0sq hΔ huniq' u3 v3 hB0u
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  have hcop2 : (ℓ ^ 2).Coprime p := Nat.Coprime.pow_left 2 hcop
  obtain ⟨P, hP, hgenP⟩ := Up.torsion_genW W hW (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 ω hb r
  obtain ⟨Q, hQ, hgenQ⟩ := Up.torsion_genW W' hWy (ℓ ^ 2) (pow_pos hℓ.pos 2) hcop2 B0 hbB0 r
  have hnp : ¬ p ∣ ℓ ^ 2 := (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop2.symm
  have hcardX : Nat.card (Up.tors W (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  have hcardY : Nat.card (Up.tors W' (ℓ ^ 2)) = ℓ ^ 4 := by
    rw [Up.card_tors _ _ hnp]; ring
  haveI hfinX : Finite (Up.tors W (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardX]; exact pow_ne_zero 4 hℓ.ne_zero)
  haveI hfinY : Finite (Up.tors W' (ℓ ^ 2)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardY]; exact pow_ne_zero 4 hℓ.ne_zero)
  have hkX : ∀ z : Up.tors W (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  have hkY : ∀ z : Up.tors W' (ℓ ^ 2), ((ℓ : ℤ) ^ 2) • z = 0 := fun z => by
    have := Up.tors_smul_zero (ℓ ^ 2) z
    simpa using this
  obtain ⟨gx, hgx⟩ : ∃ g, g = actEnd W ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) := ⟨_, rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ g, g = actEnd W' ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) := ⟨_, rfl⟩
  have hγx : ∀ z : Up.tors W (ℓ ^ 2),
      Up.restrictTors gx (ℓ ^ 2) (Up.restrictTors gx (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gx (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sqW W hW ω s m r hω z.1
    rw [← hgx, hc, hd] at this
    exact this
  have hγy : ∀ z : Up.tors W' (ℓ ^ 2),
      Up.restrictTors gy (ℓ ^ 2) (Up.restrictTors gy (ℓ ^ 2) z) =
        ((ℓ : ℤ) * c) • Up.restrictTors gy (ℓ ^ 2) z - ((ℓ : ℤ) ^ 2 * d) • z := by
    intro z
    apply Subtype.ext
    have := Up.gamma_sqW W' hWy B0 s m r hB0sq z.1
    rw [← hgy, hc, hd] at this
    exact this
  have hPmem : P ∈ Up.tors W (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hP)
  have hQmem : Q ∈ Up.tors W' (ℓ ^ 2) := Up.mem_tors.2 (by simpa using hQ)
  have hPc : ∀ z : Up.tors W (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨P, hPmem⟩ : Up.tors W (ℓ ^ 2)) +
        b • Up.restrictTors gx (ℓ ^ 2) ⟨P, hPmem⟩ := by
    intro z
    obtain ⟨a, b, hab⟩ := hgenP z.1 (by simpa using Up.mem_tors.1 z.2)
    refine ⟨a, b, Subtype.ext ?_⟩
    show z.1 = a • P + b • gx P
    rw [hgx]; exact hab
  have hQc : ∀ z : Up.tors W' (ℓ ^ 2), ∃ a b : ℤ,
      z = a • (⟨Q, hQmem⟩ : Up.tors W' (ℓ ^ 2)) +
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
      (r : Hom W.toAffine W.toAffine)) =
      ((OrdinaryEnd.ringEquiv hWy B0) -
        (r : Hom W'.toAffine W'.toAffine)).comp Φ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hβ0, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hcommΨ : Ψ.comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) =
      ((OrdinaryEnd.ringEquiv hW ω) -
        (r : Hom W.toAffine W.toAffine)).comp Ψ := by
    rw [hεB0, Hom.comp_sub, Hom.sub_comp, hΨβ, hcastd, hcastd, Hom.comp_zsmul, Hom.zsmul_comp,
      Hom.comp_id, Hom.id_comp]
  have hΦpt : ∀ z : GeomPt W, act Φ (gx z) = gy (act Φ z) := by
    intro z
    have h1 := RamanujanPetersson.act_comp Φ (OrdinaryEnd.ringEquiv hW ω -
      (r : Hom W.toAffine W.toAffine)) z
    have h2 := RamanujanPetersson.act_comp ((OrdinaryEnd.ringEquiv hWy B0) -
      (r : Hom W'.toAffine W'.toAffine)) Φ z
    rw [hcommΦ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨpt : ∀ z : GeomPt W', act Ψ (gy z) = gx (act Ψ z) := by
    intro z
    have h1 := RamanujanPetersson.act_comp Ψ (OrdinaryEnd.ringEquiv hWy B0 -
      (r : Hom W'.toAffine W'.toAffine)) z
    have h2 := RamanujanPetersson.act_comp ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom W.toAffine W.toAffine)) Ψ z
    rw [hcommΨ] at h1
    rw [hgx, hgy]
    exact h1.symm.trans h2 |>.symm.symm
  have hΨΦpt : ∀ z : GeomPt W, act Ψ (act Φ z) = (ℓ : ℤ) • z := by
    intro z
    rw [← RamanujanPetersson.act_comp, hΨΦ]
    show (actEnd W (ℓ • Hom.id W.toAffine)) z = _
    rw [← Hom.one_def, map_nsmul, map_one]
    simp
  have hΦtors : ∀ z ∈ Up.tors W (ℓ ^ 2), act Φ z ∈ Up.tors W' (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hΨtors : ∀ z ∈ Up.tors W' (ℓ ^ 2), act Ψ z ∈ Up.tors W (ℓ ^ 2) := by
    intro z hz
    rw [Up.mem_tors, ← map_zsmul, Up.mem_tors.1 hz, map_zero]
  have hGfin : Finite (geomKer φ) := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
  have hGmem : ∀ g, g ∈ geomKer φ ↔ act Φ g = 0 := fun g => by
    simp [geomKer, hΦ]
  have hGtors : ∀ g ∈ geomKer φ, (ℓ : ℤ) • g = 0 := by
    intro g hg
    rw [← hΨΦpt, (hGmem g).1 hg, map_zero]
  have hGtors2 : ∀ g ∈ geomKer φ, g ∈ Up.tors W (ℓ ^ 2) := by
    intro g hg
    rw [Up.mem_tors]
    push_cast
    rw [pow_two, mul_smul, hGtors g hg, smul_zero]
  have hg : ∃ g : Up.tors W (ℓ ^ 2), g ≠ 0 ∧
      Up.restrictTors (act Φ) (ℓ ^ 2) g = 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : geomKer φ = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      by_contra hne
      have h0 : Up.restrictTors (act Φ) (ℓ ^ 2) ⟨g, hGtors2 g hg⟩ = 0 :=
        Subtype.ext ((hGmem g).1 hg)
      have hne' : (⟨g, hGtors2 g hg⟩ : Up.tors W (ℓ ^ 2)) ≠ 0 := by
        intro h; apply hne; have := congrArg Subtype.val h; simpa using this
      exact hcon _ hne' h0
    rw [hbot] at hker
    simp at hker
    exact hℓ.one_lt.ne' hker.symm
  have hh : ∃ h : Up.tors W' (ℓ ^ 2), h ≠ 0 ∧
      Up.restrictTors (act Ψ) (ℓ ^ 2) h = 0 := by
    have hcardℓ : Nat.card (Up.tors W ℓ) = ℓ ^ 2 :=
      Up.card_tors _ _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hcop.symm)
    haveI : Finite (Up.tors W ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [hcardℓ]; exact pow_ne_zero 2 hℓ.ne_zero)
    obtain ⟨e, he, heG⟩ : ∃ e ∈ Up.tors W ℓ, e ∉ geomKer φ := by
      by_contra hcon
      push Not at hcon
      have hsub : Up.tors W ℓ ≤ geomKer φ := fun e he => hcon e he
      have := Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub)
        (AddSubgroup.inclusion_injective hsub)
      rw [hcardℓ, hker] at this
      nlinarith [hℓ.two_le]
    have heℓ : (ℓ : ℤ) • e = 0 := Up.mem_tors.1 he
    have hΦe : act Φ e ≠ 0 := fun h => heG ((hGmem e).2 h)
    have hmem : act Φ e ∈ Up.tors W' (ℓ ^ 2) := by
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

end RamanujanPeterssonGeneral
