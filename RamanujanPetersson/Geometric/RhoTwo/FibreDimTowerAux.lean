module

public import Mathlib

/-!
# Generators of `(ℤ/ℓ^k)²` and their lifts

A homomorphism `ι : ℤ² → G` into a group killed by `ℓⁿ` is surjective as soon as its composition
with a homomorphism `T` with kernel in `ℓG` is surjective. Consequently, for `G ≅ (ℤ/ℓ^{k+2})²` and
a surjection `T : G → G' ≅ (ℤ/ℓ^{k+1})²`, a map `ι : ℤ² → G` with `T ∘ ι` surjective is surjective;
and the kernel of a surjection `ℤ² → (ℤ/ℓ^{m+1})²` is `ℓ^{m+1} ℤ²`.

## Main definitions

* `rhoAux ℓ n`: the reduction `(ℤ/ℓ^{n+1})² → (ℤ/ℓ)²`.
* `redAux N`: the reduction `ℤ² → (ℤ/N)²`.

## Main results

* `nak_aux`: the surjectivity criterion.
* `lift_surj_aux`: for `G ≅ (ℤ/ℓ^{k+2})²` and a surjection `T : G → (ℤ/ℓ^{k+1})²`, a map
  `ι : ℤ² → G` with `T ∘ ι` surjective is surjective.
* `ker_aux`: the kernel of a surjection `ℤ² → (ℤ/ℓ^{m+1})²` is `ℓ^{m+1} ℤ²`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- If `ℓⁿ` kills `G`, every `g` with `T g = 0` is in `ℓG`, and `T ∘ ι` is surjective, then
`ι : ℤ² →+ G` is surjective. -/
theorem nak_aux {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (ℓ n : ℕ)
    (hG : ∀ g : G, ℓ ^ n • g = 0) (T : G →+ G') (hker : ∀ g, T g = 0 → ∃ h, g = ℓ • h)
    (ι : (Fin 2 → ℤ) →+ G) (h : Function.Surjective (T.comp ι)) : Function.Surjective ι := by
  have key : ∀ j : ℕ, ∀ g : G, ∃ v h, g = ι v + ℓ ^ j • h := by
    intro j
    induction j with
    | zero => intro g; exact ⟨0, g, by simp⟩
    | succ j ih =>
      intro g
      obtain ⟨v, h1, rfl⟩ := ih g
      obtain ⟨w, hw⟩ := h (T h1)
      obtain ⟨h', hh'⟩ := hker (h1 - ι w) (by simp at hw ⊢; rw [hw]; simp)
      have : h1 = ι w + ℓ • h' := by rw [← hh']; abel
      refine ⟨v + ℓ ^ j • w, h', ?_⟩
      rw [this]
      rw [map_add, map_nsmul, pow_succ, mul_smul, smul_add]
      abel
  intro g
  obtain ⟨v, h1, hv⟩ := key n g
  exact ⟨v, by rw [hv, hG, add_zero]⟩

/-- The reduction of `x ∈ ℤ/ℓ^(n+1)` mod `ℓ` is `0` if and only if `x` is a multiple of `ℓ`. -/
theorem castHom_eq_zero_iff (ℓ n : ℕ) [Fact ℓ.Prime] (x : ZMod (ℓ ^ (n + 1))) :
    ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ) x = 0 ↔ ∃ y, x = (ℓ : ZMod (ℓ ^ (n + 1))) * y := by
  have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hx : x = ((x.val : ℕ) : ZMod (ℓ ^ (n + 1))) := (ZMod.natCast_zmod_val x).symm
  constructor
  · intro h
    rw [hx, map_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [hx, hc]; push_cast; rfl⟩
  · rintro ⟨y, rfl⟩
    simp


/-- For a surjective `f : G →+ Q`, `|G| = |ker f| · |Q|`. -/
theorem card_ker_mul_aux {G Q : Type*} [AddCommGroup G] [AddCommGroup Q] (f : G →+ Q)
    (hf : Function.Surjective f) : Nat.card G = Nat.card f.ker * Nat.card Q := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm]
  congr 1
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv

/-- The reduction `(ℤ/ℓ^(n+1))² → (ℤ/ℓ)²`. -/
def rhoAux (ℓ n : ℕ) : (Fin 2 → ZMod (ℓ ^ (n + 1))) →+ (Fin 2 → ZMod ℓ) :=
  Pi.addMonoidHom fun i =>
    (ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ)).toAddMonoidHom.comp
      (Pi.evalAddMonoidHom _ i)

/-- The reduction `(ℤ/ℓ^(n+1))² → (ℤ/ℓ)²` is surjective. -/
theorem rhoAux_surj (ℓ n : ℕ) [Fact ℓ.Prime] : Function.Surjective (rhoAux ℓ n) := by
  intro z
  have : ∀ i, ∃ x, ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ) x = z i :=
    fun i => ZMod.ringHom_surjective _ (z i)
  choose x hx using this
  exact ⟨x, funext fun i => hx i⟩

/-- Let `G ≅ (ℤ/ℓ^(k+2))²`, `G' ≅ (ℤ/ℓ^(k+1))²` and `T : G →+ G'` surjective. If `T ∘ ι` is
surjective for `ι : ℤ² →+ G`, then `ι` is surjective. -/
theorem lift_surj_aux {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (ℓ k : ℕ) [Fact ℓ.Prime]
    (e : G ≃+ (Fin 2 → ZMod (ℓ ^ (k + 1 + 1)))) (e' : G' ≃+ (Fin 2 → ZMod (ℓ ^ (k + 1))))
    (T : G →+ G') (hT : Function.Surjective T) (ι : (Fin 2 → ℤ) →+ G)
    (h : Function.Surjective (T.comp ι)) : Function.Surjective ι := by
  have hp : ℓ.Prime := Fact.out
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  refine nak_aux ℓ (k + 1 + 1) ?_ T ?_ ι h
  · intro g
    apply e.injective
    rw [map_nsmul, map_zero]
    funext i
    simp [nsmul_eq_mul]
  · intro g hg
    let ρG : G →+ (Fin 2 → ZMod ℓ) := (rhoAux ℓ (k + 1)).comp e.toAddMonoidHom
    let σ : G →+ (Fin 2 → ZMod ℓ) := (rhoAux ℓ k).comp (e'.toAddMonoidHom.comp T)
    have hρ : Function.Surjective ρG := (rhoAux_surj ℓ _).comp e.surjective
    have hσ : Function.Surjective σ :=
      (rhoAux_surj ℓ _).comp (e'.surjective.comp hT)
    have hdiv : ∀ g : G, ρG g = 0 → ∃ h, g = ℓ • h := by
      intro g hg
      have : ∀ i, ∃ y, e g i = (ℓ : ZMod (ℓ ^ (k + 1 + 1))) * y := fun i =>
        (castHom_eq_zero_iff ℓ (k + 1) _).1 (congrFun hg i)
      choose y hy using this
      refine ⟨e.symm y, e.injective ?_⟩
      rw [map_nsmul]
      funext i
      simp [nsmul_eq_mul, hy i]
    have hle : ρG.ker ≤ σ.ker := by
      intro g hg
      obtain ⟨h, rfl⟩ := hdiv g hg
      simp only [AddMonoidHom.mem_ker, σ, AddMonoidHom.comp_apply, map_nsmul]
      funext i
      simp [nsmul_eq_mul]
    have c1 := card_ker_mul_aux ρG hρ
    have c2 := card_ker_mul_aux σ hσ
    have : Finite (Fin 2 → ZMod ℓ) := inferInstance
    have hQ : 0 < Nat.card (Fin 2 → ZMod ℓ) := Nat.card_pos
    have hc : Nat.card σ.ker ≤ Nat.card ρG.ker := by
      have : Nat.card σ.ker * Nat.card (Fin 2 → ZMod ℓ) =
          Nat.card ρG.ker * Nat.card (Fin 2 → ZMod ℓ) := by rw [← c1, ← c2]
      exact (Nat.mul_right_cancel hQ this).le
    have heq := AddSubgroup.eq_of_le_of_card_ge hle hc
    have hg' : g ∈ σ.ker := by
      simp only [AddMonoidHom.mem_ker, σ, AddMonoidHom.comp_apply, hg, map_zero]
    rw [← heq] at hg'
    exact hdiv g hg'


/-- The reduction `ℤ² → (ℤ/N)²`. -/
def redAux (N : ℕ) : (Fin 2 → ℤ) →+ (Fin 2 → ZMod N) :=
  Pi.addMonoidHom fun i => (Int.castAddHom (ZMod N)).comp (Pi.evalAddMonoidHom _ i)

/-- `redAux N v i = v i mod N`. -/
theorem redAux_apply (N : ℕ) (v : Fin 2 → ℤ) (i : Fin 2) : redAux N v i = (v i : ZMod N) := rfl

/-- `redAux N v = 0` if and only if `v ∈ N ℤ²`. -/
theorem redAux_eq_zero_iff (N : ℕ) (v : Fin 2 → ℤ) :
    redAux N v = 0 ↔ ∃ y : Fin 2 → ℤ, v = N • y := by
  constructor
  · intro h
    have : ∀ i, ∃ c : ℤ, v i = N * c := fun i => by
      have := congrFun h i
      rw [redAux_apply] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    choose c hc using this
    exact ⟨c, funext fun i => by simp [hc i]⟩
  · rintro ⟨y, rfl⟩
    funext i
    rw [redAux_apply]
    simp

/-- For `N ≠ 0`, `redAux N` is surjective. -/
theorem redAux_surj (N : ℕ) [NeZero N] : Function.Surjective (redAux N) := by
  intro z
  refine ⟨fun i => ((z i).val : ℤ), funext fun i => ?_⟩
  rw [redAux_apply]
  simp

/-- If `M ≅ (ℤ/ℓ^(m+1))²` and `ι : ℤ² →+ M` is surjective, then `ι v = 0` if and only if
`v ∈ ℓ^(m+1) ℤ²`. -/
theorem ker_aux {M : Type*} [AddCommGroup M] (ℓ m : ℕ) [Fact ℓ.Prime]
    (e : M ≃+ (Fin 2 → ZMod (ℓ ^ (m + 1)))) (ι : (Fin 2 → ℤ) →+ M)
    (hι : Function.Surjective ι) (v : Fin 2 → ℤ) :
    ι v = 0 ↔ ∃ y : Fin 2 → ℤ, v = ℓ ^ (m + 1) • y := by
  have : NeZero (ℓ ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hback : ∀ y : Fin 2 → ℤ, ι (ℓ ^ (m + 1) • y) = 0 := fun y => by
    apply e.injective
    rw [map_nsmul, map_nsmul, map_zero]
    funext i
    simp [nsmul_eq_mul]
  constructor
  · intro hv
    obtain ⟨s, hs⟩ := (redAux_surj (ℓ ^ (m + 1))).hasRightInverse
    have hle : (redAux (ℓ ^ (m + 1))).ker ≤ ι.ker := fun w hw => by
      obtain ⟨y, rfl⟩ := (redAux_eq_zero_iff _ _).1 hw
      exact hback y
    let Φ := AddMonoidHom.liftOfRightInverse (redAux (ℓ ^ (m + 1))) s hs ⟨ι, hle⟩
    have hΦ : ∀ w, Φ (redAux (ℓ ^ (m + 1)) w) = ι w := fun w =>
      AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have hsurj : Function.Surjective (e.toAddMonoidHom.comp Φ) := by
      intro z
      obtain ⟨x, hx⟩ := hι (e.symm z)
      refine ⟨redAux _ x, ?_⟩
      simp [hΦ, hx]
    have hinj := Finite.injective_iff_surjective.2 hsurj
    have : redAux (ℓ ^ (m + 1)) v = 0 := by
      apply hinj
      simp [hΦ, hv]
    exact (redAux_eq_zero_iff _ _).1 this
  · rintro ⟨y, rfl⟩
    exact hback y

end RamanujanPetersson
