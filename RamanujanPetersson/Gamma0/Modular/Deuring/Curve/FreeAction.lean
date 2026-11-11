module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Quotient
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.RepsW
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.TorsionW
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.EndRingW
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.IsoW

/-!
# The free action of the class group of `End(W)`

Let `W` be an ordinary elliptic curve over `F_q`, `q = pⁿ`, with endomorphism ring `O`. Every class
of `Pic(O)` is represented by an invertible integral ideal `𝔞` of norm prime to `p`, and
`𝔞 ↦ W / W[𝔞]` (the Vélu quotient, descended to `F_q`) sends distinct classes to non-isomorphic
curves. The quotients have the same trace of Frobenius and the same index `[End : ℤ[π]]` as `W`, so
there are at least `#Pic(O)` pairwise non-isomorphic such curves.

## Main results

* `exists_noniso_familyW`: at least `#Pic(O)` pairwise non-isomorphic elliptic curves over `F_q`
  with the trace and the index `endIndexW` of `W`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset WeierstrassCurve

/-- For an ordinary elliptic curve `W` over `F_{pⁿ}`, `n ≥ 1`, with endomorphism ring `O`, there is
a finite set `S` of at least `#ClassGroup O` elliptic curves over `F_{pⁿ}`, each with the trace of
Frobenius and the index `endIndexW` of `W`, no two distinct members of which are related by a
variable change. -/
theorem exists_noniso_familyW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hW : W.IsOrdinary p) :
    ∃ S : Finset (WeierstrassCurve (GaloisField p n)),
      Nat.card (ClassGroup (TauCeti.OrdinaryEnd hW)) ≤ S.card ∧
      (∀ W' ∈ S, W'.IsElliptic ∧ traceFrob W' = traceFrob W ∧ endIndexW W' = endIndexW W) ∧
      (∀ W₁ ∈ S, ∀ W₂ ∈ S, ∀ C : VariableChange (GaloisField p n), C • W₁ = W₂ → W₁ = W₂) := by
  classical
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  by_cases hfinite : Finite (ClassGroup (TauCeti.OrdinaryEnd hW))
  swap
  · refine ⟨∅, ?_, by simp, by simp⟩
    haveI := not_finite_iff_infinite.1 hfinite
    rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _
  haveI := Fintype.ofFinite (ClassGroup (TauCeti.OrdinaryEnd hW))
  choose 𝔞 h𝔞 hcl hcop using fun c => exists_rep_coprimeW W hW c
  have hcard : ∀ c, Nat.card (torsionIdealW W hW (𝔞 c)) =
      Nat.card (TauCeti.OrdinaryEnd hW ⧸ 𝔞 c) :=
    fun c => card_torsionIdealW W hW (𝔞 c) (h𝔞 c) (hcop c)
  have hfin : ∀ c, Finite (torsionIdealW W hW (𝔞 c)) := fun c => by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard c]
    intro h0
    have := hcop c
    rw [h0, Nat.coprime_zero_left] at this
    exact (Fact.out : p.Prime).one_lt.ne' this
  choose Wy hell φ hker using fun c =>
    exists_quotientW W (torsionIdealW W hW (𝔞 c)) (hfin c)
      (by rw [hcard c]; exact hcop c)
      (fun P hP => act_mem_torsionIdealW W hW (𝔞 c) _ hP)
  haveI := hell
  have hdeg : ∀ c, Nat.Coprime (φ c).degree p := fun c => by
    rw [(hker c).2, hcard c]; exact hcop c
  have hiso : ∀ c₁ c₂ (C : VariableChange (GaloisField p n)), C • Wy c₁ = Wy c₂ → c₁ = c₂ := by
    intro c₁ c₂ C hC
    have := invClass_eq_of_isoW W (Wy c₁) (Wy c₂) hW (𝔞 c₁) (𝔞 c₂) (h𝔞 c₁) (h𝔞 c₂)
      (hcop c₁) (hcop c₂) (φ c₁) (φ c₂) (hker c₁).1 (hker c₂).1
      ((hker c₁).2.trans (hcard c₁)) ((hker c₂).2.trans (hcard c₂))
      (TauCeti.Isogeny.variableChangeIsogeny C hC)
      (TauCeti.Isogeny.degree_variableChangeIsogeny C hC)
    rw [hcl c₁, hcl c₂] at this
    exact this
  have hinj : Function.Injective Wy := fun c₁ c₂ h =>
    hiso c₁ c₂ 1 (by rw [one_smul]; exact h)
  refine ⟨Finset.univ.image Wy, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro W' hW'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hW'
    refine ⟨hell c, traceFrob_eq_of_isogenyW W (Wy c) (φ c), ?_⟩
    exact endIndex_quotientW W (Wy c) hW (𝔞 c) (h𝔞 c) (hcop c) (φ c) (hker c).1 (hdeg c)
  · intro W₁ h₁ W₂ h₂ C hC
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 h₂
    rw [hiso c₁ c₂ C hC]


end RamanujanPeterssonGeneral
