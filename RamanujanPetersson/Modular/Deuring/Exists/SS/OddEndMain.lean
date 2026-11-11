module

public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndGB
public import RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndAlg
public import RamanujanPetersson.Modular.Deuring.Exists.SS.BaseChange
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTateSS

/-!
# The endomorphism ring of a base-changed trace-zero curve, `n` odd

For a nonsingular `(a, b)` over `F_p` (`p ≥ 5`) with trace `0` and `n` odd, the endomorphism ring
over `F_{pⁿ}` of `y² = x³ + ax + b` is `ℤ[√-p]` when `X³ + aX + b` does not split over `F_p`, and
`ℤ[(1 + √-p)/2]` (with `p ≡ 3 mod 4`) when it splits.

## Main definitions

* `bcAB`: the base change to `F_{pⁿ}` of `(a, b) ∈ F_p²`.

## Main results

* `endBasis_core`: the `ℤ`-basis `{1, ω}` of `End_{F_{pⁿ}}(E)` and its index relation.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- The base change to `F_{pⁿ}` of `(a, b) ∈ F_p²`. -/
abbrev bcAB (p n : ℕ) [Fact p.Prime] (x : ZMod p × ZMod p) : GaloisField p n × GaloisField p n :=
  (algebraMap (ZMod p) (GaloisField p n) x.1, algebraMap (ZMod p) (GaloisField p n) x.2)

/-- Let `x = (a, b)` over `ZMod p` (`p ≥ 5`) be nonsingular of trace `0`, `n` odd. The
`GaloisField p n`-endomorphism ring of `E_x` is `ℤ ⊕ ℤω`, where either `ω² = -p`,
`endIndex² · 4p = 4pⁿ` and `X³ + aX + b` does not split over `F_p`, or `p ≡ 3 mod 4`, `X³ + aX + b`
splits over `F_p`, `ω² = ω - (p + 1)/4` and `endIndex² · p = 4pⁿ`. -/
theorem endBasis_core (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (x : ZMod p × ZMod p) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (h0 : traceFrob (shortW x.1 x.2) = 0)
    [(shortW (bcAB p n x).1 (bcAB p n x).2).IsElliptic] :
    ∃ ω : EndF (bcAB p n x),
      (∀ z : EndF (bcAB p n x), ∃! uv : ℤ × ℤ,
        z = ((uv.1 : ℤ) : EndF (bcAB p n x)) + ((uv.2 : ℤ) : EndF (bcAB p n x)) * ω) ∧
      ((ω ^ 2 = ((0 : ℤ) : EndF (bcAB p n x)) * ω - ((p : ℤ) : EndF (bcAB p n x)) ∧
        (endIndex (bcAB p n x) : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n ∧
        ¬ ∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
          X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃)) ∨
       (p % 4 = 3 ∧ (∃ e₁ e₂ e₃ : ZMod p, ∀ X : ZMod p,
          X ^ 3 + x.1 * X + x.2 = (X - e₁) * (X - e₂) * (X - e₃)) ∧
        ω ^ 2 = ((1 : ℤ) : EndF (bcAB p n x)) * ω - (((p + 1) / 4 : ℤ) : EndF (bcAB p n x)) ∧
        (endIndex (bcAB p n x) : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n)) := by
  classical
  have hn1 : 1 ≤ n := hn.pos
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp5
  have hE0 : (shortW x.1 x.2).IsElliptic := shortW_isElliptic h2 _ _ hx
  set F := GaloisField p n
  set ι : ZMod p →+* F := algebraMap (ZMod p) F with hι
  set x' := bcAB p n x with hx'
  have hcard : Nat.card F = p ^ n := GaloisField.card p n (by omega)
  have ht0 : traceFrob (shortW x'.1 x'.2) = 0 := by
    have := traceFrob_baseChange_of_traceFrob_eq_zero p hp5 x.1 x.2 hx h0 n hn1
    rw [ite_eq_left hn] at this; exact this
  let : Fintype F := Fintype.ofFinite F
  have htr : (shortW x'.1 x'.2).frobeniusTrace = 0 := by
    rw [← traceFrob_eq_frobeniusTrace]; exact ht0
  have hlt : (shortW x'.1 x'.2).frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ) := by
    rw [htr, ← Nat.card_eq_fintype_card, hcard]
    have : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    push_cast; positivity
  have hfin := finrank_hom_of_sq_lt (shortW x'.1 x'.2) hlt
  let : CommRing (EndF x') := commEnd (shortW x'.1 x'.2) hlt
  have : Module.Finite ℤ (EndF x') :=
    SS.module_finite_hom (shortW x'.1 x'.2)
      (SS.frobenius_notMem_range_of_sq_lt (shortW x'.1 x'.2) (by rwa [Nat.card_eq_fintype_card]))
  have hV' : shortW x'.1 x'.2 = shortW (ι x.1) (ι x.2) := rfl
  have hV : shortW x'.1 x'.2 = (shortW x.1 x.2).map ι := by rw [shortW_map]
  obtain ⟨φ, hφφ, hφpt⟩ := exists_phi p ι x.1 x.2 h0 (shortW x'.1 x'.2) hV
  have hπ0 : frobEnd x' * frobEnd x' = -((p ^ n : ℕ) : EndF x') := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny
      (shortW x'.1 x'.2).toAffine
    rw [TauCeti.Isogeny.Hom.mul_def]
    unfold frobEnd
    rw [h, htr, zero_smul, zero_sub, nsmul_eq_mul, hcard, ← TauCeti.Isogeny.Hom.one_def, mul_one]
  have hπ' : frobEnd x' ^ 2 = -((p ^ n : ℕ) : EndF x') := by rw [sq]; exact hπ0
  have hφ' : φ ^ 2 = -(p : EndF x') := by rw [sq, hφφ]; push_cast; rfl
  obtain ⟨c, hc, hcases⟩ := endBasis_dichotomy (R := EndF x') hfin p (Fact.out) hp5 n hn
    (frobEnd x') φ hπ' hφ'
  have hend : endIndex x' = c := by
    unfold endIndex
    rw [dite_eq_left (inferInstance : (shortW x'.1 x'.2).IsElliptic)]
    exact hc
  rcases hcases with ⟨hb, hidx⟩ | ⟨hp4, ω, hb, hω, ⟨ε, hε, h2ω⟩, hidx⟩
  · refine ⟨φ, hb, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [sq, hφφ]; simp
    · rw [hend]; exact hidx
    · rintro ⟨e₁, e₂, e₃, hs⟩
      have : CharP F p := inferInstance
      obtain ⟨P, hP2, hPgen⟩ := exists_generator_torsion_of_sq_lt (F := F) hp5
        (shortW x'.1 x'.2) hlt 2 (by norm_num) (by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out)]
          intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
      exact not_all_poly_of_split p hp5 ι x.1 x.2 hx (shortW x'.1 x'.2) hV'
        (AlgebraicClosure F) φ (hφpt (AlgebraicClosure F)) e₁ e₂ e₃ hs ⟨P, hP2, hPgen⟩
        (fun z => (hb z).exists)
  · refine ⟨ω, hb, Or.inr ⟨hp4, ?_, hω, ?_⟩⟩
    · exact exists_split_of_half p hp5 ι x.1 x.2 hx (shortW x'.1 x'.2) hV'
        (AlgebraicClosure F) φ ω (hφpt (AlgebraicClosure F)) ε hε h2ω
    · rw [hend]; exact hidx

end RamanujanPetersson
