module

public import RamanujanPetersson.Nebentypus.ParitySymPow
public import RamanujanPetersson.Nebentypus.ParityTensor
public import RamanujanPetersson.Nebentypus.ParityWeightBound
public import RamanujanPetersson.Nebentypus.ParityRealizability
public import RamanujanPetersson.Gamma0.Geometric.Core

/-!
# The representation `Sym^w ρ₂ ⊗ π_N` on `U = Y₁(N₀)`, for every `w`

Let `F` be the family of Tate normal forms over `U = Spec F_p[T][1/Δ]` with `N₀ = 5` or `7`, let
`N₀ ∣ N` with `p ∤ N`, and let `ℓ ≠ p` be a prime and `ι : ℚ_ℓ →+* ℂ`. Let `ρ₂` be the `ℓ`-adic
representation of `π₁(U)` attached to the family, `ρw` its unnormalised `w`-th symmetric power, and
`π` the permutation representation of the finite étale cover of `U` counting the points of level
`N`. At `t ∈ U(F_q)`, the Frobenius traces of `ρw` and `π` are `symTrace w a_t q` and
`levelCount N t` (read along `ι`), where `a_t` is the trace of Frobenius of the fibre at `t`. At a
closed point of degree `d`, the Frobenius eigenvalues of `ρw` have absolute value `p^(d w / 2)`,
those of `π` absolute value `1`, and `det ρ₂ ^ w` takes the value `p^(d w)`. The tensor product
`ρw ⊗ π` has Frobenius trace `symTrace w a_t q · levelCount N t` and is pointwise mixed of weight
`≤ w`.

## Main results

* `exists_parityFamilyFactors`: the representations `ρ₂`, `ρw` and `π` with the properties above.
* `exists_parityFamilyTensor`: the representation `ρw ⊗ π` with the properties above.
* `exists_parityFamilyTensor_realizable`: a continuous `ι`-realizable representation of `π₁(U)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
  Stacks.EtaleCohomology

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson
open RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- There are continuous representations `ρ₂`, `ρw` and `π` of `π₁(U)` in `GL₂(ℚ_ℓ)`,
`GL_{w+1}(ℚ_ℓ)` and `GL_r(ℚ_ℓ)` such that: `ρw` is trivial if `w = 0`; `π` fixes a nonzero vector;
`ι` of `det ρ₂ ^ w` at the Frobenius of a closed point `y` is `p ^ (deg y · w)`; at
`t ∈ U(F_{pⁿ})`, `ι (tr ρw(Frob_t)) = symTrace w a_t pⁿ` (with `a_t = traceFrob (F.fibre t)`) and
`ι (tr π(Frob_t)) = levelCount N t`; every Frobenius eigenvalue of `ρw` at `y` has absolute value
`p ^ (deg y · w / 2)`, so `ρw` is pointwise mixed of weight `≤ w`; and every Frobenius eigenvalue
of `π` has absolute value `1`. -/
theorem exists_parityFamilyFactors
    (F : TateFamily p) (hF : F = five ∨ F = seven)
    [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℕ) :
    ∃ (r : ℕ)
      (ρ₂ : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin 2) ℚ_[ℓ])
      (ρw : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin (w + 1)) ℚ_[ℓ])
      (π : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin r) ℚ_[ℓ]),
      Continuous ρ₂ ∧
      Continuous ρw ∧
      Continuous π ∧
      (w = 0 → ∀ g, ρw g = 1) ∧
      (∃ v : Fin r → ℚ_[ℓ], v ≠ 0 ∧
        ∀ g, Matrix.vecMul v
          ((π g : GL (Fin r) ℚ_[ℓ]) :
            Matrix (Fin r) (Fin r) ℚ_[ℓ]) = v) ∧
      (∀ y : closedPoints (base F.disc),
        ι ((((determinantPowCharacter ρ₂ w)
          (geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y) : ℚ_[ℓ]ˣ) :
              ℚ_[ℓ])) =
          (((p : ℝ) ^
            (residueDegree (baseHom F.disc) y.1 * w) : ℝ) : ℂ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
        ι (((ρw (baseFrob t) : GL (Fin (w + 1)) ℚ_[ℓ]) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ]).trace) =
            (symTrace w (traceFrob (F.fibre t)) (p ^ n) : ℂ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
        ι (((π (baseFrob t) : GL (Fin r) ℚ_[ℓ]) :
          Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace) =
            (F.levelCount N t : ℂ)) ∧
      (∀ (y : closedPoints (base F.disc)) (z : ℂ),
        (((ρw (geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y) :
          GL (Fin (w + 1)) ℚ_[ℓ]) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
        ‖z‖ =
          ((p ^ 1 : ℕ) : ℝ) ^
            ((((residueDegree (baseHom F.disc) y.1 : ℤ) * (w : ℤ) : ℤ) : ℝ) / 2)) ∧
      IsPointwiseMixedOfWeightLE
        (baseHom F.disc) (basePoint F.disc) (p ^ 1)
        ι (w : ℤ) ρw ∧
      (∀ (y : closedPoints (base F.disc)) (z : ℂ),
        (((π (geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y) :
          GL (Fin r) ℚ_[ℓ]) :
          Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
        ‖z‖ = 1) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨ρ₂, hρ₂c, hρ₂⟩ :=
    exists_rhoTwo_of_curve F.curve ℓ hℓ
  obtain ⟨σ, hσc, hσ0, hσ⟩ :=
    exists_symPowRepRaw ℚ_[ℓ] w
  obtain ⟨Y, hYne, hYcnt⟩ :=
    exists_levelCover F hF N hN hpN
  obtain ⟨r, π, hπc, hπtr, hπu, hπfix⟩ :=
    exists_permRep Y ℓ
  let ρw :
      EtaleFundamentalGroup (base F.disc) (basePoint F.disc) →*
        GL (Fin (w + 1)) ℚ_[ℓ] :=
    σ.comp ρ₂
  have hρwc : Continuous ρw :=
    hσc.comp hρ₂c
  have hgrp : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      ((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly =
        Polynomial.X ^ 2 -
          Polynomial.C (traceFrob (F.fibre t) : ℚ_[ℓ]) * Polynomial.X +
          Polynomial.C (((p ^ n : ℕ) : ℤ) : ℚ_[ℓ]) := by
    intro n hn t
    rw [hρ₂ n hn t, F.curve_map_baseEval t]
    simp
  have hHasse : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      traceFrob (F.fibre t) ^ 2 ≤
        4 * ((p ^ n : ℕ) : ℤ) := by
    intro n hn t
    have h := traceFrob_sq_le_card (F.fibre t)
    rwa [Fintype.card_eq_nat_card,
      GaloisField.card p n (by omega)] at h
  have hρwtr : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      ι (((ρw (baseFrob t) : GL (Fin (w + 1)) ℚ_[ℓ]) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ]).trace) =
        (symTrace w (traceFrob (F.fibre t)) (p ^ n) : ℂ) := by
    intro n hn t
    exact trace_symPowRaw_eq_symTrace ι w
      ((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
      ((σ (ρ₂ (baseFrob t)) : GL (Fin (w + 1)) ℚ_[ℓ]) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ])
      (traceFrob (F.fibre t)) (p ^ n)
      (by simpa using hgrp n hn t)
      (fun α β h => hσ _ ι α β h)
  have hπtrace : ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
      ι (((π (baseFrob t) : GL (Fin r) ℚ_[ℓ]) :
        Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace) =
        (F.levelCount N t : ℂ) := by
    intro n hn t
    have hc :
        (Nat.card
          {z : (finiteEtaleFiberFunctor
              (basePoint F.disc)).obj Y //
            baseFrob t • z = z} : ℚ_[ℓ]) =
          (F.levelCount N t : ℚ_[ℓ]) := by
      rw [natCard_fixed_baseFrob Y hn t, hYcnt n hn t]
    rw [hπtr, hc, map_natCast]
  have hpure : ∀ (y : closedPoints (base F.disc)) (z : ℂ),
      (((ρw (geometricFrobeniusFamily
          (baseHom F.disc) (basePoint F.disc) y) :
        GL (Fin (w + 1)) ℚ_[ℓ]) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
      ‖z‖ =
        ((p ^ 1 : ℕ) : ℝ) ^
          ((((residueDegree (baseHom F.disc) y.1 : ℤ) * (w : ℤ) : ℤ) : ℝ) / 2) := by
    intro y z hz
    obtain ⟨hdeg, t, ht⟩ :=
      exists_bPoint_baseClosed_eq y
    have hfr :
        baseFrob t =
          geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y := by
      have e : basePt t = y.1 :=
        congrArg Subtype.val ht
      unfold baseFrob
      rw [e, ht, Nat.div_self hdeg, pow_one]
    rw [← hfr] at hz
    have hn := norm_root_symPowRaw ι w
      ((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ])
      ((σ (ρ₂ (baseFrob t)) : GL (Fin (w + 1)) ℚ_[ℓ]) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ])
      (traceFrob (F.fibre t))
      (p ^ residueDegree (baseHom F.disc) y.1)
      (pow_pos hp0 _)
      (hHasse _ hdeg t)
      (by simpa using hgrp _ hdeg t)
      (fun α β h => hσ _ ι α β h) z hz
    rw [hn]
    simp only [pow_one]
    have hp : (0 : ℝ) ≤ p := by positivity
    rw [Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hp]
    congr 1
    push_cast
    ring
  have hmixed :
      IsPointwiseMixedOfWeightLE
        (baseHom F.disc) (basePoint F.disc) (p ^ 1)
        ι (w : ℤ) ρw := by
    intro y z hz
    refine ⟨w, le_rfl, ?_⟩
    simpa only [Int.cast_mul, Int.cast_natCast] using hpure y z hz
  have hdet : ∀ y : closedPoints (base F.disc),
      ι ((((determinantPowCharacter ρ₂ w)
        (geometricFrobeniusFamily
          (baseHom F.disc) (basePoint F.disc) y) : ℚ_[ℓ]ˣ) :
            ℚ_[ℓ])) =
        (((p : ℝ) ^
          (residueDegree (baseHom F.disc) y.1 * w) : ℝ) : ℂ) := by
    intro y
    obtain ⟨hdeg, t, ht⟩ := exists_bPoint_baseClosed_eq y
    have hfr :
        baseFrob t =
          geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y := by
      have e : basePt t = y.1 := congrArg Subtype.val ht
      unfold baseFrob
      rw [e, ht, Nat.div_self hdeg, pow_one]
    have hdet₂ :
        (((ρ₂ (baseFrob t) : GL (Fin 2) ℚ_[ℓ]) :
          Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det) =
            (((p ^ residueDegree
              (baseHom F.disc) y.1 : ℕ) : ℤ) : ℚ_[ℓ]) := by
      rw [Matrix.det_eq_sign_charpoly_coeff]
      rw [hgrp _ hdeg t]
      simp [Polynomial.mul_coeff_zero]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [← hfr]
    simp only [determinantPowCharacter, MonoidHom.comp_apply,
      powMonoidHom_apply, Matrix.GeneralLinearGroup.val_det_apply,
      Units.val_pow_eq_pow_val, map_pow, hdet₂]
    norm_num [map_pow]
    rw [← pow_mul]
  have hρw0 : w = 0 → ∀ g, ρw g = 1 := by
    intro hw g
    simp only [ρw, MonoidHom.comp_apply, hσ0 hw]
  obtain ⟨vπ, hvπ, hvπfix⟩ := hπfix hYne
  refine ⟨r, ρ₂, ρw, π, hρ₂c, hρwc, hπc, hρw0,
    ⟨vπ, hvπ, hvπfix⟩, hdet,
    hρwtr, hπtrace, hpure, hmixed, ?_⟩
  intro y z hz
  exact hπu _ ι z hz

/-- There are continuous representations `ρ₂ : π₁(U) →* GL₂(ℚ_ℓ)` and `ρ : π₁(U) →* GL_d(ℚ_ℓ)` such
that: `ι` of `det ρ₂ ^ w` at the Frobenius of a closed point `y` is `p ^ (deg y · w)`;
`ι (tr ρ(Frob_t)) = symTrace w a_t pⁿ · levelCount N t` at `t ∈ U(F_{pⁿ})`, with
`a_t = traceFrob (F.fibre t)`; `ρ` is pointwise mixed of weight `≤ w`; `ρ` fixes a nonzero vector
if `w = 0`; and every Frobenius eigenvalue `z` of `ρ` at `y` has `‖z‖² = p ^ (deg y · w)`. -/
theorem exists_parityFamilyTensor
    (F : TateFamily p) (hF : F = five ∨ F = seven)
    [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℕ) :
    ∃ (d : ℕ)
      (ρ₂ : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin 2) ℚ_[ℓ])
      (ρ : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin d) ℚ_[ℓ])
      (hρ₂ : Continuous ρ₂)
      (hρ : Continuous ρ),
      (∀ y : closedPoints (base F.disc),
        ι ((((determinantPowCharacter ρ₂ w)
          (geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y) : ℚ_[ℓ]ˣ) :
              ℚ_[ℓ])) =
          (((p : ℝ) ^
            (residueDegree (baseHom F.disc) y.1 * w) : ℝ) : ℂ)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
        ι (((ρ (baseFrob t) : GL (Fin d) ℚ_[ℓ]) :
          Matrix (Fin d) (Fin d) ℚ_[ℓ]).trace) =
          (symTrace w (traceFrob (F.fibre t)) (p ^ n) : ℂ) *
            (F.levelCount N t : ℂ)) ∧
      IsPointwiseMixedOfWeightLE
        (baseHom F.disc) (basePoint F.disc) (p ^ 1)
        ι (w : ℤ) ρ ∧
      (w = 0 → ∃ v : Fin d → ℚ_[ℓ], v ≠ 0 ∧
        ∀ g, Matrix.vecMul v
          ((ρ g : GL (Fin d) ℚ_[ℓ]) :
            Matrix (Fin d) (Fin d) ℚ_[ℓ]) = v) ∧
      (∀ (y : closedPoints (base F.disc)) (z : ℂ),
        (((ρ (geometricFrobeniusFamily
            (baseHom F.disc) (basePoint F.disc) y) :
          GL (Fin d) ℚ_[ℓ]) :
          Matrix (Fin d) (Fin d) ℚ_[ℓ]).charpoly.map ι).IsRoot z →
        ‖z‖ ^ 2 =
          (p : ℝ) ^ (residueDegree (baseHom F.disc) y.1 * w)) := by
  obtain ⟨r, ρ₂, ρw, π, hρ₂c, hρwc, hπc, hρw0, hπfix,
      hdet,
      hρwtr, hπtrace,
      hρwpure, _, hπunit⟩ :=
    exists_parityFamilyFactors F hF N hN hpN ℓ hℓ ι w
  obtain ⟨ρ, hρc, hρmat, hρroot, hρfix⟩ :=
    exists_tensorRep_right_unit ρw π hρwc hπc
  refine ⟨(w + 1) * r, ρ₂, ρ, hρ₂c, hρc, hdet, ?_, ?_, ?_, ?_⟩
  · intro n hn t
    rw [hρmat, trace_tensorMat, map_mul,
      hρwtr n hn t, hπtrace n hn t]
  · intro y z hz
    refine ⟨w, le_rfl, ?_⟩
    simpa only [Int.cast_mul, Int.cast_natCast] using hρroot
      (geometricFrobeniusFamily
        (baseHom F.disc) (basePoint F.disc) y)
      ι
      (((p ^ 1 : ℕ) : ℝ) ^
        ((((residueDegree (baseHom F.disc) y.1 : ℤ) *
          (w : ℤ) : ℤ) : ℝ) / 2))
      (hρwpure y) (hπunit y) z hz
  · intro hw
    obtain ⟨vπ, hvπ, hvπfix⟩ := hπfix
    let v₁ : Fin (w + 1) → ℚ_[ℓ] := fun _ => 1
    have hv₁ : v₁ ≠ 0 := by
      intro h
      have he := congrFun h ⟨0, by omega⟩
      simp [v₁] at he
    have hv₁fix : ∀ g, Matrix.vecMul v₁
        ((ρw g : GL (Fin (w + 1)) ℚ_[ℓ]) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) ℚ_[ℓ]) = v₁ := by
      intro g
      rw [hρw0 hw g]
      simp
    exact hρfix v₁ vπ hv₁ hvπ hv₁fix hvπfix
  · intro y z hz
    have hn := hρroot
      (geometricFrobeniusFamily
        (baseHom F.disc) (basePoint F.disc) y)
      ι
      (((p ^ 1 : ℕ) : ℝ) ^
        ((((residueDegree (baseHom F.disc) y.1 : ℤ) *
          (w : ℤ) : ℤ) : ℝ) / 2))
      (hρwpure y) (hπunit y) z hz
    rw [hn]
    simp only [pow_one]
    have hp : (0 : ℝ) ≤ p := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring

/-- There is a continuous representation `ρ : π₁(U) →* GL_d(ℚ_ℓ)` that is `ι`-realizable
(`IsIotaRealizable`). -/
theorem exists_parityFamilyTensor_realizable
    (F : TateFamily p) (hF : F = five ∨ F = seven)
    [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (ι : ℚ_[ℓ] →+* ℂ) (w : ℕ) :
    ∃ (d : ℕ)
      (ρ : EtaleFundamentalGroup
          (base F.disc) (basePoint F.disc) →*
        GL (Fin d) ℚ_[ℓ]),
      Continuous ρ ∧
      IsIotaRealizable
        (baseHom F.disc) (basePoint F.disc) ι ρ := by
  obtain ⟨d, ρ₂, ρ, hρ₂, hρ, hdet, _, _, _, hpure⟩ :=
    exists_parityFamilyTensor F hF N hN hpN ℓ hℓ ι w
  refine ⟨d, ρ, hρ, ?_⟩
  exact isIotaRealizable_parityTensor
    (baseHom F.disc) (basePoint F.disc) ι
    ρ₂ ρ hρ₂ hρ w
    (fun y =>
      (p : ℝ) ^ (residueDegree (baseHom F.disc) y.1 * w))
    (fun _ => pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)
    hdet hpure

end RamanujanPeterssonNebentypus
