module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.EichAnalysis
public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.BolAn1

/-!
# Iterated derivatives of the Eichler integral

For `g` holomorphic on the upper half plane with exponential decay on every half plane `Im z ≥ ε`,
`ε > 0` (`ExpDecayAn3 g`), the Eichler integral `eich m g` is analytic on the upper half plane and
`D^(m+1) (eich m g) = (-1)^(m+1) m! g` there, where `D = deriv`.

## Main results

* `analyticOnNhd_eich_an1`: `eich m g` is analytic on the upper half plane.
* `iterate_deriv_eich_an1`: `D^(m+1) (eich m g) = (-1)^(m+1) m! g` on the upper half plane.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open Set

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, `eich m g` is analytic on the
upper half plane. -/
theorem analyticOnNhd_eich_an1 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3)
    (hdec : ExpDecayAn3 g) (m : ℕ) : AnalyticOnNhd ℂ (eich m g) UHP_an1 :=
  (differentiableOn_eich_an3 hd hdec m).analyticOnNhd isOpen_UHP_an1

/-- For `g` holomorphic on the upper half plane with `ExpDecayAn3 g`, the `(m + 1)`-st derivative
of `eich m g` is `(-1)^(m+1) m! g` on the upper half plane. -/
theorem iterate_deriv_eich_an1 (m : ℕ) : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g UHPAn3 →
    ExpDecayAn3 g →
    EqOn (deriv^[m + 1] (eich m g)) (fun z => ((-1) ^ (m + 1) * (m.factorial : ℂ)) * g z)
      UHP_an1 := by
  induction m with
  | zero =>
    intro g hd hdec z hz
    have := (hasDerivAt_eich_an3 hd hdec 0 hz).deriv
    rw [eich_zero_deriv_an3 hd hdec hz] at this
    simp only [zero_add, Function.iterate_one]
    rw [this]
    simp
  | succ m ih =>
    intro g hd hdec
    rw [Function.iterate_succ_apply]
    have h1 : EqOn (deriv (eich (m + 1) g))
        (fun z => (-((m + 1 : ℕ) : ℂ)) * eich m g z) UHP_an1 := by
      intro z hz
      rw [(hasDerivAt_eich_an3 hd hdec (m + 1) hz).deriv, eich_succ_deriv_an3 hd hdec m hz]
    refine (iterate_deriv_congr_an1 h1 (m + 1)).trans ?_
    intro z hz
    have e1 := iterate_deriv_const_mul_an1 (analyticOnNhd_eich_an1 hd hdec m)
      (-((m + 1 : ℕ) : ℂ)) (m + 1) hz
    simp only at e1 ⊢
    rw [e1, ih hd hdec hz]
    simp only [Nat.factorial_succ]
    push_cast
    ring

end RamanujanPeterssonGeneral
