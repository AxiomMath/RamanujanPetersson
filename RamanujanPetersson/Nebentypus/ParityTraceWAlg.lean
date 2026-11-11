module

public import RamanujanPetersson.Nebentypus.ParityPreserve
public import RamanujanPetersson.Gamma0.Modular.Level.TraceWAlg

/-!
# Elementary identities for the action on `VNParity`

On `VNParity N w`, an element of `ℚ[M₂(ℤ)]` that is `0` modulo `±1` acts by `0`, `1 - [M]` acts by
`Φ ↦ Φ - Φ|M`, and `[sI] ξ` acts by `Φ ↦ (Φ|sI)|ξ`. Elements supported on matrices of a determinant
coprime to `N`, and the scalar matrices `sI` with `s` coprime to `N`, preserve `VNParity N w`.

## Main results

* `algActN_of_pmEq_zero_parity`: an element equal to `0` modulo `±1` acts by `0`.
* `algActN_one_sub_parity`: `algActN N w (1 - hk M) Φ = Φ - actN N w M Φ`.
* `algActN_mem_VNParity_trw`, `actN_pScal_mem_VNParity_trw`: preservation of `VNParity N w`.
* `algActN_scal_mul_parity`: the action of `[sI] ξ`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- If `PMEq ξ 0`, then `algActN N w ξ Φ = 0` for every `Φ ∈ VNParity N w`. -/
theorem algActN_of_pmEq_zero_parity {ξ : HeckeAlg} (h : PMEq ξ 0)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ = 0 := by
  rw [algActN_pmEq_parity N w h Φ hΦ,
    algActN_zero_trw]
  rfl

/-- For `Φ ∈ VNParity N w`, `algActN N w (1 - hk M) Φ = Φ - actN N w M Φ`. -/
theorem algActN_one_sub_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w)
    (M : Mat2) :
    algActN N w (1 - hk M) Φ = Φ - actN N w M Φ := by
  rw [algActN_sub_trw, LinearMap.sub_apply,
    algActN_one_parity N w Φ hΦ, algActN_hk]

/-- An element `ξ` supported on matrices of determinant `m` coprime to `N` maps `VNParity N w` into
itself. -/
theorem algActN_mem_VNParity_trw (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ ∈ VNParity N w :=
  algActN_mem_VNParity_of_supp N w m hm ξ hS Φ hΦ

/-- For `s` coprime to `N`, `actN N w (pScal s)` maps `VNParity N w` into itself. -/
theorem actN_pScal_mem_VNParity_trw (s : ℕ) (hs : s.Coprime N)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w (pScal s) Φ ∈ VNParity N w := by
  refine actN_mem_VNParity N w _ ?_ Φ hΦ
  have hd : (pScal s).det = (s : ℤ) * s := by
    simp [pScal, Matrix.det_fin_two]
  rw [hd]
  have hu := (ZMod.isUnit_iff_coprime s N).2 hs
  simpa using hu.mul hu

/-- For `Φ ∈ VNParity N w`,
`algActN N w (hk (pScal s) * ξ) Φ = algActN N w ξ (actN N w (pScal s) Φ)`. -/
theorem algActN_scal_mul_parity (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w (hk (pScal s) * ξ) Φ =
      algActN N w ξ (actN N w (pScal s) Φ) := by
  rw [algActN_mul_parity N w _ _ Φ hΦ, algActN_hk]

end RamanujanPeterssonNebentypus
