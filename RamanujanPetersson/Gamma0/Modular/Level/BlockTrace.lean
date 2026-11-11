module

public import RamanujanPetersson.Gamma0.Modular.Level.PolyTrace

/-!
# The trace of a block operator

For a finite index type `ι`, an endomorphism `R` of `ℂ[X]_{≤ w}` and a matrix `K : ι → ι → ℂ`, the
block operator `Ψ ↦ (y ↦ ∑ₓ K y x • R (Ψ x))` on `ι → ℂ[X]_{≤ w}`, the tensor product of `K` and
`R`, has trace `(∑_y K y y) · tr R`.

## Main definitions

* `Vw w`: the polynomials of degree `≤ w`, `ℂ[X]_{≤ w} = degreeLT ℂ (w + 1)`.
* `blockOp w R K`: the block operator `Ψ ↦ (y ↦ ∑ₓ K y x • R (Ψ x))`.

## Main results

* `trace_blockOp`: `tr (blockOp w R K) = (∑_y K y y) · tr R`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.TrVN

open RamanujanPetersson Polynomial Finset

/-- The polynomials of degree `≤ w`, `ℂ[X]_{≤ w} = degreeLT ℂ (w + 1)`. -/
abbrev Vw (w : ℕ) := degreeLT ℂ (w + 1)

/-- The block operator `Ψ ↦ (y ↦ ∑ₓ K y x • R (Ψ x))`. -/
def blockOp {ι : Type*} [Fintype ι] (w : ℕ) (R : Module.End ℂ (Vw w)) (K : ι → ι → ℂ) :
    Module.End ℂ (ι → Vw w) where
  toFun Ψ y := ∑ x, K y x • R (Ψ x)
  map_add' Ψ Φ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Ψ := by
    ext1 y; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

/-- The trace of `blockOp w R K` is `(∑_y K y y) · tr R`. -/
theorem trace_blockOp {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) (R : Module.End ℂ (Vw w))
    (K : ι → ι → ℂ) :
    LinearMap.trace ℂ _ (blockOp w R K) = (∑ y, K y y) * LinearMap.trace ℂ _ R := by
  let b := degLTbasis w
  let B := Pi.basis (fun _ : ι => b)
  rw [LinearMap.trace_eq_matrix_trace ℂ B, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B ⟨y, i⟩ = Pi.single y (b i) := by simp [B, Pi.basis_apply]
  have hrepr : ∀ z : ι → Vw w, B.repr z ⟨y, i⟩ = b.repr (z y) i := fun z => by
    simp [B, Pi.basis_repr]
  have : blockOp w R K (Pi.single y (b i)) y = K y y • R (b i) := by
    simp only [blockOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hB, hrepr, this]
  simp

end RamanujanPeterssonGeneral.TrVN
