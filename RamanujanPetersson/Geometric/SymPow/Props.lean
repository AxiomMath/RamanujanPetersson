module

public import RamanujanPetersson.Geometric.SymPow.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Properties of `symPowMatrix`

`symPowMatrix k` commutes with ring homomorphisms applied entrywise; for a lower triangular `g`
(`g₀₁ = 0`) it is upper triangular with diagonal entries `g₀₀ⁱ g₁₁^(k-i)`; and it depends
continuously on `g` over a topological ring.

## Main results

* `symPowMatrix_map`: `symPowMatrix k (g.map f) = (symPowMatrix k g).map f`.
* `symPowMatrix_lower_upperTriangular`, `symPowMatrix_lower_diag`: the lower triangular case.
* `continuous_symPowMatrix`: `g ↦ symPowMatrix k g` is continuous.
-/

@[expose] public noncomputable section

open MvPolynomial Matrix

namespace RamanujanPetersson

namespace SymPow

section map

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `symPowMatrix k (g.map f) = (symPowMatrix k g).map f` for a ring homomorphism `f`. -/
lemma symPowMatrix_map (f : R →+* S) (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    symPowMatrix k (g.map f) = (symPowMatrix k g).map f := by
  ext i j
  have h : ∀ c : Fin 2, lin (g.map f) c = MvPolynomial.map f (lin g c) := by
    intro c; simp [lin]
  simp only [symPowMatrix, Matrix.map_apply, substAlg_monoP, h, ← coeff_map, map_mul, map_pow]

end map

variable {R : Type*} [CommRing R]

/-- For `g₀₁ = 0` and `j ≤ k`:
`substAlg g (x^j y^(k-j)) = ∑_{r ≤ j} C(j, r) g₀₀^r g₁₀^(j-r) g₁₁^(k-j) x^r y^(k-r)`. -/
lemma substAlg_monoP_lower (g : Matrix (Fin 2) (Fin 2) R) (hg : g 0 1 = 0) {k j : ℕ}
    (hj : j ≤ k) :
    substAlg g (monoP R k j) = ∑ r ∈ Finset.range (j + 1),
      C ((j.choose r : R) * g 0 0 ^ r * g 1 0 ^ (j - r) * g 1 1 ^ (k - j)) * monoP R k r := by
  rw [substAlg_monoP]
  have h0 : lin g 0 = C (g 0 0) * X 0 + C (g 1 0) * X 1 := rfl
  have h1 : lin g 1 = C (g 1 1) * X 1 := by simp [lin, hg]
  rw [h0, h1, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have : k - r = (j - r) + (k - j) := by omega
  simp only [monoP, this, mul_pow, pow_add, map_mul, map_pow, map_natCast]
  ring

/-- For `g₀₁ = 0`, the `(i, j)` entry of `symPowMatrix k g` is `C(j, i) g₀₀ⁱ g₁₀^(j-i) g₁₁^(k-j)`
if `i ≤ j`, and `0` otherwise. -/
lemma symPowMatrix_lower_apply (g : Matrix (Fin 2) (Fin 2) R) (hg : g 0 1 = 0) (k : ℕ)
    (i j : Fin (k + 1)) :
    symPowMatrix k g i j =
      if (i : ℕ) ≤ j then
        ((j : ℕ).choose i : R) * g 0 0 ^ (i : ℕ) * g 1 0 ^ ((j : ℕ) - i) * g 1 1 ^ (k - j)
      else 0 := by
  have hi := Nat.lt_succ_iff.mp i.2
  have hj := Nat.lt_succ_iff.mp j.2
  simp only [symPowMatrix]
  rw [substAlg_monoP_lower g hg hj]
  simp only [coeff_sum, coeff_C_mul, monoP_eq, coeff_monomial]
  have key : ∀ r ∈ Finset.range ((j : ℕ) + 1),
      (expo k i = expo k r) ↔ r = i := by
    intro r hr
    have hr' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact ⟨fun h => expo_injective (by omega) hi h.symm, fun h => by rw [h]⟩
  rw [Finset.sum_congr rfl (fun r hr => by rw [if_congr (key r hr) rfl rfl])]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp []

/-- For `g₀₁ = 0`, `symPowMatrix k g` is upper triangular. -/
lemma symPowMatrix_lower_upperTriangular (g : Matrix (Fin 2) (Fin 2) R) (hg : g 0 1 = 0)
    (k : ℕ) : (symPowMatrix k g).IsUpperTriangular := by
  intro i j hji
  rw [symPowMatrix_lower_apply g hg]
  have : ¬ ((i : ℕ) ≤ j) := by simpa using hji
  simp [this]

/-- For `g₀₁ = 0`, the `i`-th diagonal entry of `symPowMatrix k g` is `g₀₀ⁱ g₁₁^(k-i)`. -/
lemma symPowMatrix_lower_diag (g : Matrix (Fin 2) (Fin 2) R) (hg : g 0 1 = 0) (k : ℕ)
    (i : Fin (k + 1)) : symPowMatrix k g i i = g 0 0 ^ (i : ℕ) * g 1 1 ^ (k - i) := by
  rw [symPowMatrix_lower_apply g hg]
  simp

section cont

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- Every coefficient of `F g` depends continuously on the matrix `g`. -/
def CoeffCont (F : Matrix (Fin 2) (Fin 2) R → MvPolynomial (Fin 2) R) : Prop :=
  ∀ d, Continuous fun g => (F g).coeff d

/-- `CoeffCont` is preserved by products. -/
lemma CoeffCont.mul {F G : Matrix (Fin 2) (Fin 2) R → MvPolynomial (Fin 2) R}
    (hF : CoeffCont F) (hG : CoeffCont G) : CoeffCont (fun g => F g * G g) := by
  intro d
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun x _ => (hF _).mul (hG _)

/-- `CoeffCont` is preserved by powers. -/
lemma CoeffCont.pow {F : Matrix (Fin 2) (Fin 2) R → MvPolynomial (Fin 2) R}
    (hF : CoeffCont F) (n : ℕ) : CoeffCont (fun g => F g ^ n) := by
  induction n with
  | zero => intro d; simp only [pow_zero]; exact continuous_const
  | succ n ih => simpa only [pow_succ] using ih.mul hF

/-- The coefficients of `lin g j` depend continuously on `g`. -/
lemma coeffCont_lin (j : Fin 2) : CoeffCont (fun g : Matrix (Fin 2) (Fin 2) R => lin g j) := by
  intro d
  simp only [lin, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]
  have c : ∀ a b : Fin 2, Continuous fun g : Matrix (Fin 2) (Fin 2) R => g a b :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  exact ((c 0 j).mul continuous_const).add ((c 1 j).mul continuous_const)

/-- `g ↦ symPowMatrix k g` is continuous. -/
lemma continuous_symPowMatrix (k : ℕ) :
    Continuous fun g : Matrix (Fin 2) (Fin 2) R => symPowMatrix k g := by
  refine continuous_matrix fun i j => ?_
  simp only [symPowMatrix, substAlg_monoP]
  exact ((coeffCont_lin 0).pow _ |>.mul ((coeffCont_lin 1).pow _)) _

end cont

end SymPow

end RamanujanPetersson
