module

public import RamanujanPetersson.EllipticCurve.Hasse.Parallelogram
public import RamanujanPetersson.EllipticCurve.Hasse.QuadForm

/-!
# Manin's sequence `d(m,n) = ht (m Ψ - n P₀)`

From the parallelogram law (with `B = P₀`, resp. `B = Ψ`), `ht P₀ = 1` and `ht Ψ = q`:
`d(m,n+1)+d(m,n-1) = 2d(m,n)+2`, `d(m+1,n)+d(m-1,n) = 2d(m,n)+2q`; `d 0 0 = 0`, `d 1 0 = q`,
`d 0 1 = 1`. Hence `ht (Ψ - P₀) = N` implies `(q+1-N)² ≤ 4q`.

## Main results

* `sq_le_of_ht_Psi_sub`: if `ht (Ψ - P₀) = N`, then `(q + 1 - N)² ≤ 4q`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq (RatFunc F)] (a b : F)
  [(twist a b).IsElliptic]

/-- If `2 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, `q = #F` is odd and `ht (Ψ - P₀) = N`, then
`(q + 1 - N)² ≤ 4q`. -/
theorem sq_le_of_ht_Psi_sub (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hq : Odd (Fintype.card F)) (N : ℕ) (hN : ht a b (Psi a b hq - P0 a b) = N) :
    ((Fintype.card F : ℤ) + 1 - N) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  have hqpos : 0 < q := by
    have : 0 < Fintype.card F := Fintype.card_pos
    simp only [hqdef]; exact_mod_cast this
  let d : ℤ → ℤ → ℤ := fun m n => (ht a b (m • Psi a b hq - n • P0 a b) : ℤ)
  have hP0 : (ht a b (P0 a b) : ℤ) = 1 := by rw [ht_P0]; simp
  have hPsi : (ht a b (Psi a b hq) : ℤ) = q := by rw [ht_Psi]
  have pl : ∀ A B : (twist a b).toAffine.Point, (ht a b (A + B) : ℤ) + ht a b (A - B)
      = 2 * ht a b A + 2 * ht a b B := fun A B => by exact_mod_cast ht_add_add_sub a b h2 hΔ A B
  have hn : ∀ m n, d m (n + 1) + d m (n - 1) = 2 * d m n + 2 := by
    intro m n
    have := pl (m • Psi a b hq - n • P0 a b) (P0 a b)
    have e1 : m • Psi a b hq - n • P0 a b + P0 a b = m • Psi a b hq - (n - 1) • P0 a b := by
      rw [sub_smul, one_smul]; abel
    have e2 : m • Psi a b hq - n • P0 a b - P0 a b = m • Psi a b hq - (n + 1) • P0 a b := by
      rw [add_smul, one_smul]; abel
    rw [e1, e2, hP0] at this
    simp only [d]; linarith
  have hm : ∀ m n, d (m + 1) n + d (m - 1) n = 2 * d m n + 2 * q := by
    intro m n
    have := pl (m • Psi a b hq - n • P0 a b) (Psi a b hq)
    have e1 : m • Psi a b hq - n • P0 a b + Psi a b hq = (m + 1) • Psi a b hq - n • P0 a b := by
      rw [add_smul, one_smul]; abel
    have e2 : m • Psi a b hq - n • P0 a b - Psi a b hq = (m - 1) • Psi a b hq - n • P0 a b := by
      rw [sub_smul, one_smul]; abel
    rw [e1, e2, hPsi] at this
    simp only [d]; linarith
  have h00 : d 0 0 = 0 := by simp [d, ht_zero]
  have h10 : d 1 0 = q := by simpa [d] using hPsi
  have h01 : d 0 1 = 1 := by simp [d, ht_neg, hP0]
  have h11 : d 1 1 = N := by simp [d, hN]
  have cf := closed_form q N d hn hm h00 h10 h01 h11
  refine sq_le_of_forall_nonneg q (q + 1 - N) hqpos fun m n => ?_
  rw [← cf]; exact Int.natCast_nonneg _

end RamanujanPetersson.Hasse
