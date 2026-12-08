module

public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.Modular.ES.Basic
public import RamanujanPetersson.Modular.ES.PZ.Element

/-!
# Period polynomials of level `Γ₁(N)` and the terms of the trace formula

Definitions for Popa's level-`N` version (Popa, arXiv:1408.4998) of the Popa–Zagier proof of the
Eichler–Selberg trace formula (Popa–Zagier, *An elementary proof of the Eichler–Selberg trace
formula*, Crelle 2019, arXiv:1711.00327).

Integer matrices act from the right on families `Φ : (ZMod N)² → ℂ[X]`, by `x ↦ x · M` on the index
and by the weight-`(-w)` action on the values. The primitive vectors of `(ZMod N)²`
(`addOrderOf x = N`) are the bottom rows of `SL₂(ℤ)` mod `N`, so they index `Γ₁(N) \ SL₂(ℤ)`.

## Main definitions

* `PVec N`: the row vectors `(ZMod N)²`; `matN N M`: the matrix `M` reduced mod `N`;
  `rowAct N x M = x · M` (mod `N`).
* `polyActW w M`: the weight-`(-w)` right action `P ↦ ∑ pᵢ (aX + b)ⁱ (cX + d)^(w-i)` of
  `M = [[a, b], [c, d]]` on `ℂ[X]_{≤ w}`; `polyActW 10` is `RamanujanPetersson.polyAct`.
* `FunN N`: the families `Φ : PVec N → ℂ[X]`; `actN N w M`: the right action
  `(Φ|M)(y) = ∑_{x · M = y} Φ(x)|M` on them; `algActN N w`: its linear extension to `ℚ[M₂(ℤ)]`.
* `VN N w`: the families with values in `ℂ[X]_{≤ w}` that are supported on primitive vectors and
  even (`Φ(-x) = Φ(x)`); this is `V_w ⊗ ℂ[Γ₁(N)\PSL₂(ℤ)]`.
* `WN N w = {Φ ∈ VN : Φ|(1 + S) = 0, Φ|(1 + U + U²) = 0}`: the period polynomials of level `Γ₁(N)`,
  for even `w` the dual of the modular symbols `𝕄_w(Γ₁(N))`.
* `IndT N w = {Q ∈ VN : Q|T = Q}`; `CN N w = IndT|(S - 1)`: the coboundaries (the boundary, or
  Eisenstein, part), contained in `WN` for even `w`; `CNW N w`: `CN` as a submodule of `WN`.
* `VMod N w = WN / CN`; for even `w` it is isomorphic to `H¹_par(Γ₁(N), V_w) ≅ S_k ⊕ S̄_k` with
  `k = w + 2`.
* `restrictOp W f`: the restriction of `f` to `W` (`0` if `f` does not preserve `W`); `opV N w ξ`:
  the operator induced by `ξ` on `VMod` (`0` if `ξ` does not preserve `WN` and `CN`).
* `pzT n`: the Popa–Zagier element `T̃ₙ` (`RamanujanPetersson.pzElem`; `0` for `n = 0`);
  `pScal s = s·I`; `Dalg p w = p^(-w) [pI]`, which acts as the diamond operator `⟨p⟩`.
* `fixN N M = #{x primitive : x · M = ±x} / 2`: the number of fixed points of `M` on
  `Γ₁(N)\PSL₂(ℤ)`.
* `HNs N s t n`: the level-`N` Hurwitz class number, the sum over the reduced positive definite
  forms `[a, b, c]` of discriminant `t² - 4n` of
  `hurwitzWeight a b c · fixN N (s · formMat t a b c)`, where
  `formMat t a b c = [[(t-b)/2, -c], [a, (t+b)/2]]` has trace `t` and determinant `n`.
* `ellN N p n t = HNs N 1 t pⁿ - p · HNs N p (t/p) p^(n-2)`: Ihara's combination (the second term
  only when `p ∣ t` and `n ≥ 2`).
* `hypN`, `scalN`: the split hyperbolic and scalar class contributions;
  `epsN m = -∑_{|t| ≤ 2m} hurwitzExt (4m - t²)`: by property (C) of Popa–Zagier, the sum of the
  coefficients of a Popa–Zagier element of determinant `m`; `bdryTr`: the trace of `[sI] T_m^∞` on
  `IndT`; `nonEll`, `bdryCombo`: the non-elliptic parts of the traces of `[sI] T̃_m` and of
  `heckeSeq` on `VMod`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The weight-`(-w)` right action of `M = [[a, b], [c, d]]` on `ℂ[X]`:
`P ↦ ∑_{i ≤ w} pᵢ (aX + b)ⁱ (cX + d)^(w-i)`. -/
def polyActW (w : ℕ) (M : Mat2) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, C_mul,
      RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring

/-- Row vectors mod `N`. -/
abbrev PVec (N : ℕ) := Fin 2 → ZMod N

/-- An integer matrix reduced mod `N`. -/
def matN (N : ℕ) (M : Mat2) : Matrix (Fin 2) (Fin 2) (ZMod N) := M.map (Int.cast)

/-- `x · M` (mod `N`). -/
def rowAct (N : ℕ) (x : PVec N) (M : Mat2) : PVec N := Matrix.vecMul x (matN N M)

/-- Polynomial-valued families on `(ZMod N)²`. -/
abbrev FunN (N : ℕ) := PVec N → ℂ[X]

/-- The right action `(Φ|M)(y) = ∑_{x · M = y} Φ(x)|M`. -/
def actN (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : FunN N →ₗ[ℂ] FunN N where
  toFun Φ y := ∑ x with rowAct N x M = y, polyActW w M (Φ x)
  map_add' Φ Ψ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Φ := by ext1 y; simp [Finset.smul_sum]

/-- The action of `ξ ∈ ℚ[M₂(ℤ)]` on families: `∑_M ξ(M) • actN N w M`. -/
def algActN (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : FunN N →ₗ[ℂ] FunN N :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • actN N w M

/-- `V_w ⊗ ℂ[Γ₁(N)\PSL₂(ℤ)]`: the families with values of degree `≤ w` that are supported on the
primitive vectors (`addOrderOf v = N`) and even (`Φ (-v) = Φ v`). -/
def VN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) where
  carrier := {Φ | ∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧ (addOrderOf v ≠ N → Φ v = 0) ∧ Φ (-v) = Φ v}
  add_mem' {Φ Ψ} hΦ hΨ v :=
    ⟨add_mem (hΦ v).1 (hΨ v).1, fun h => by simp [(hΦ v).2.1 h, (hΨ v).2.1 h],
      by simp [(hΦ v).2.2, (hΨ v).2.2]⟩
  zero_mem' v := ⟨zero_mem _, fun _ => rfl, rfl⟩
  smul_mem' c {Φ} hΦ v :=
    ⟨Submodule.smul_mem _ c (hΦ v).1, fun h => by simp [(hΦ v).2.1 h], by simp [(hΦ v).2.2]⟩

/-- The level-`N` period polynomials `{Φ ∈ VN : Φ|(1 + S) = 0, Φ|(1 + U + U²) = 0}`. -/
def WN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS)) ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))

/-- `T`-invariant families `{Q ∈ VN : Q|T = Q}`. -/
def IndT (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (actN N w matT - LinearMap.id)

/-- The coboundaries `{Q|(S - 1) : Q ∈ IndT}` (the boundary / Eisenstein part of `WN`). -/
def CN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  (IndT N w).map (algActN N w (hk matS - 1))

/-- `CN` as a submodule of `WN`: the preimage of `CN` under the inclusion `WN ↪ FunN N`. -/
def CNW (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (WN N w) :=
  (CN N w).comap (WN N w).subtype

/-- The Hecke module `VMod = WN / CN`. -/
abbrev VMod (N : ℕ) [NeZero N] (w : ℕ) := WN N w ⧸ CNW N w

open Classical in
/-- The restriction of `f` to `W` (`0` if `f` does not preserve `W`). -/
def restrictOp {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N) : W →ₗ[ℂ] W :=
  if h : ∀ x ∈ W, f x ∈ W then f.restrict h else 0

open Classical in
/-- The operator induced by `ξ` on `VMod` (`0` if `ξ` does not preserve `WN` and `CN`). -/
def opV (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : VMod N w →ₗ[ℂ] VMod N w :=
  if h : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) then
    (CNW N w).mapQ (CNW N w) (restrictOp (WN N w) (algActN N w ξ)) h
  else 0

/-- The scalar matrix `s·I`. -/
def pScal (s : ℕ) : Mat2 := !![(s : ℤ), 0; 0, (s : ℤ)]

/-- `p^(-w) [pI]`, acting as the diamond operator `⟨p⟩`. -/
def Dalg (p w : ℕ) : HeckeAlg := ((p : ℚ) ^ w)⁻¹ • hk (pScal p)

/-- The Popa–Zagier element `T̃ₙ`: `pzElem n` for `n ≥ 1`, and `0` for `n = 0`. -/
def pzT (n : ℕ) : HeckeAlg := if h : 1 ≤ n then pzElem n h else 0

/-- `#{x ∈ (ZMod N)² primitive : x · M = ±x} / 2`: the number of fixed points of `M` on
`Γ₁(N)\PSL₂(ℤ)`. -/
def fixN (N : ℕ) [NeZero N] (M : Mat2) : ℕ :=
  #{v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} / 2

/-- The matrix `[[(t-b)/2, -c], [a, (t+b)/2]]` of the form `[a, b, c]` and trace `t`. -/
def formMat (t a b c : ℤ) : Mat2 := !![(t - b) / 2, -c; a, (t + b) / 2]

/-- `∑ hurwitzWeight a b c · fixN N (s · formMat t a b c)` over the reduced forms `[a, b, c]` with
`4ac - b² = 4n - t²`: the level-`N` Hurwitz class number twisted by `s` (`0` unless `t² < 4n`). -/
def HNs (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) : ℚ :=
  let D : ℤ := 4 * n - t ^ 2
  ∑ x ∈ Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D with
      IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D,
    hurwitzWeight x.1 x.2.1 x.2.2 * (fixN N ((s : ℤ) • formMat t x.1 x.2.1 x.2.2) : ℚ)

/-- Ihara's combination `HNs N 1 t pⁿ - p · HNs N p (t/p) p^(n-2)` (the second term only when
`p ∣ t` and `n ≥ 2`). -/
def ellN (N : ℕ) [NeZero N] (p n : ℕ) (t : ℤ) : ℚ :=
  HNs N 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then (p : ℚ) * HNs N p (t / p) (p ^ (n - 2)) else 0

/-- The split hyperbolic contribution: the sum over `d ∣ m` with `d² < m` of
`p_w(m/d + d, m) ∑_{0 ≤ b < m/d - d} fixN N (s · [[m/d, b], [0, d]])`, where `p_w = symTrace w`. -/
def hypN (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors with d * d < m, (symTrace w ((m / d + d : ℕ) : ℤ) m : ℂ) *
    ∑ b ∈ Finset.range (m / d - d),
      (fixN N ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)]) : ℂ)

/-- The scalar contribution: `p_w(2e, m) / 6 · fixN N (s e · I)` if `m = e²`, and `0` if `m` is not
a square (`p_w = symTrace w`). -/
def scalN (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  if IsSquare m then
    (symTrace w (2 * Nat.sqrt m : ℕ) m : ℂ) / 6 * (fixN N (((s * Nat.sqrt m : ℕ) : ℤ) • 1) : ℂ)
  else 0

/-- `-∑_{|t| ≤ 2m} hurwitzExt (4m - t²)`: by property (C) of Popa–Zagier, the sum of the
coefficients of a Popa–Zagier element of determinant `m`. -/
def epsN (m : ℕ) : ℚ := -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), hurwitzExt (4 * m - t ^ 2)

/-- The trace of `[sI] T_m^∞` on the `T`-invariant families `IndT`. -/
def bdryTr (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) (algActN N w (hk (pScal s) * heckeInfty m)))

/-- `s^w (hypN + scalN) - bdryTr`, plus `σ₁(m) - epsN m` when `w = 0`: the non-elliptic part of the
trace of `[sI] T̃_m` on `VMod`. -/
def nonEll (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  (s : ℂ) ^ w * (hypN N w s m + scalN N w s m) - bdryTr N w s m +
    if w = 0 then (ArithmeticFunction.sigma 1 m : ℂ) - (epsN m : ℂ) else 0

/-- `nonEll N w 1 pⁿ - p · nonEll N w p p^(n-2)` (second term only for `n ≥ 2`): the non-elliptic
part of the trace of `heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p (w + 2) n` on `VMod`. -/
def bdryCombo (N : ℕ) [NeZero N] (w p n : ℕ) : ℂ :=
  nonEll N w 1 (p ^ n) - if 2 ≤ n then (p : ℂ) * nonEll N w p (p ^ (n - 2)) else 0

end RamanujanPeterssonGeneral
