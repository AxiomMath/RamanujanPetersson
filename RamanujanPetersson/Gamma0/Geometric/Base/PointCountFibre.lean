module

public import RamanujanPetersson.Gamma0.Geometric.Base.PointCountBasic

/-!
# `U_g(F_{p^n})` as field-valued points

The points `t ∈ BPoint g n` are the `F_{p^n}`-valued points of `U_g` over `F_p`. Those lying over a
closed point `y` correspond to the `F_p`-embeddings `κ(y) → F_{p^n}`, so there are `deg y` of them
if `deg y ∣ n` and none otherwise.

## Main definitions

* `bPointToFVP`: `t ∈ BPoint g n` as an `F_{p^n}`-valued point of `U_g`.
* `bPointFibreEquiv`: the points over `y` as the `F_p`-embeddings `κ(y) → F_{p^n}`.

## Main results

* `bPointToFVP_bijective`: `BPoint g n` is in bijection with the `F_{p^n}`-valued points.
* `natCard_bPoint_fibre`: the number of points over `y` is `deg y` if `deg y ∣ n`, else `0`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}

/-- `t ∈ U(F_{p^n})` as a field-valued point of `U` over `F_p`. -/
def bPointToFVP {n : ℕ} (t : BPoint g n) :
    fieldValuedPoints (baseHom g) (GaloisField p n) :=
  ⟨Spec.map (CommRingCat.ofHom (baseEval t)), by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext_zmod _ _)⟩

/-- `bPointToFVP` is a bijection from `BPoint g n` onto the `F_{p^n}`-valued points of `U_g` over
`F_p`. -/
theorem bPointToFVP_bijective {n : ℕ} : Function.Bijective (bPointToFVP (g := g) (n := n)) := by
  constructor
  · intro t t' h
    have h := congrArg Subtype.val h
    simp only [bPointToFVP] at h
    exact baseEval_injective (congrArg (fun a => a.hom) (Spec.map_injective h))
  · rintro ⟨g, hg⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    obtain ⟨t, ht⟩ := baseEval_surjective φ.hom
    refine ⟨t, ?_⟩
    apply Subtype.ext
    simp only [bPointToFVP]
    congr 1
    exact CommRingCat.hom_ext ht

/-- The point of `U_g` underlying the field-valued point `bPointToFVP t` is `basePt t`. -/
theorem bPointToFVP_fst {n : ℕ} (t : BPoint g n) :
    (fieldValuedPointsEquiv (baseHom g) (GaloisField p n) (bPointToFVP t)).1 = basePt t := by
  change (Scheme.SpecToEquivOfField _ _ (Spec.map (CommRingCat.ofHom (baseEval t)))).1 = _
  rw [Scheme.SpecToEquivOfField_apply_fst]
  apply PrimeSpectrum.ext
  change Ideal.comap (baseEval t) (IsLocalRing.maximalIdeal (GaloisField p n)) = RingHom.ker _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- The fibre of `t ↦ baseClosed t` over `y` is the set of `F_p`-embeddings `κ(y) → F_{p^n}`. -/
def bPointFibreEquiv (n : ℕ) (y : closedPoints (base g)) :
    {t : BPoint g n // baseClosed t = y} ≃
      residueEmbeddings (baseHom g) (GaloisField p n) y.1 :=
  let e : BPoint g n ≃ Σ x : base g, residueEmbeddings (baseHom g) (GaloisField p n) x :=
    (Equiv.ofBijective _ bPointToFVP_bijective).trans
      (fieldValuedPointsEquiv (baseHom g) (GaloisField p n))
  have he : ∀ t, (e t).1 = basePt t := fun t => bPointToFVP_fst t
  let fib : ∀ (z : base g) (c : Σ x : base g, residueEmbeddings (baseHom g) (GaloisField p n) x)
      (_ : c.1 = z), residueEmbeddings (baseHom g) (GaloisField p n) z :=
    fun z c hc => hc ▸ c.2
  have L1 : ∀ z c hc, (⟨z, fib z c hc⟩ :
      Σ x : base g, residueEmbeddings (baseHom g) (GaloisField p n) x) = c := by
    rintro z ⟨x, r⟩ rfl
    rfl
  have L2 : ∀ z c hc r, c = ⟨z, r⟩ → fib z c hc = r := by
    rintro z ⟨x, r'⟩ hc r h
    cases h
    rfl
  { toFun := fun t => fib y.1 (e t.1) ((he t.1).trans (congrArg Subtype.val t.2))
    invFun := fun r => ⟨e.symm ⟨y.1, r⟩, by
      apply Subtype.ext
      show basePt _ = y.1
      rw [← he, e.apply_symm_apply]⟩
    left_inv := fun t => by
      apply Subtype.ext
      show e.symm ⟨y.1, _⟩ = t.1
      rw [Equiv.symm_apply_eq, L1]
    right_inv := fun r => by
      exact L2 _ _ _ _ (e.apply_symm_apply _) }

/-- For `n ≥ 1`, the number of `t ∈ BPoint g n` lying over the closed point `y` is the residue
degree `deg y` if `deg y ∣ n`, and `0` otherwise. -/
theorem natCard_bPoint_fibre {n : ℕ} (hn : 1 ≤ n) (y : closedPoints (base g)) :
    Nat.card {t : BPoint g n // baseClosed t = y} =
      if residueDegree (baseHom g) y.1 ∣ n then residueDegree (baseHom g) y.1 else 0 := by
  rw [Nat.card_congr (bPointFibreEquiv n y), natCard_residueEmbeddings,
    GaloisField.finrank p (by omega)]


end RamanujanPeterssonGeneral
