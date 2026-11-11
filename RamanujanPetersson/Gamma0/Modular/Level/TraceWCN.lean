module

public import RamanujanPetersson.Gamma0.Modular.Level.TraceWKer

/-!
# The trace on `CN`

Let `ξ` be supported on a determinant `m ≥ 1` prime to `N`, with property (A), and let `s` be prime
to `N`. The map `Q ↦ Q|(S - 1)` sends `IndT` onto `CN` and intertwines `[sI] T_m^∞` on `IndT` with
`[sI] ξ` on `CN`; its kernel is zero for `w > 0`, and is the line of the constant family
`uPrim_trw N` for `w = 0`, on which `T_m^∞` acts by `σ₁(m)`. Hence
`tr([sI] ξ | CN) = bdryTr N w s m - [w = 0] σ₁(m)`.

## Main results

* `algActN_heckeInfty_uPrim_trw`: in weight `0`, `T_m^∞` acts on `uPrim_trw N` by `σ₁(m)`.
* `trace_CN_eq_trw`: `tr([sI] ξ | CN) = bdryTr N w s m - [w = 0] σ₁(m)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

section

variable (N : ℕ) [NeZero N]

/-- For `m` prime to `N`, in weight `0`, `T_m^∞` acts on `uPrim_trw N` as multiplication by
`σ₁(m)`. -/
theorem algActN_heckeInfty_uPrim_trw (m : ℕ) (hm : m.Coprime N) :
    algActN N 0 (heckeInfty m) (uPrim_trw N) = ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • uPrim_trw N := by
  unfold heckeInfty
  rw [algActN_finset_sum_trw, LinearMap.sum_apply]
  have : ∀ a ∈ m.divisors, (algActN N 0 (∑ b ∈ Finset.range (m / a),
      hk !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)])) (uPrim_trw N) = ((m / a : ℕ) : ℂ) • uPrim_trw N := by
    intro a ha
    rw [algActN_finset_sum_trw, LinearMap.sum_apply]
    have hdvd : a ∣ m := (Nat.mem_divisors.1 ha).1
    have hu : ∀ b ∈ Finset.range (m / a),
        (algActN N 0 (hk !![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)])) (uPrim_trw N) = uPrim_trw N := by
      intro b _
      rw [algActN_hk]
      refine actN_uPrim_trw N ?_
      have : (!![(a : ℤ), b; 0, ((m / a : ℕ) : ℤ)] : Mat2).det = m := by
        rw [Matrix.det_fin_two_of]
        have : (a : ℤ) * ((m / a : ℕ) : ℤ) = m := by exact_mod_cast Nat.mul_div_cancel' hdvd
        linarith
      rw [this]
      simpa using (ZMod.isUnit_iff_coprime m N).2 hm
    rw [Finset.sum_congr rfl hu, Finset.sum_const, Finset.card_range]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul]
  congr 1
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d)]
  push_cast
  rfl

/-- For `m` and `s` prime to `N`, in weight `0`, `[sI] T_m^∞` acts on `uPrim_trw N` as
multiplication by `σ₁(m)`. -/
theorem algActN_scalInfty_uPrim_trw (m : ℕ) (hm : m.Coprime N) (s : ℕ) (hs : s.Coprime N) :
    algActN N 0 (hk (pScal s) * heckeInfty m) (uPrim_trw N) =
      ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • uPrim_trw N := by
  rw [algActN_scal_mul_trw N 0 s _ _ (uPrim_mem_VN_trw N 0)]
  have : actN N 0 (pScal s) (uPrim_trw N) = uPrim_trw N := by
    refine actN_uPrim_trw N ?_
    have hdet : (pScal s).det = (s : ℤ) * s := by simp [pScal, Matrix.det_fin_two]
    rw [hdet]
    have hu := (ZMod.isUnit_iff_coprime s N).2 hs
    simpa using hu.mul hu
  rw [this, algActN_heckeInfty_uPrim_trw N m hm]

variable (w : ℕ)

/-- `IndT ≤ VN`. -/
theorem IndT_le_VN_trw : IndT N w ≤ VN N w := fun _ h => h.1

/-- For `w` even, `ξ` supported on a determinant `m ≥ 1` prime to `N` with property (A), and `s`
prime to `N`: `tr([sI] ξ | CN) = bdryTr N w s m - [w = 0] σ₁(m)`. -/
theorem trace_CN_eq_trw (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N) (s : ℕ)
    (hs : s.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    LinearMap.trace ℂ (CN N w) (restrictOp (CN N w) (algActN N w (hk (pScal s) * ξ))) =
      bdryTr N w s m - if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
  haveI := finiteDimensional_VN_trw N w
  haveI : FiniteDimensional ℂ (IndT N w) := Submodule.finiteDimensional_of_le (IndT_le_VN_trw N w)
  set f := algActN N w (hk (pScal s) * ξ) with hf
  have hCN : ∀ x ∈ CN N w, f x ∈ CN N w := scal_mem_CN_trw N w hw m hm1 hm s hs ξ hS hA
  have hInd : ∀ x ∈ IndT N w, algActN N w (hk (pScal s) * heckeInfty m) x ∈ IndT N w :=
    scalInfty_mem_IndT_trw N w hw m hm1 hm s hs
  rw [restrictOp_eq_trw _ f hCN]
  unfold bdryTr
  rw [restrictOp_eq_trw _ _ hInd]
  set g := (algActN N w (hk (pScal s) * heckeInfty m)).restrict hInd with hg
  let ψ : IndT N w →ₗ[ℂ] CN N w := (algActN N w (hk matS - 1)).restrict (p := IndT N w)
    (q := CN N w) (fun x hx => Submodule.mem_map_of_mem hx)
  have hψ : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcomm : ∀ x, ψ (g x) = (f.restrict hCN) (ψ x) := by
    intro x
    apply Subtype.ext
    exact intertwine_trw N w hw m s ξ hA x.1 x.2
  have key := trace_eq_ker_add_trw ψ hψ g (f.restrict hCN) hcomm
  have kt : ∀ hkk : (∀ x ∈ LinearMap.ker ψ, g x ∈ LinearMap.ker ψ),
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict hkk) =
        if w = 0 then ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) else 0 := by
    intro hkk
    have hker : ∀ x : LinearMap.ker ψ, algActN N w (hk matS - 1) x.1.1 = 0 := by
      intro x
      have := x.2
      rw [LinearMap.mem_ker] at this
      exact congrArg Subtype.val this
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl]
      let u' : LinearMap.ker ψ := ⟨⟨uPrim_trw N, uPrim_mem_IndT_trw N⟩, by
        rw [LinearMap.mem_ker]; exact Subtype.ext (uPrim_phi_trw N)⟩
      have hne : u' ≠ 0 := by
        intro h
        exact uPrim_ne_zero_trw N (congrArg (fun x : LinearMap.ker ψ => x.1.1) h)
      have hmul : ∀ v : LinearMap.ker ψ, ∃ c : ℂ, c • u' = v := by
        intro v
        obtain ⟨c, hc⟩ := IndT_ker_zero_const_trw N v.1.1 v.1.2 (hker v)
        exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
      have hfin : Module.finrank ℂ (LinearMap.ker ψ) = 1 :=
        (finrank_eq_one_iff_of_nonzero' u' hne).2 hmul
      have hgu : g.restrict hkk u' = ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • u' := by
        apply Subtype.ext; apply Subtype.ext
        exact algActN_scalInfty_uPrim_trw N m hm s hs
      have hop : g.restrict hkk =
          ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) • (LinearMap.id : LinearMap.ker ψ →ₗ[ℂ] _) := by
        refine LinearMap.ext fun v => ?_
        obtain ⟨c, rfl⟩ := hmul v
        rw [map_smul, hgu]
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        exact smul_comm _ _ _
      rw [hop, map_smul, LinearMap.trace_id, hfin]
      simp
    · rw [ite_eq_right hw0]
      have hw' : 0 < w := Nat.pos_of_ne_zero hw0
      haveI : Subsingleton (LinearMap.ker ψ) := ⟨fun a b => by
        have ha := IndT_ker_zero_trw N w hw hw' a.1.1 a.1.2 (hker a)
        have hb := IndT_ker_zero_trw N w hw hw' b.1.1 b.1.2 (hker b)
        exact Subtype.ext (Subtype.ext (ha.trans hb.symm))⟩
      exact trace_of_subsingleton_trw _
  rw [key, kt]
  ring

end

end RamanujanPeterssonGeneral
