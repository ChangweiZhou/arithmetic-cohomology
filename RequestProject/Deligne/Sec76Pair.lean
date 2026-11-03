import RequestProject.Deligne.RRSerre
import RequestProject.Deligne.Var2Structure

/-!
# (7.6) on the pairing side in `C.pr` form, and the compatibility statements (worker G, S76a)

On a `P1Cover` (connected base), `ω = L_w`, with the pairing side of (7.5.1) taken as
`M(L_t) = ⟨L_t, L_t ⊗ ω^{-1}⟩ = C.pr t (t w⁻¹)` (the target of `var2Pr`/`var2Trace`):

* `prBiadd2`: second-slot biadditivity (`prComm`, `canonBiadd`, `prComm`).
* **`mPrMul a b`**: (7.6.1) on the pairing side, for **all** chart-trivial `L_a`, `L_b`:
  `M(L_a L_b) ≃ M(L_a) ⊗ M(L_b) ⊗ (⟨L_a, L_b⟩ ⊗ ⟨L_b, L_a⟩)`. Its cross factor is literally the
  cross factor of D4f-1's determinant-side `mDetMul`. (The translation prints a single
  `⟨L, N⟩` in (7.6.1); since `M(L)` is a square, both sides carry `⟨L,N⟩ ⊗ ⟨N,L⟩ ≅ ⟨L,N⟩^{⊗2}`.)
  This supersedes D4f-1's `mPairMul`, which needed `L = 𝒪(D)`, `N = 𝒪(E)`.
* **`mPrDual t`**: (7.6.2) on the pairing side, for **all** `L_t`: `M(ω L^{-1}) ≃ M(L)`
  (`prComm`, `prInvTriv`, `prPairTriv`).
* `Resp761`, `Resp762`: Deligne's "(7.5.1) respects (7.6.1)/(7.6.2)", up to sign, as **statements**
  (`Prop`s), comparing `var2Pr` with `mDetMul`/`mDetDual` and `mPrMul`/`mPrDual`. **Not proved.**
  `var2Pr` takes its Serre duality isomorphisms as independent inputs. Rescaling one of them by a
  unit `c` should rescale one side of the square and not the other (informal; not formalized). So
  these statements need a compatibility hypothesis on the inputs, e.g. that `serreOfTrace` is
  multiplicative or involutive. The branch does not prove such a hypothesis.
* `s76_equiv_eq_unit`, `resp761_unit`, `resp762_unit`: the squares commute up to **some** unit
  (true of any two isomorphisms of lines). So the open content is exactly `ε² = 1`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR.P1C

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- Second-slot biadditivity `⟨L_x, L_y ⊗ L_z⟩ ≃ ⟨L_x, L_y⟩ ⊗ ⟨L_x, L_z⟩`: symmetry,
`canonBiadd y z x`, symmetry. -/
def prBiadd2 (x y z : C.A01ˣ) : C.pr x (y * z) ≃ₗ[R] C.pr x y ⊗[R] C.pr x z :=
  (C.prComm x (y * z)).trans <| (C.canonBiadd y z x).trans <|
    TensorProduct.congr (C.prComm y x) (C.prComm z x)

variable {w : C.A01ˣ}

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma s76_eq1 (a b : C.A01ˣ) : a * b * w⁻¹ = a * w⁻¹ * b := by ac_rfl

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma s76_eq2 (a b : C.A01ˣ) : a * b * w⁻¹ = b * w⁻¹ * a := by ac_rfl

/-- **(7.6.1), pairing side, in `C.pr` form, for all `L_a`, `L_b`**: with `M(L) = ⟨L, L ⊗ ω^{-1}⟩`,
`M(L_a ⊗ L_b) ≃ M(L_a) ⊗ M(L_b) ⊗ (⟨L_a, L_b⟩ ⊗ ⟨L_b, L_a⟩)` (`canonBiadd` in both slots). -/
def mPrMul (a b : C.A01ˣ) :
    C.pr (a * b) (a * b * w⁻¹) ≃ₗ[R]
      (C.pr a (a * w⁻¹) ⊗[R] C.pr b (b * w⁻¹)) ⊗[R] (C.pr a b ⊗[R] C.pr b a) :=
  (C.canonBiadd a b (a * b * w⁻¹)).trans <|
    (TensorProduct.congr ((C.prOfEq rfl (s76_eq1 C a b)).trans (prBiadd2 C a (a * w⁻¹) b))
      ((C.prOfEq rfl (s76_eq2 C a b)).trans (prBiadd2 C b (b * w⁻¹) a))).trans
    (TensorProduct.tensorTensorTensorComm R _ _ _ _)

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma s76_eq3 (t : C.A01ˣ) : w * t⁻¹ * w⁻¹ = t⁻¹ := by
  rw [mul_comm w, mul_assoc, mul_inv_cancel, mul_one]

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma s76_eq4 (t : C.A01ˣ) : w * t⁻¹ * (t * w⁻¹) = 1 := by
  rw [mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]

/-- **(7.6.2), pairing side, in `C.pr` form, for all `L_t`**: `M(L^{-1} ⊗ ω) ≃ M(L)`, i.e.
`⟨ωL^{-1}, L^{-1}⟩ ≃ ⟨L^{-1}, ωL^{-1}⟩ ≃ ⟨L, ωL^{-1}⟩^∨ ≃ ⟨L, Lω^{-1}⟩` (symmetry, then
`canonBiadd` at `t · t⁻¹ = 1` in the first slot and at `(wt⁻¹)(tw⁻¹) = 1` in the second). -/
def mPrDual (t : C.A01ˣ) : C.pr (w * t⁻¹) (w * t⁻¹ * w⁻¹) ≃ₗ[R] C.pr t (t * w⁻¹) :=
  haveI := cbun_lam_tensor_invertible (C.L 1) (C.L t)
  (C.prOfEq rfl (s76_eq3 C t)).trans <| (C.prComm (w * t⁻¹) t⁻¹).trans <|
    (Module.Invertible.linearEquivDual
      ((TensorProduct.comm R _ _).trans (C.prInvTriv t (w * t⁻¹)))).trans
    (Module.Invertible.linearEquivDual
      ((TensorProduct.comm R _ _).trans (prPairTriv C t (w * t⁻¹) (t * w⁻¹) (s76_eq4 C t)))).symm

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
/-- **Up to a unit, every two isomorphisms of lines agree**: for `X` invertible and
`f g : X ≃ Y`, `f = u · g` for some `u ∈ Rˣ`. So a compatibility "up to sign" has content only in
`u² = 1`. -/
theorem s76_equiv_eq_unit {X Y : Type u} [AddCommGroup X] [Module R X] [Module.Invertible R X]
    [AddCommMonoid Y] [Module R Y] (f g : X ≃ₗ[R] Y) :
    ∃ u : Rˣ, f = g.trans (LinearEquiv.smulOfUnit u) := by
  obtain ⟨e, he⟩ := exists_smul_of_invertible (g.symm.toLinearMap ∘ₗ f.toLinearMap)
  obtain ⟨e', he'⟩ := exists_smul_of_invertible (f.symm.toLinearMap ∘ₗ g.toLinearMap)
  have hf : ∀ x, f x = e • g x := fun x => by
    have := congrArg g (he x)
    simpa using this
  have hee : e * e' = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := X) fun x => ?_
    have h1 : f.symm (f x) = x := f.symm_apply_apply x
    rw [hf, LinearEquiv.map_smul] at h1
    have h2 := he' x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
    rw [h2, smul_smul] at h1
    rw [h1, one_smul]
  exact ⟨⟨e, e', hee, by rw [mul_comm]; exact hee⟩, LinearEquiv.ext fun x => by
    rw [hf]; rfl⟩

/-- **Deligne: "(7.5.1) respects (7.6.1)", up to sign**, as a statement on a `P1Cover`
(`ω = L_w`). The Serre duality inputs `sA`, `sB`, `sAB`, `sO` of `var2Pr` are independent
hypotheses, so this is **not** provable for arbitrary inputs; it is the target statement. -/
def Resp761 (a b : C.A01ˣ) (sA : (C.L (w * a⁻¹)).lam ≃ₗ[R] (C.L a).lam)
    (sB : (C.L (w * b⁻¹)).lam ≃ₗ[R] (C.L b).lam)
    (sAB : (C.L (w * (a * b)⁻¹)).lam ≃ₗ[R] (C.L (a * b)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) : Prop :=
  ∃ ε : Rˣ, ε ^ 2 = 1 ∧
    (var2Pr C sAB sO).trans (mPrMul C a b) =
      ((mDetMul (C.L 1) (C.L a) (C.L b) (C.L (a * b)) (C.L (b * a))
          (C.lamOfEq (mul_comm a b))).trans
        (TensorProduct.congr (TensorProduct.congr (var2Pr C sA sO) (var2Pr C sB sO))
          (LinearEquiv.refl R _))).trans (LinearEquiv.smulOfUnit ε)

/-- **Deligne: "(7.5.1) respects (7.6.2)", up to sign**, as a statement on a `P1Cover`:
`sL` is Serre duality for `L = L_t`, `sD` for `ω ⊗ L^{-1} = L_{wt⁻¹}`. Not provable for
independent inputs; the target statement. -/
def Resp762 (t : C.A01ˣ) (sL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam)
    (sD : (C.L (w * (w * t⁻¹)⁻¹)).lam ≃ₗ[R] (C.L (w * t⁻¹)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) : Prop :=
  ∃ ε : Rˣ, ε ^ 2 = 1 ∧
    (var2Pr C sD sO).trans (mPrDual C t) =
      ((mDetDual (C.L 1) (C.L t) (C.L (w * t⁻¹)) sL).trans (var2Pr C sL sO)).trans
        (LinearEquiv.smulOfUnit ε)

/-- The content of `Resp762` is only `ε² = 1`: up to **some** unit, the square commutes. -/
theorem resp762_unit (t : C.A01ˣ) (sL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam)
    (sD : (C.L (w * (w * t⁻¹)⁻¹)).lam ≃ₗ[R] (C.L (w * t⁻¹)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) :
    ∃ ε : Rˣ, (var2Pr C sD sO).trans (mPrDual C t) =
      ((mDetDual (C.L 1) (C.L t) (C.L (w * t⁻¹)) sL).trans (var2Pr C sL sO)).trans
        (LinearEquiv.smulOfUnit ε) :=
  haveI := invertible_hom (R := R) (C.L 1).lam (C.L (w * t⁻¹)).lam
  haveI : Module.Invertible R (mDet (C.L 1) (C.L (w * t⁻¹))) :=
    Module.Invertible.instTensorProduct (R := R) (M := (C.L 1).lam →ₗ[R] (C.L (w * t⁻¹)).lam)
      (N := (C.L 1).lam →ₗ[R] (C.L (w * t⁻¹)).lam)
  s76_equiv_eq_unit (X := mDet (C.L 1) (C.L (w * t⁻¹))) _ _

/-- The content of `Resp761` is only `ε² = 1`: up to **some** unit, the square commutes. -/
theorem resp761_unit (a b : C.A01ˣ) (sA : (C.L (w * a⁻¹)).lam ≃ₗ[R] (C.L a).lam)
    (sB : (C.L (w * b⁻¹)).lam ≃ₗ[R] (C.L b).lam)
    (sAB : (C.L (w * (a * b)⁻¹)).lam ≃ₗ[R] (C.L (a * b)).lam)
    (sO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) :
    ∃ ε : Rˣ, (var2Pr C sAB sO).trans (mPrMul C a b) =
      ((mDetMul (C.L 1) (C.L a) (C.L b) (C.L (a * b)) (C.L (b * a))
          (C.lamOfEq (mul_comm a b))).trans
        (TensorProduct.congr (TensorProduct.congr (var2Pr C sA sO) (var2Pr C sB sO))
          (LinearEquiv.refl R _))).trans (LinearEquiv.smulOfUnit ε) :=
  haveI := invertible_hom (R := R) (C.L 1).lam (C.L (a * b)).lam
  haveI : Module.Invertible R (mDet (C.L 1) (C.L (a * b))) :=
    Module.Invertible.instTensorProduct (R := R) (M := (C.L 1).lam →ₗ[R] (C.L (a * b)).lam)
      (N := (C.L 1).lam →ₗ[R] (C.L (a * b)).lam)
  s76_equiv_eq_unit (X := mDet (C.L 1) (C.L (a * b))) _ _

end ArithCoh.Deligne.RR.P1C
