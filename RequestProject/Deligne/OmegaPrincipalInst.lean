import RequestProject.Deligne.OmegaPrincipal
import RequestProject.Deligne.MonogenicOmega
import RequestProject.Deligne.RRSelf
import RequestProject.Deligne.MonogenicWeierstrass
import RequestProject.Deligne.MonogenicHyperelliptic


/-!
# Principal trace duals of the instances; the earlier `OmegaData` are `ofPrincipal` (worker I)

* `OmegaData.ext_of`: `OmegaData` is determined by `w`, `Θ`, `c₀`, `c₁`.
* **Monogenic covers** (`MonoData.prin w hw`): generators Euler's functionals `ℓ₀`, `ℓ₁`
  (`= Tr(·/∂F₀)`, `Tr(·/∂F₁)` by MG3), principal by Euler's dual basis (`delta_bijective`), ratio
  `w = x^{mn−2}`. **`ofPrincipal_prin`**: `ofPrincipal (D.prin w hw) = D.omega w hw`, so MG1's
  `omega` is an instance of the general constructor.
* **`ℙ¹_R`** (`selfPrin`): `η₀ = η₁ = id`, `w = x⁻²`; **`ofPrincipal_selfPrin`**:
  `ofPrincipal (selfPrin R) = selfOmega R` (RR7).
* **Weierstrass** (`wPrin`, `ofPrincipal_wPrin = wOmega`, MG2) and **hyperelliptic of every genus**
  (`hypPrin`, `ofPrincipal_hypPrin = hypOmega`, MG6).

All hypotheses of `PrincipalTraceDual` are **proved** for these covers.
-/

noncomputable section
open Polynomial LaurentPolynomial Matrix
universe u

namespace ArithCoh.Deligne.RR.P1C

variable {R : Type u} [CommRing R]

/-- `OmegaData` is determined by `w`, `Θ`, `c₀`, `c₁` (the other fields are propositions). -/
theorem OmegaData.ext_of {C : P1Cover R} {Ω Ω' : OmegaData C} (hw : Ω.w = Ω'.w) (hΘ : Ω.Θ = Ω'.Θ)
    (h0 : Ω.c0 = Ω'.c0) (h1 : Ω.c1 = Ω'.c1) : Ω = Ω' := by
  cases Ω; cases Ω'; cases hw; cases hΘ; cases h0; cases h1; rfl

end ArithCoh.Deligne.RR.P1C

namespace ArithCoh.Deligne.Mgc.MonoData

open RR.P1C RR.P1C.OP

variable {R : Type u} [CommRing R] (D : MonoData R)

theorem fr_e0 (i : Fin (D.n + 1)) : fr D.cover.e0 i = AdjoinRoot.root D.F0 ^ (i : ℕ) := by
  change (pb D.hF0 D.hd0).equivFun.symm (Pi.single i 1) = _
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (by simp), Pi.single_eq_same, one_smul, pb_apply]

theorem fr_e1 (i : Fin (D.n + 1)) : fr D.cover.e1 i = AdjoinRoot.root D.F1 ^ (i : ℕ) := by
  change (pb D.hF1 D.hd1).equivFun.symm (Pi.single i 1) = _
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (by simp), Pi.single_eq_same, one_smul, pb_apply]

theorem lin_ell0 : (ell D.hF0 D.hd0).restrictScalars R ∈ trD (R := R) D.cover.x0 :=
  fun a => ell_of_mul D.hF0 D.hd0 X a

theorem lin_ell1 : (ell D.hF1 D.hd1).restrictScalars R ∈ trD (R := R) D.cover.y1 :=
  fun a => ell_of_mul D.hF1 D.hd1 X a

theorem cdual_ell0 (a : D.cover.A0) :
    cdual D.cover.e0 ((ell D.hF0 D.hd0).restrictScalars R) a = delta D.hF0 D.hd0 a := by
  funext i; simp only [cdual, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    fr_e0, LinearMap.restrictScalars_apply, delta_apply]; rfl

theorem cdual_ell1 (c : D.cover.A1) :
    cdual D.cover.e1 ((ell D.hF1 D.hd1).restrictScalars R) c = delta D.hF1 D.hd1 c := by
  funext i; simp only [cdual, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    fr_e1, LinearMap.restrictScalars_apply, delta_apply]; rfl

/-- `loc0` of Euler's functional `ℓ₀` is `Θ = Tr(·/∂F₀)` (`theta`). -/
theorem loc0_ell0 : loc0 D.cover ((ell D.hF0 D.hd0).restrictScalars R) = D.theta :=
  (loc0_unique (C := D.cover) (η := (ell D.hF0 D.hd0).restrictScalars R) D.theta
    D.theta_x_mul fun a => D.theta_rho0 a).symm

/-- **The trace dual of a monogenic cover is principal**: generators Euler's functionals
`ℓ₀ = Tr(·/∂F₀)`, `ℓ₁ = Tr(·/∂F₁)` (MG3), perfect by Euler's dual basis (`delta_bijective`);
ratio `w = x^{mn−2}`. -/
def prin (w : D.A01ˣ)
    (hw : (w : D.A01) = AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n))) :
    PrincipalTraceDual D.cover where
  η0 := (ell D.hF0 D.hd0).restrictScalars R
  lin0 := D.lin_ell0
  prin0 := (principal_iff D.cover.he0 _ D.lin_ell0).mpr
    ((congrArg Function.Bijective (funext D.cdual_ell0)).mpr (delta_bijective D.hF0 D.hd0))
  η1 := (ell D.hF1 D.hd1).restrictScalars R
  lin1 := D.lin_ell1
  prin1 := (principal_iff D.cover.he1 _ D.lin_ell1).mpr
    ((congrArg Function.Bijective (funext D.cdual_ell1)).mpr (delta_bijective D.hF1 D.hd1))
  w := w
  ratio c := by
    rw [loc0_ell0]
    change D.theta (↑w * D.rho1 c) = _
    rw [hw, theta_rho1]
    congr 2; ring

/-- **MG1's `omega` is an instance of `ofPrincipal`.** -/
theorem ofPrincipal_prin (w : D.A01ˣ)
    (hw : (w : D.A01) = AdjoinRoot.of (ovP D.F1) (T (2 - (D.m : ℤ) * D.n))) :
    OmegaData.ofPrincipal (D.prin w hw) = D.omega w hw :=
  OmegaData.ext_of rfl D.loc0_ell0
    (congrArg LinearEquiv.symm (LinearEquiv.ext D.cdual_ell0))
    (congrArg LinearEquiv.symm (LinearEquiv.ext D.cdual_ell1))

end ArithCoh.Deligne.Mgc.MonoData

namespace ArithCoh.Deligne.RR.P1C

open OP

variable (R : Type u) [CommRing R]

theorem self_fr0 : fr (P1Cover.self : P1Cover R).e0 (0 : Fin 1) = 1 := by
  simp [P1Cover.self, fr]

theorem self_fr1 : fr (P1Cover.self : P1Cover R).e1 (0 : Fin 1) = 1 := by
  simp [P1Cover.self, fr]

theorem self_cdual0 (a : R[X]) :
    cdual (P1Cover.self : P1Cover R).e0 LinearMap.id a =
      (LinearEquiv.funUnique (Fin 1) R R[X]).symm a := by
  funext (i : Fin 1); rw [Subsingleton.elim i 0]
  simp [cdual, self_fr0]; rfl

theorem self_cdual1 (a : R[X]) :
    cdual (P1Cover.self : P1Cover R).e1 LinearMap.id a =
      (LinearEquiv.funUnique (Fin 1) R R[X]).symm a := by
  funext (i : Fin 1); rw [Subsingleton.elim i 0]
  simp [cdual, self_fr1]; rfl

theorem self_loc0 : loc0 (P1Cover.self : P1Cover R) LinearMap.id = LinearMap.id :=
  (loc0_unique (C := P1Cover.self) (η := LinearMap.id) LinearMap.id
    (fun a => by simp [P1Cover.self, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X])
    (fun a => by simp [P1Cover.self, Polynomial.toLaurentAlg_apply])).symm

/-- **The trace dual of `ℙ¹_R` over itself is principal**: `η₀ = η₁ = id`, ratio
`w = x⁻² = sθ²` (`dy = x⁻² dx` up to sign). -/
def selfPrin : PrincipalTraceDual (P1Cover.self : P1Cover R) where
  η0 := LinearMap.id
  lin0 a := rfl
  prin0 := (principal_iff (P1Cover.self : P1Cover R).he0 _ (fun a => rfl)).mpr
    ((congrArg Function.Bijective (funext (self_cdual0 R))).mpr (LinearEquiv.bijective _))
  η1 := LinearMap.id
  lin1 a := rfl
  prin1 := (principal_iff (P1Cover.self : P1Cover R).he1 _ (fun a => rfl)).mpr
    ((congrArg Function.Bijective (funext (self_cdual1 R))).mpr (LinearEquiv.bijective _))
  w := P1Cover.sθ R * P1Cover.sθ R
  ratio c := by
    rw [self_loc0]
    change P1Cover.uL (P1Cover.sθ R * P1Cover.sθ R) * invert (toLaurent c) =
      T (-2) * invert (toLaurent c)
    rw [P1Cover.uL_sθ_sq]

/-- **RR7's `selfOmega` is an instance of `ofPrincipal`.** -/
theorem ofPrincipal_selfPrin : OmegaData.ofPrincipal (selfPrin R) = selfOmega R :=
  OmegaData.ext_of rfl (self_loc0 R)
    ((congrArg LinearEquiv.symm (LinearEquiv.ext (self_cdual0 R))).trans
      (LinearEquiv.symm_symm _))
    ((congrArg LinearEquiv.symm (LinearEquiv.ext (self_cdual1 R))).trans
      (LinearEquiv.symm_symm _))

end ArithCoh.Deligne.RR.P1C

namespace ArithCoh.Deligne.Mgc

open RR.P1C

/-- **The Weierstrass family has principal trace dual**, `ratio w = 1` (`ω = 𝒪`). -/
def wPrin {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) : PrincipalTraceDual (wData W).cover :=
  (wData W).prin 1 (wData_hw W)

theorem ofPrincipal_wPrin {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) :
    OmegaData.ofPrincipal (wPrin W) = wOmega W :=
  (wData W).ofPrincipal_prin 1 (wData_hw W)

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- **Hyperelliptic curves `y² = f(x)` of every genus have principal trace dual**, generators
`Tr(·/2y)` on both charts, ratio `w = x^{g−1}`. -/
def hypPrin (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2) :
    PrincipalTraceDual (hyp g f hf).cover :=
  (hyp g f hf).prin _ (hyp g f hf).xPow_hw

theorem ofPrincipal_hypPrin (g : ℕ) (f : R[X]) (hf : f.natDegree ≤ 2 * g + 2) :
    OmegaData.ofPrincipal (hypPrin g f hf) = hypOmega g f hf :=
  (hyp g f hf).ofPrincipal_prin _ (hyp g f hf).xPow_hw

end ArithCoh.Deligne.Mgc
