module

public import RequestProject.Geometry.P1Residue
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The relative dualizing line `ω_{ℙ¹_R/R} ≅ O(-2)` in the two-chart model (G4)

We work with Mathlib's actual Kähler differentials of the chart rings
`R[x] = Γ(U₀, O)`, `R[y] = Γ(U∞, O)`, `R[x,x⁻¹] = Γ(U₀∞, O)` (Lean: `Polynomial R` for both
charts — the variable is `x` on `U₀` and `y` on `U∞` — and `LaurentPolynomial R`).

1. `dx := d(T)`, `dy := d(T⁻¹)` in `Ω[R[T;T⁻¹]⁄R]` and **`dy = -x⁻² dx`** (`dy_eq`), proved from the
   Leibniz rule in the actual module of Kähler differentials.
2. The restriction maps of `Ω¹` to the overlap: `res0Ω = KaehlerDifferential.map` (induced by
   `R[x] → R[x,x⁻¹]`) and `resInfΩ (g(y) dy) = g(x⁻¹) · d(x⁻¹)`; the latter is the pullback of forms
   along `y ↦ x⁻¹`: `resInfΩ (d P) = d(P(T⁻¹))` (`resInfΩ_D`, chain rule).
3. The **Čech complex of `Ω¹_{ℙ¹/R}`** `cechOmega : Ω_{R[x]} × Ω_{R[y]} → Ω_{R[x,x⁻¹]}`,
   `(ω₀, ω∞) ↦ ω∞| - ω₀|`.
4. **(G4)** `cechOmega_frame`: under the frame isomorphisms `e₀ ↦ dx`, `e∞ ↦ -dy`
   (`Ω_{R[x]} ≅ R[x]` is Mathlib's `KaehlerDifferential.polynomialEquiv`; `Ω_{R[x,x⁻¹]} ≅ R[x,x⁻¹]`
   comes from formal étaleness of the localization `R[x] → R[x]_x`,
   `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`), the Čech complex of `Ω¹` **is** the
   Čech complex of `O(-2)`: the transition cocycle `dy = (-x⁻²) dx` differs from the `O(-2)` cocycle
   `e∞ = x⁻² e₀` by the unit `-1 ∈ R[y]ˣ`.  Consequently (`omegaH0Equiv`, `omegaH1Equiv`)
   `H⁰_Čech(Ω¹) ≃ H⁰_Čech(O(-2)) = 0` and `H¹_Čech(Ω¹) ≃ H¹_Čech(O(-2)) ≃ R`, the last map being the
   residue `[η dx] ↦ η_{-1}` (`omegaTrace_mk`).

Mathlib has no scheme-theoretic `Ω¹_{X/S}` bundle on `Proj`, so this is the strongest honest form:
the identification is made with the actual Kähler modules of the charts.
-/

@[expose] public section

noncomputable section

open Polynomial LaurentPolynomial KaehlerDifferential TensorProduct

namespace ArithCoh.P1Omega

open ArithCoh.P1Cech

variable (R : Type*) [CommRing R]

instance instIsScalarTowerLaurent : IsScalarTower R R[X] R[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq (fun r => (Polynomial.toLaurent_C (R := R) r).symm)

instance instFormallyEtaleLaurent : Algebra.FormallyEtale R[X] R[T;T⁻¹] :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : R[X]))

/-- `dx = d(T)` on the overlap. -/
def dx : Ω[R[T;T⁻¹]⁄R] := D R R[T;T⁻¹] (T 1)

/-- `dy = d(T⁻¹)` on the overlap (the differential of the coordinate `y = x⁻¹` of `U∞`). -/
def dy : Ω[R[T;T⁻¹]⁄R] := D R R[T;T⁻¹] (T (-1))

/-- **(G4, cocycle) `dy = -x⁻² dx`** in the actual module of Kähler differentials of
`R[x, x⁻¹]` over `R`. -/
theorem dy_eq : dy R = -(T (-2) : R[T;T⁻¹]) • dx R := by
  have h : (T 1 : R[T;T⁻¹]) • dy R + (T (-1) : R[T;T⁻¹]) • dx R = 0 := by
    have := (D R R[T;T⁻¹]).leibniz (T 1) (T (-1))
    rw [← T_add, show (1 : ℤ) + -1 = 0 by norm_num, T_zero, Derivation.map_one_eq_zero] at this
    exact this.symm
  have hm : (T (-1) * T 1 : R[T;T⁻¹]) = 1 := by rw [← T_add]; norm_num
  calc dy R = (T (-1) * T 1 : R[T;T⁻¹]) • dy R := by rw [hm, one_smul]
    _ = T (-1) • ((T 1 : R[T;T⁻¹]) • dy R) := mul_smul _ _ _
    _ = T (-1) • (-((T (-1) : R[T;T⁻¹]) • dx R)) := by rw [eq_neg_of_add_eq_zero_left h]
    _ = -(T (-2) : R[T;T⁻¹]) • dx R := by
      rw [smul_neg, ← mul_smul, ← T_add, neg_smul]; norm_num

/-! ### Restriction maps of `Ω¹` -/

/-- Restriction of forms from `U₀` to `U₀∞` (functoriality of Kähler differentials). -/
def res0Ω : Ω[R[X]⁄R] →ₗ[R] Ω[R[T;T⁻¹]⁄R] :=
  (KaehlerDifferential.map R R R[X] R[T;T⁻¹]).restrictScalars R

/-- Restriction of forms from `U∞ = Spec R[y]` to `U₀∞`: `g(y) dy ↦ g(x⁻¹) d(x⁻¹)`. -/
def resInfΩ : Ω[R[X]⁄R] →ₗ[R] Ω[R[T;T⁻¹]⁄R] :=
  (LinearMap.toSpanSingleton R[T;T⁻¹] _ (dy R)).restrictScalars R ∘ₗ
    (invert (R := R)).toLinearMap ∘ₗ (Polynomial.toLaurentAlg (R := R)).toLinearMap ∘ₗ
      (polynomialEquiv R).toLinearMap.restrictScalars R

variable {R}

lemma res0Ω_D (P : R[X]) : res0Ω R (D R R[X] P) = D R R[T;T⁻¹] (toLaurent P) := by
  simp only [res0Ω, LinearMap.restrictScalars_apply, map_D]
  rfl

lemma resInfΩ_apply (ω : Ω[R[X]⁄R]) :
    resInfΩ R ω = invert (toLaurent (polynomialEquiv R ω)) • dy R := rfl

/-- `y ↦ x⁻¹` as an algebra map: `P(y) ↦ P(T⁻¹)`. -/
lemma invert_toLaurent_eq_aeval (P : R[X]) : invert (toLaurent P) = aeval (T (-1)) P := by
  have : ((invert (R := R)).toAlgHom.comp (Polynomial.toLaurentAlg (R := R))) =
      aeval (T (-1) : R[T;T⁻¹]) := by
    apply Polynomial.algHom_ext
    simp [invert_T]
  exact congrArg (fun φ => φ P) this

/-- **`resInfΩ` is the pullback of forms along `y ↦ x⁻¹`** (chain rule): `d P(y) ↦ d(P(T⁻¹))`. -/
theorem resInfΩ_D (P : R[X]) : resInfΩ R (D R R[X] P) = D R R[T;T⁻¹] (invert (toLaurent P)) := by
  rw [resInfΩ_apply, polynomialEquiv_D, invert_toLaurent_eq_aeval, invert_toLaurent_eq_aeval,
    Derivation.map_aeval]
  rfl

variable (R)

/-- **The Čech complex of `Ω¹_{ℙ¹_R/R}`** for the standard cover:
`(ω₀, ω∞) ↦ ω∞|_{U₀∞} - ω₀|_{U₀∞}`. -/
def cechOmega : Ω[R[X]⁄R] × Ω[R[X]⁄R] →ₗ[R] Ω[R[T;T⁻¹]⁄R] := (-(res0Ω R)).coprod (resInfΩ R)

/-- Frame isomorphism on `C⁰`: `(f dx, g dy) ↦ (f e₀, -g e∞)`, i.e. `e₀ ↦ dx`, `e∞ ↦ -dy`. -/
def frame0 : (Ω[R[X]⁄R] × Ω[R[X]⁄R]) ≃ₗ[R] (R[X] × R[X]) :=
  LinearEquiv.prodCongr ((polynomialEquiv R).restrictScalars R)
    (((polynomialEquiv R).restrictScalars R).trans (LinearEquiv.neg R))

/-- Frame isomorphism on the overlap: `Ω_{R[x,x⁻¹]/R} ≅ R[x,x⁻¹]`, `f dx ↦ f`. -/
def frame1 : Ω[R[T;T⁻¹]⁄R] ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹] :=
  (tensorKaehlerEquivOfFormallyEtale R R[X] R[T;T⁻¹]).symm.trans
    ((LinearEquiv.baseChange R[X] R[T;T⁻¹] _ _ (polynomialEquiv R)).trans
      (TensorProduct.AlgebraTensorModule.rid R[X] R[T;T⁻¹] R[T;T⁻¹]))

variable {R}

lemma frame1_dx : frame1 R (dx R) = 1 := by
  have h : dx R = D R R[T;T⁻¹] (algebraMap R[X] R[T;T⁻¹] X) := by
    simp [dx, Polynomial.toLaurent_X]
  rw [h, frame1, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearEquiv.baseChange_tmul,
    polynomialEquiv_D, derivative_X, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

lemma frame1_smul_dx (f : R[T;T⁻¹]) : frame1 R (f • dx R) = f := by
  rw [map_smul, frame1_dx, smul_eq_mul, mul_one]

lemma frame1_dy : frame1 R (dy R) = -T (-2) := by
  rw [dy_eq, frame1_smul_dx]

/-- **(G4) The Čech complex of `Ω¹` is the Čech complex of `O(-2)`.**  Under the frame
isomorphisms `e₀ ↦ dx`, `e∞ ↦ -dy`, the Čech differential of `Ω¹` becomes the `O(-2)` differential
`(f, g) ↦ T⁻² g(T⁻¹) - f(T)`. -/
theorem cechOmega_frame (ω : Ω[R[X]⁄R] × Ω[R[X]⁄R]) :
    frame1 R (cechOmega R ω) = ringCechD R (-2) (frame0 R ω) := by
  obtain ⟨ω₀, ωi⟩ := ω
  obtain ⟨f, rfl⟩ := (polynomialEquiv R).symm.surjective ω₀
  obtain ⟨g, rfl⟩ := (polynomialEquiv R).symm.surjective ωi
  have h0 : res0Ω R ((polynomialEquiv R).symm f) = toLaurent f • dx R := by
    rw [polynomialEquiv_symm, res0Ω, LinearMap.restrictScalars_apply, map_smul, map_D,
      ← algebraMap_smul R[T;T⁻¹] f]
    congr 1
    simp [dx, Polynomial.toLaurent_X]
  simp only [cechOmega, LinearMap.coprod_apply, LinearMap.neg_apply, frame0,
    LinearEquiv.prodCongr_apply, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.neg_apply, ringCechD_apply]
  rw [map_add, map_neg, h0, frame1_smul_dx, resInfΩ_apply, LinearEquiv.apply_symm_apply,
    map_smul, frame1_dy, map_neg, map_neg, smul_eq_mul]
  ring

/-! ### Consequences for cohomology -/

section Congr

variable {S A A' B B' : Type*} [CommRing S] [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  [AddCommGroup B'] [Module S A] [Module S A'] [Module S B] [Module S B']

/-- An isomorphism of two-term complexes induces an isomorphism of kernels. -/
def kerCongr (d : A →ₗ[S] B) (d' : A' →ₗ[S] B') (e0 : A ≃ₗ[S] A') (e1 : B ≃ₗ[S] B')
    (h : ∀ a, e1 (d a) = d' (e0 a)) : LinearMap.ker d ≃ₗ[S] LinearMap.ker d' :=
  e0.ofSubmodules _ _ (by
    ext a'
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    have := h (e0.symm a')
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this, LinearEquiv.map_eq_zero_iff])

/-- An isomorphism of two-term complexes induces an isomorphism of cokernels. -/
def cokerCongr (d : A →ₗ[S] B) (d' : A' →ₗ[S] B') (e0 : A ≃ₗ[S] A') (e1 : B ≃ₗ[S] B')
    (h : ∀ a, e1 (d a) = d' (e0 a)) :
    (B ⧸ LinearMap.range d) ≃ₗ[S] (B' ⧸ LinearMap.range d') :=
  Submodule.Quotient.equiv _ _ e1 (by
    ext b'
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
      exact ⟨e0 a, (h a).symm⟩
    · rintro ⟨a', rfl⟩
      refine ⟨d (e0.symm a'), ⟨_, rfl⟩, ?_⟩
      have := h (e0.symm a')
      rw [LinearEquiv.apply_symm_apply] at this
      exact this)

end Congr

variable (R)

/-- The ring-level Čech complex of `O(n)` is isomorphic to the coefficient model. -/
lemma ringCechD_frame (n : ℤ) (a : R[X] × R[X]) :
    (LinearEquiv.refl R (ℤ →₀ R) : R[T;T⁻¹] ≃ₗ[R] (ℤ →₀ R)) (ringCechD R n a) =
      cechD R R n ((LinearEquiv.prodCongr (toFinsuppIsoLinear R) (toFinsuppIsoLinear R)) a) :=
  ringCechD_eq n a.1 a.2

/-- `C⁰` iso between the Kähler-differential Čech complex of `Ω¹` and the coefficient complex of
`O(-2)`. -/
def omegaFrame0 : (Ω[R[X]⁄R] × Ω[R[X]⁄R]) ≃ₗ[R] C0 R :=
  (frame0 R).trans (LinearEquiv.prodCongr (toFinsuppIsoLinear R) (toFinsuppIsoLinear R))

/-- `C¹` iso between the Kähler-differential Čech complex of `Ω¹` and the coefficient complex. -/
def omegaFrame1 : Ω[R[T;T⁻¹]⁄R] ≃ₗ[R] C1 R :=
  ((frame1 R).restrictScalars R).trans
    (LinearEquiv.refl R (ℤ →₀ R) : R[T;T⁻¹] ≃ₗ[R] (ℤ →₀ R))

lemma omegaFrame_comm (ω : Ω[R[X]⁄R] × Ω[R[X]⁄R]) :
    omegaFrame1 R (cechOmega R ω) = cechD R R (-2) (omegaFrame0 R ω) := by
  rw [omegaFrame1, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, cechOmega_frame]
  exact ringCechD_frame R (-2) (frame0 R ω)

/-- **`H⁰_Čech(ℙ¹_R, Ω¹) ≃ H⁰_Čech(ℙ¹_R, O(-2))`** (both are `0`). -/
def omegaH0Equiv : LinearMap.ker (cechOmega R) ≃ₗ[R] H0 R R (-2) :=
  kerCongr _ _ (omegaFrame0 R) (omegaFrame1 R) (omegaFrame_comm R)

/-- **`H¹_Čech(ℙ¹_R, Ω¹) ≃ H¹_Čech(ℙ¹_R, O(-2))`.** -/
def omegaH1Equiv :
    (Ω[R[T;T⁻¹]⁄R] ⧸ LinearMap.range (cechOmega R)) ≃ₗ[R] H1 R R (-2) :=
  cokerCongr _ _ (omegaFrame0 R) (omegaFrame1 R) (omegaFrame_comm R)

/-- The **trace** `H¹_Čech(ℙ¹_R, Ω¹) ≃ R`: `H¹(Ω¹) ≃ H¹(O(-2)) ≃ R^1`. -/
def omegaTrace : (Ω[R[T;T⁻¹]⁄R] ⧸ LinearMap.range (cechOmega R)) ≃ₗ[R] R :=
  (omegaH1Equiv R).trans ((h1Equiv R R (-2)).trans
    ((LinearEquiv.funCongrLeft R R (finCongr (show 1 = h1rank (-2) by decide))).trans
      (LinearEquiv.funUnique (Fin 1) R R)))

/-- **The trace is the residue**: the class of the form `η dx` maps to the coefficient of
`x⁻¹` in `η`. -/
theorem omegaTrace_mk (η : R[T;T⁻¹]) :
    omegaTrace R (Submodule.Quotient.mk (η • dx R)) = η (-1) := by
  have hf : omegaFrame1 R (η • dx R) = (η : ℤ →₀ R) := frame1_smul_dx η
  simp only [omegaTrace, omegaH1Equiv, cokerCongr, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe, hf]
  rfl

/-- `H⁰_Čech(ℙ¹_R, Ω¹) = 0`. -/
theorem omegaH0_eq_bot : LinearMap.ker (cechOmega R) = ⊥ := by
  have : Subsingleton (H0 R R (-2)) := by
    rw [H0_eq_bot R R (n := -2) (by norm_num)]; infer_instance
  have := (omegaH0Equiv R).toEquiv.subsingleton
  exact Submodule.eq_bot_of_subsingleton

/-- **The Serre pairing is the trace of the cup product in `H¹(Ω¹)`.**  For a global section
`s = (f e₀, g e∞)` of `O(n)` and a Laurent polynomial `η` representing a class of `H¹(O(-n-2))`,
`⟨s, [η]⟩ = tr [ (f η) dx ] ∈ R`, where `f η dx` is a Čech `1`-cochain of `Ω¹` (via
`O(n) ⊗ O(-n-2) = O(-2) ≅ Ω¹`, `e₀ ↦ dx`) and `tr = omegaTrace : H¹_Čech(Ω¹) ≃ R`. -/
theorem serrePairing_eq_trace (n : ℤ) (s : H0 R R n) (η : R[T;T⁻¹]) :
    serrePairing R R n s (Submodule.Quotient.mk η) =
      omegaTrace R (Submodule.Quotient.mk
        ((toLaurent (Polynomial.ofFinsupp (s : C0 R).1) * η) • dx R)) := by
  rw [omegaTrace_mk, serrePairing_mk, ← resPairC_eq_residue]

end ArithCoh.P1Omega
