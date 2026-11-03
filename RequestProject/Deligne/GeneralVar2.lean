import RequestProject.Deligne.DivisorModel
import RequestProject.Deligne.WeierstrassVar2
import RequestProject.Deligne.P1Bundle

/-!
# Deligne (7.5.1) for general two-chart curves (D4e-1)

Over any nontrivial commutative ring `R`.

* **`var2OfSerreData`**: Deligne's (7.5.1), `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩`, for
  **any** two-chart curve and `L = 𝒪(D)` with `D` a relative effective divisor in the first
  chart. The inputs:
  - Serre duality data `SL` for `(L, ω ⊗ L^{-1})` and `SO` for `(𝒪, ω)`, in D4b-2c's
    `SerreData` with arbitrary perfect models;
  - the chart modules `L(U₀)`, `ω(U₀)` as modules over the chart ring `A₀`, which contains `D`;
  - the twist isomorphisms `C(𝒪) ≅ C(L(−D))` and `C(ω ⊗ L^{-1}) ≅ C(ω(−D))`, which express
    `L = 𝒪(D)`;
  - finite bases of the degree-one model terms;
  - `rank L|_D = rank ω|_D = deg D`.

  The pairing lines are the canonical `⟨𝒪(D), M⟩ = N_{D/S}(M|_D)` of the chart modules, with no
  frame choice. The proof is D4c-4's model-generic divisor step for `L` and `ω`, Serre duality
  `SL.det`, `SO.det`, and D4c-1's `var2Lines`.
* **`var2OfP1Transfer`**: the corollary for two-chart curves finite and locally free over `ℙ¹_R`
  (connected base). Its hypotheses:
  - `π_* 𝒪` and `π_* L` are trivial on the two charts of `ℙ¹` (transition matrices
    `g_𝒪`, `g_L`, which need not split);
  - the residue pairings are `Res ∘ Tr` in trace frames (the transfer hypotheses).

  Serre duality then comes from D4d-1 (`p1BundleData`) by D4b-2c's `SerreData.transfer`.
* **Regression** (`wVar2General`): D4c-4's Weierstrass case is the instance
  `SL = wTwistData m`, `SO = weierstrassData`, `D = V(z^m)`.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

section General

variable {R : Type u} [CommRing R] [Nontrivial R]
  (SL SO : SerreData R) {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  [Module A0 SL.M0] [IsScalarTower R A0 SL.M0] [Module A0 SO.N0] [IsScalarTower R A0 SO.N0]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]

/-- **Deligne (7.5.1) for a general two-chart curve**, `L = 𝒪(D)` with `D` a relative effective
divisor in the first chart. The inputs:
* `SL`: Serre duality data for `(L, ω ⊗ L^{-1})`;
* `SO`: Serre duality data for `(𝒪, ω)`;
* `τ`: `C(𝒪) ≅ C(L(−D))`, i.e. the section `1_D` identifies `L(−D)` with `𝒪`;
* `σ`: `C(ω ⊗ L^{-1}) ≅ C(ω(−D))`;
* finite bases of the degree-one model terms of `𝒪` and of `ω ⊗ L^{-1}`;
* `hL`, `hω`: `L|_D` and `ω|_D` have rank `deg D`.

The output is `Hom(λ𝒪, λL)^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`, i.e.
`(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩`. The proof applies D4c-4's model-generic
divisor step to `L` and to `ω`, takes Serre duality from `SL.det` and `SO.det`, and assembles
with D4c-1's `var2Lines`. -/
def var2OfSerreData
    (τ0 : (SO.M0 × SO.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := SL.M0) × SL.M1))
    (τ1 : SO.M01 ≃ₗ[R] SL.M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 SO.r0 SO.r1 =
      cechTw (R := R) D SL.r0 SL.r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (SL.N0 × SL.N1) ≃ₗ[R] (twist0 (R := R) D (M0 := SO.N0) × SO.N1))
    (σ1 : SL.N01 ≃ₗ[R] SO.N01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 SL.s0 SL.s1 =
      cechTw (R := R) D SO.s0 SO.s1 ∘ₗ σ0.toLinearMap)
    {a b : ℕ} (bO : Basis (Fin a) R SO.P1) (bL : Basis (Fin b) R SL.Q1)
    (hL : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0) D.deg)
    (hω : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0) D.deg) :
    (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1) ⊗[R]
        (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1)
      ≃ₗ[R] (D.pairing SO.N0 →ₗ[R] D.pairing SL.M0) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ1)
  haveI : Module.Invertible R (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1) := invertible_hom _ _
  haveI : Module.Invertible R (detCx (R := R) SL.Q0 SL.Q1 SL.q0 SL.q1) := invertible_hom _ _
  haveI : Module.Invertible R (D.pairing SO.N0) := normLine_invertible D.rank hω
  var2Lines (LO := detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1)
    (LL := detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1)
    (Lw := detCx (R := R) SO.Q0 SO.Q1 SO.q0 SO.q1)
    (LwL := detCx (R := R) SL.Q0 SL.Q1 SL.q0 SL.q1)
    (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}))
    (NL := D.pairing SL.M0) (Nω := D.pairing SO.N0)
    (divisorDetOfModels D SL.r0 SL.r1 bO (SO.model.comp (isQIso_of_iso τ0 τ1 hτ)) SL.model
      SL.hP0 SL.hP1 SO.hP0 SO.hP1 hL)
    (divisorDetOfModels D SO.s0 SO.s1 bL (SL.modelQ.comp (isQIso_of_iso σ0 σ1 hσ)) SO.modelQ
      SO.hQ0 SO.hQ1 SL.hQ0 SL.hQ1 hω)
    SL.det SO.det

end General

/-! ### Curves finite and locally free over `ℙ¹_R`, through transfer -/

section Transfer

open Polynomial LaurentPolynomial

variable {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
  {r s : ℕ}
  -- `π_* L` and `π_* 𝒪` on `ℙ¹_R`, by transition matrices
  {gL gL' : Matrix (Fin r) (Fin r) R[T;T⁻¹]} (hL1 : gL * gL' = 1) (hL2 : gL' * gL = 1)
  {gO gO' : Matrix (Fin s) (Fin s) R[T;T⁻¹]} (hO1 : gO * gO' = 1) (hO2 : gO' * gO = 1)
  -- the curve: chart data of `L`, `ω ⊗ L^{-1}`, `𝒪`, `ω` and the residue pairings
  {M0 M1 M01 N0 N1 N01 O0 O1 O01 W0 W1 W01 : Type u}
  [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1] [AddCommGroup M01]
  [Module R M01] [AddCommGroup N0] [Module R N0] [AddCommGroup N1] [Module R N1]
  [AddCommGroup N01] [Module R N01] [AddCommGroup O0] [Module R O0] [AddCommGroup O1]
  [Module R O1] [AddCommGroup O01] [Module R O01] [AddCommGroup W0] [Module R W0]
  [AddCommGroup W1] [Module R W1] [AddCommGroup W01] [Module R W01]
  {r0 : M0 →ₗ[R] M01} {r1 : M1 →ₗ[R] M01} {s0 : N0 →ₗ[R] N01} {s1 : N1 →ₗ[R] N01}
  {β : M01 →ₗ[R] N01 →ₗ[R] R}
  {o0 : O0 →ₗ[R] O01} {o1 : O1 →ₗ[R] O01} {w0 : W0 →ₗ[R] W01} {w1 : W1 →ₗ[R] W01}
  {βO : O01 →ₗ[R] W01 →ₗ[R] R}
  -- the trace frames: the curve's data are those of `π_*` on `ℙ¹_R`
  (eL0 : M0 ≃ₗ[R] (Fin r → R[X])) (eL1 : M1 ≃ₗ[R] (Fin r → R[X])) (eL01 : M01 ≃ₗ[R] Lam R r)
  (fL0 : N0 ≃ₗ[R] (Fin r → R[X])) (fL1 : N1 ≃ₗ[R] (Fin r → R[X])) (fL01 : N01 ≃ₗ[R] Lam R r)
  (hLr0 : ∀ m, eL01 (r0 m) = iA R r (eL0 m)) (hLr1 : ∀ m, eL01 (r1 m) = rB gL (eL1 m))
  (hLs0 : ∀ n, fL01 (s0 n) = iA R r (fL0 n)) (hLs1 : ∀ n, fL01 (s1 n) = rB (dualM gL') (fL1 n))
  (hLβ : ∀ c c', β c c' = resB R r (eL01 c) (fL01 c'))
  (eO0 : O0 ≃ₗ[R] (Fin s → R[X])) (eO1 : O1 ≃ₗ[R] (Fin s → R[X])) (eO01 : O01 ≃ₗ[R] Lam R s)
  (fO0 : W0 ≃ₗ[R] (Fin s → R[X])) (fO1 : W1 ≃ₗ[R] (Fin s → R[X])) (fO01 : W01 ≃ₗ[R] Lam R s)
  (hOr0 : ∀ m, eO01 (o0 m) = iA R s (eO0 m)) (hOr1 : ∀ m, eO01 (o1 m) = rB gO (eO1 m))
  (hOs0 : ∀ n, fO01 (w0 n) = iA R s (fO0 n)) (hOs1 : ∀ n, fO01 (w1 n) = rB (dualM gO') (fO1 n))
  (hOβ : ∀ c c', βO c c' = resB R s (eO01 c) (fO01 c'))

/-- Serre duality data of `(L, ω ⊗ L^{-1})` on the curve, transferred from `ℙ¹_R`. -/
abbrev curveDataL : SerreData R :=
  (p1BundleData gL gL' hL1 hL2).transfer eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ

/-- Serre duality data of `(𝒪, ω)` on the curve, transferred from `ℙ¹_R`. -/
abbrev curveDataO : SerreData R :=
  (p1BundleData gO gO' hO1 hO2).transfer eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ

variable {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  [Module A0 M0] [IsScalarTower R A0 M0] [Module A0 W0] [IsScalarTower R A0 W0]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] W0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] W0)]

/-- **Deligne (7.5.1) for a two-chart curve finite and locally free over `ℙ¹_R`** (connected
base). Here `π_* 𝒪` and `π_* L` are trivial on the two charts of `ℙ¹`, the residue pairings
are `Res ∘ Tr` in the trace frames, and `L = 𝒪(D)` with `D` a relative effective divisor in
the first chart. Serre duality comes from D4d-1 (`p1BundleData`) by transfer; the rest is
`var2OfSerreData`. -/
def var2OfP1Transfer
    (τ0 : (O0 × O1) ≃ₗ[R] (twist0 (R := R) D (M0 := M0) × M1)) (τ1 : O01 ≃ₗ[R] M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 o0 o1 = cechTw (R := R) D r0 r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (N0 × N1) ≃ₗ[R] (twist0 (R := R) D (M0 := W0) × W1)) (σ1 : N01 ≃ₗ[R] W01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 s0 s1 = cechTw (R := R) D w0 w1 ∘ₗ σ0.toLinearMap)
    (hLD : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0) D.deg)
    (hωD : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] W0) D.deg) :
    let SL := curveDataL hL1 hL2 eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ
    let SO := curveDataO hO1 hO2 eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ
    (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1) ⊗[R]
        (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1)
      ≃ₗ[R] (D.pairing W0 →ₗ[R] D.pairing M0) :=
  letI : Module A0 (curveDataL hL1 hL2 eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ).M0 :=
    inferInstanceAs (Module A0 M0)
  haveI : IsScalarTower R A0
      (curveDataL hL1 hL2 eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ).M0 :=
    inferInstanceAs (IsScalarTower R A0 M0)
  letI : Module A0 (curveDataO hO1 hO2 eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ).N0 :=
    inferInstanceAs (Module A0 W0)
  haveI : IsScalarTower R A0
      (curveDataO hO1 hO2 eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ).N0 :=
    inferInstanceAs (IsScalarTower R A0 W0)
  haveI : Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0]
      (curveDataL hL1 hL2 eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ).M0) :=
    inferInstanceAs (Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0))
  haveI : Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0]
      (curveDataL hL1 hL2 eL0 eL1 eL01 fL0 fL1 fL01 hLr0 hLr1 hLs0 hLs1 hLβ).M0) :=
    inferInstanceAs (Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0))
  haveI : Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0]
      (curveDataO hO1 hO2 eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ).N0) :=
    inferInstanceAs (Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] W0))
  haveI : Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0]
      (curveDataO hO1 hO2 eO0 eO1 eO01 fO0 fO1 fO01 hOr0 hOr1 hOs0 hOs1 hOβ).N0) :=
    inferInstanceAs (Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] W0))
  var2OfSerreData _ _ D τ0 τ1 hτ σ0 σ1 hσ (Pi.basisFun R _) (Pi.basisFun R _) hLD hωD

end Transfer

/-! ### Regression: the Weierstrass family is an instance -/

section Weierstrass

open ArithCoh.UniversalWeierstrass

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (m : ℕ)

/-- **Weierstrass (7.5.1) for `L = 𝒪(3m·O)` as an instance of `var2OfSerreData`**, with
`SL = wTwistData m` (D4c-3), `SO = weierstrassData` (D4b-2b), `D = V(z^m)` (D4c-4). -/
def wVar2General :
    (lamO W →ₗ[k] lamL W m) ⊗[k] (lamO W →ₗ[k] lamL W m) ≃ₗ[k]
      ((zDiv W m).pairing (YRing W) →ₗ[k] (zDiv W m).pairing (YRing W)) :=
  letI : Module (YRing W) (wT W m).M0 := inferInstanceAs (Module (YRing W) (YRing W))
  haveI : IsScalarTower k (YRing W) (wT W m).M0 :=
    inferInstanceAs (IsScalarTower k (YRing W) (YRing W))
  letI : Module (YRing W) (SerreData.weierstrassData W).N0 :=
    inferInstanceAs (Module (YRing W) (YRing W))
  haveI : IsScalarTower k (YRing W) (SerreData.weierstrassData W).N0 :=
    inferInstanceAs (IsScalarTower k (YRing W) (YRing W))
  haveI : Module.Finite k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W] (wT W m).M0) :=
    finite_odSelf (zDiv W m)
  haveI : Module.Projective k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W] (wT W m).M0) :=
    projective_odSelf (zDiv W m)
  haveI : Module.Finite k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W]
      (SerreData.weierstrassData W).N0) := finite_odSelf (zDiv W m)
  haveI : Module.Projective k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W]
      (SerreData.weierstrassData W).N0) := projective_odSelf (zDiv W m)
  var2OfSerreData (wT W m) (SerreData.weierstrassData W) (zDiv W m)
    (twC W m) (uZ W m) (cechTw_L W m) (twC W m) (uZ W m) (cechTw_ω W m) (h1B W) (q1B W m)
    (hasRank_odSelf (zDiv W m)) (hasRank_odSelf (zDiv W m))

end Weierstrass

end ArithCoh.Deligne
