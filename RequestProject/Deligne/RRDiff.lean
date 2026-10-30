import RequestProject.Deligne.RRChart
import RequestProject.Deligne.CanonicalPairing

/-!
# (7.5.1) and Theorem 9.9 for `det E = 𝒪(D − D')`

* `homComp`, `homComp2`, **`var2Diff`** (general line algebra): (7.5.1) along `𝒪 → 𝒪(D)` and
  the relative (7.5.1) along `L → L(D') = 𝒪(D)` give
  `λ(L − 𝒪)^{⊗2} ≃ P_D ⊗ P_{D'}^∨`.
* **`nuChartDiff`**: the two inputs are `nuChart` (`var2OfSerreData`, D4e-1) on Serre data
  `SD`, `SO`, `SA` for `𝒪(D)`, `𝒪`, `L`; `D, D'` effective in the first chart.
* **`rr12ChartDiff`**: Theorem 9.9(iii) with `det E = 𝒪(D − D')`; Mumford is a hypothesis.
* `movSecEffDiv`, `presDivisors`: on a curve finite and locally free over `ℙ¹_R`
  (`P1Cover`, connected base), a presentation `P` of any chart-trivial `L_t` (`exists_pres`)
  gives `L_t = 𝒪(div ξ − div eₙ)` with both divisors genuine `EffDiv R A₀` in chart 0.

**Not done.** The target is a product of norm lines `⟨𝒪(D), ·⟩ = N_D(·)`, not the single
pairing `⟨L, L ⊗ ω^{-1}⟩`. Identifying them needs biadditivity of `⟨ , ⟩` where `ω` sits in a
slot; `canonBiadd` is only for chart-trivial `L_a, L_b, L_t`, and `ω` is not chart-trivial in
general, so that step is open. The Serre data and twist isomorphisms for `𝒪(D)`, `L` and the
chart-0 divisors are hypotheses, as in `var2OfSerreData`.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  {LB LA LT P1 P2 : Type u} [AddCommGroup LB] [Module R LB] [AddCommGroup LA] [Module R LA]
  [AddCommGroup LT] [Module R LT] [AddCommMonoid P1] [Module R P1] [AddCommMonoid P2]
  [Module R P2] [Module.Invertible R LB] [Module.Invertible R LA] [Module.Invertible R LT]

/-- Composition of lines, `Hom(B, A) ⊗ Hom(A, T) ≃ Hom(B, T)`, through `Hom(X, Y) ≃ Y ⊗ X^∨`. -/
def homComp : (LB →ₗ[R] LA) ⊗[R] (LA →ₗ[R] LT) ≃ₗ[R] (LB →ₗ[R] LT) :=
  (TensorProduct.congr (homInvEquiv LB LA) (homInvEquiv LA LT)).trans <|
    (TensorProduct.comm R _ _).trans <| (TensorProduct.assoc R LT _ _).trans <|
      (TensorProduct.congr (LinearEquiv.refl R LT)
        ((TensorProduct.assoc R _ LA _).symm.trans
          ((TensorProduct.congr (Module.Invertible.linearEquiv R LA) (LinearEquiv.refl R _)).trans
            (TensorProduct.lid R _)))).trans (homInvEquiv LB LT).symm

/-- `Hom(B, A)^{⊗2} ⊗ Hom(A, T)^{⊗2} ≃ Hom(B, T)^{⊗2}`. -/
def homComp2 :
    ((LB →ₗ[R] LA) ⊗[R] (LB →ₗ[R] LA)) ⊗[R] ((LA →ₗ[R] LT) ⊗[R] (LA →ₗ[R] LT)) ≃ₗ[R]
      (LB →ₗ[R] LT) ⊗[R] (LB →ₗ[R] LT) :=
  (TensorProduct.tensorTensorTensorComm R _ _ _ _).trans (TensorProduct.congr homComp homComp)

/-- **(7.5.1) for a difference of divisors**, as line algebra. With `λB = λ(𝒪)`,
`λT = λ(𝒪(D))`, `λA = λ(L)`, `L = 𝒪(D − D')`:
from `v1 : λ(𝒪(D) − 𝒪)^{⊗2} ≃ P1` and `v2 : Hom(λL, λ𝒪(D))^{⊗2} ≃ P2` (the relative (7.5.1) along
`D'`, `𝒪(D) = L(D')`), `λ(L − 𝒪)^{⊗2} ≃ P1 ⊗ P2^∨`. -/
def var2Diff (v1 : (LB →ₗ[R] LT) ⊗[R] (LB →ₗ[R] LT) ≃ₗ[R] P1)
    (v2 : (LA →ₗ[R] LT) ⊗[R] (LA →ₗ[R] LT) ≃ₗ[R] P2) :
    (LB →ₗ[R] LA) ⊗[R] (LB →ₗ[R] LA) ≃ₗ[R] P1 ⊗[R] Module.Dual R P2 :=
  haveI : Module.Invertible R (LA →ₗ[R] LT) := invertible_hom _ _
  haveI : Module.Invertible R ((LA →ₗ[R] LT) ⊗[R] (LA →ₗ[R] LT)) := inferInstance
  haveI : Module.Invertible R P2 := .congr v2
  (moveRight (Y := (LA →ₗ[R] LT) ⊗[R] (LA →ₗ[R] LT)) (homComp2.trans v1)).trans
    (TensorProduct.congr (LinearEquiv.refl R P1) (v2.symm.dualMap))


section ChartDiff

variable [Nontrivial R] (SD SO SA : SerreData R) {A0 : Type u} [CommRing A0] [Algebra R A0]
  (D D' : EffDiv R A0)
  [Module A0 SD.M0] [IsScalarTower R A0 SD.M0] [Module A0 SO.N0] [IsScalarTower R A0 SO.N0]
  [Module A0 SA.N0] [IsScalarTower R A0 SA.N0]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SD.M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SD.M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SD.M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SD.M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SA.N0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SA.N0)]

/-- **(7.5.1) for `L = 𝒪(D − D')`**, `D, D'` relative effective divisors in the first chart.
`SD`, `SO`, `SA` are Serre data for `𝒪(D)`, `𝒪`, `L`. The two inputs are `nuChart` along `D`
(`𝒪 → 𝒪(D)`) and along `D'` (`L → L(D') = 𝒪(D)`):
`λ(L − 𝒪)^{⊗2} ≃ Hom(⟨D, ω⟩, ⟨D, 𝒪(D)⟩) ⊗ Hom(⟨D', ω ⊗ L^{-1}⟩, ⟨D', 𝒪(D)⟩)^∨`. -/
def nuChartDiff
    (τ0 : (SO.M0 × SO.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := SD.M0) × SD.M1))
    (τ1 : SO.M01 ≃ₗ[R] SD.M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 SO.r0 SO.r1 =
      cechTw (R := R) D SD.r0 SD.r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (SD.N0 × SD.N1) ≃ₗ[R] (twist0 (R := R) D (M0 := SO.N0) × SO.N1))
    (σ1 : SD.N01 ≃ₗ[R] SO.N01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 SD.s0 SD.s1 =
      cechTw (R := R) D SO.s0 SO.s1 ∘ₗ σ0.toLinearMap)
    {a b : ℕ} (bO : Basis (Fin a) R SO.P1) (bL : Basis (Fin b) R SD.Q1)
    (hL : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SD.M0) D.deg)
    (hω : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0) D.deg)
    (τ0' : (SA.M0 × SA.M1) ≃ₗ[R] (twist0 (R := R) D' (M0 := SD.M0) × SD.M1))
    (τ1' : SA.M01 ≃ₗ[R] SD.M01)
    (hτ' : τ1'.toLinearMap ∘ₗ cech2 SA.r0 SA.r1 =
      cechTw (R := R) D' SD.r0 SD.r1 ∘ₗ τ0'.toLinearMap)
    (σ0' : (SD.N0 × SD.N1) ≃ₗ[R] (twist0 (R := R) D' (M0 := SA.N0) × SA.N1))
    (σ1' : SD.N01 ≃ₗ[R] SA.N01)
    (hσ' : σ1'.toLinearMap ∘ₗ cech2 SD.s0 SD.s1 =
      cechTw (R := R) D' SA.s0 SA.s1 ∘ₗ σ0'.toLinearMap)
    {a' b' : ℕ} (bO' : Basis (Fin a') R SA.P1) (bL' : Basis (Fin b') R SD.Q1)
    (hL' : HasRank (R := R) ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SD.M0) D'.deg)
    (hω' : HasRank (R := R) ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SA.N0) D'.deg)
    :
    (rrLamO SO →ₗ[R] rrLamO SA) ⊗[R] (rrLamO SO →ₗ[R] rrLamO SA) ≃ₗ[R]
      rrPairL SD SO D ⊗[R] Module.Dual R (rrPairL SD SA D') :=
  var2Diff (nuChart SD SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω)
    (nuChart SD SA D' τ0' τ1' hτ' σ0' σ1' hσ' bO' bL' hL' hω')

variable {W : Type u} [AddCommMonoid W] [Module R W]

/-- **Theorem 9.9(iii) for `det E = 𝒪(D − D')`**, `D, D'` in the first chart:
`λ(E)^{12} ⊗ I c²(E)^{12} ≃ W^{rk E} ⊗ (⟨D, ω⟩^{-1}⟨D, 𝒪(D)⟩ ⊗ (⟨D', ωL^{-1}⟩^{-1}⟨D', 𝒪(D)⟩)^{-1})^6`
with `λ(det E) = λ(L)` on `SA`. Mumford `μ` is an explicit hypothesis. -/
def rr12ChartDiff (E : RRBunModel R) (μ : ⨂[R]^12 (rrLamO SO) ≃ₗ[R] W)
    (τ0 : (SO.M0 × SO.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := SD.M0) × SD.M1))
    (τ1 : SO.M01 ≃ₗ[R] SD.M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 SO.r0 SO.r1 =
      cechTw (R := R) D SD.r0 SD.r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (SD.N0 × SD.N1) ≃ₗ[R] (twist0 (R := R) D (M0 := SO.N0) × SO.N1))
    (σ1 : SD.N01 ≃ₗ[R] SO.N01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 SD.s0 SD.s1 =
      cechTw (R := R) D SO.s0 SO.s1 ∘ₗ σ0.toLinearMap)
    {a b : ℕ} (bO : Basis (Fin a) R SO.P1) (bL : Basis (Fin b) R SD.Q1)
    (hL : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SD.M0) D.deg)
    (hω : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0) D.deg)
    (τ0' : (SA.M0 × SA.M1) ≃ₗ[R] (twist0 (R := R) D' (M0 := SD.M0) × SD.M1))
    (τ1' : SA.M01 ≃ₗ[R] SD.M01)
    (hτ' : τ1'.toLinearMap ∘ₗ cech2 SA.r0 SA.r1 =
      cechTw (R := R) D' SD.r0 SD.r1 ∘ₗ τ0'.toLinearMap)
    (σ0' : (SD.N0 × SD.N1) ≃ₗ[R] (twist0 (R := R) D' (M0 := SA.N0) × SA.N1))
    (σ1' : SD.N01 ≃ₗ[R] SA.N01)
    (hσ' : σ1'.toLinearMap ∘ₗ cech2 SD.s0 SD.s1 =
      cechTw (R := R) D' SA.s0 SA.s1 ∘ₗ σ0'.toLinearMap)
    {a' b' : ℕ} (bO' : Basis (Fin a') R SA.P1) (bL' : Basis (Fin b') R SD.Q1)
    (hL' : HasRank (R := R) ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SD.M0) D'.deg)
    (hω' : HasRank (R := R) ((A0 ⧸ Ideal.span {D'.f}) ⊗[A0] SA.N0) D'.deg)
    :
    ⨂[R]^12 E.lam ⊗[R] ⨂[R]^12 (ic2 R E.lam (rrLamO SO) (rrLamO SA) E.rk) ≃ₗ[R]
      ⨂[R]^E.rk W ⊗[R] ⨂[R]^6 (rrPairL SD SO D ⊗[R] Module.Dual R (rrPairL SD SA D')) :=
  rr12 E.rk μ (nuChartDiff SD SO SA D D' τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω τ0' τ1' hτ' σ0' σ1' hσ' bO' bL' hL' hω')

end ChartDiff

/-! ### Every chart-trivial line bundle on a `P1Cover` is `𝒪(D − D')`, `D, D'` in chart 0 -/

section Pres

variable {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
  {C : P1Cover R}

/-- The divisor of a moving section `s = (s₀, 1 + y c)` of `L_w` is a relative effective
divisor in the chart `A₀`: `s₀` is regular and `A₀/s₀` is finite projective of rank `d`. -/
def movSecEffDiv {w : C.A01ˣ} (σ : C.MovSec w) : EffDiv R C.A0 where
  f := σ.s0
  reg := fun a b h => by
    have hσ : ∀ z, C.ρ0 σ.s0 * z = 0 → z = 0 := fun z hz => by
      apply C.one_add_y_mul_regular01 σ.c
      have := congrArg (fun t => (↑w⁻¹ : C.A01) * t) hz
      simpa [σ.hs, ← mul_assoc] using this
    apply C.ρ0_injective
    apply sub_eq_zero.mp
    apply hσ
    have h' : σ.s0 * a = σ.s0 * b := h
    rw [mul_sub, ← map_mul, ← map_mul, h', sub_self]
  deg := σ.d
  fin := inferInstance
  proj := inferInstance
  rank := σ.hd

/-- **Every chart-trivial line bundle is `𝒪(D − D')` with `D, D'` in the chart `A₀`.** For a
presentation `P` of `L_t` (`L_t ⊗ L_{xⁿ} = L_W` with moving section `ξ`), `D = div ξ` and
`D' = div eₙ = V(x₀ⁿ)`. -/
def presDivisors {t : C.A01ˣ} (P : C.Pres t) : EffDiv R C.A0 × EffDiv R C.A0 :=
  (movSecEffDiv P.ξ, movSecEffDiv (C.eSec P.n))

end Pres

end ArithCoh.Deligne.RR
