import RequestProject.Deligne.RRIc2
import RequestProject.Deligne.GeneralVar2

/-!
# Theorem 9.9 on the chart track: two-chart curves, `det E = 𝒪(D)`

* `RRBunModel`: a vector bundle of rank `rk` on a two-chart curve through its Čech data and a
  perfect model; `RRBunModel.lam = det Rf_* E`.
* `rrLamO SO`, `rrLamL SL`: `λ(𝒪)`, `λ(L)` on Serre duality data (`SerreData`).
* `nuChart`: (7.5.1) for `L = 𝒪(D)`, i.e. `var2OfSerreData` (D4e-1), retyped on these lines.
* **`rr12Chart`, `rr12Chart'`**: Theorem 9.9(iii), `RRIc2.rr12` with `ν = nuChart`.

General over any nontrivial commutative ring and any two-chart curve with Serre data, with
`det E = 𝒪(D)`, `D` effective in the first chart. Explicit hypotheses: Mumford `μ`; the
twist data of `var2OfSerreData`; the identification `det E ≅ L` is not part of the data.
The lines are `def`s with explicit instances: as `abbrev`s of `detCx`, elaborating `rr12`
times out (instance unfolding), as recorded in the status doc's technical rule.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable (R : Type u) [CommRing R]

/-- A vector bundle of rank `rk` on a two-chart curve, through its Čech data
`E(U₀) × E(U₁) → E(U₀₁)` and a perfect model `P⁰ → P¹` of that complex.
`lam = det Rf_* E = Hom(det P¹, det P⁰)`. -/
structure RRBunModel where
  rk : ℕ
  E0 : Type u
  E1 : Type u
  E01 : Type u
  [iE0 : AddCommGroup E0] [mE0 : Module R E0]
  [iE1 : AddCommGroup E1] [mE1 : Module R E1]
  [iE01 : AddCommGroup E01] [mE01 : Module R E01]
  r0 : E0 →ₗ[R] E01
  r1 : E1 →ₗ[R] E01
  P0 : Type u
  P1 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  [iP1 : AddCommGroup P1] [mP1 : Module R P1] [fP1 : Module.Finite R P1]
  [pP1 : Module.Projective R P1]
  dP : P0 →ₗ[R] P1
  u0 : P0 →ₗ[R] E0 × E1
  u1 : P1 →ₗ[R] E01
  model : IsQIso dP (cech2 r0 r1) u0 u1
  p0 : ℕ
  p1 : ℕ
  hP0 : HasRank (R := R) P0 p0
  hP1 : HasRank (R := R) P1 p1

attribute [instance] RRBunModel.iE0 RRBunModel.mE0 RRBunModel.iE1 RRBunModel.mE1
  RRBunModel.iE01 RRBunModel.mE01 RRBunModel.iP0 RRBunModel.mP0 RRBunModel.fP0 RRBunModel.pP0
  RRBunModel.iP1 RRBunModel.mP1 RRBunModel.fP1 RRBunModel.pP1

variable {R}

/-- `λ(E) = det Rf_* E` on the model. -/
def RRBunModel.lam (E : RRBunModel R) : Type u :=
  detCx (R := R) E.P0 E.P1 E.p0 E.p1

instance (E : RRBunModel R) : AddCommGroup E.lam := inferInstanceAs (AddCommGroup (detCx _ _ _ _))
instance (E : RRBunModel R) : Module R E.lam := inferInstanceAs (Module R (detCx _ _ _ _))
instance (E : RRBunModel R) : Module.Invertible R E.lam :=
  haveI := invertible_of_hasRank_one (hasRank_det _ E.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ E.hP1)
  invertible_hom _ _

section Chart

variable [Nontrivial R] (SL SO : SerreData R) {A0 : Type u} [CommRing A0] [Algebra R A0]
  (D : EffDiv R A0)
  [Module A0 SL.M0] [IsScalarTower R A0 SL.M0] [Module A0 SO.N0] [IsScalarTower R A0 SO.N0]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]

/-- `λ(𝒪)` on the Serre data `SO`. -/
def rrLamO : Type u := detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1

instance : AddCommGroup (rrLamO SO) := inferInstanceAs (AddCommGroup (detCx _ _ _ _))
instance : Module R (rrLamO SO) := inferInstanceAs (Module R (detCx _ _ _ _))
instance : Module.Invertible R (rrLamO SO) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP1)
  invertible_hom _ _

/-- `λ(L)`, `L = det E = 𝒪(D)`, on the Serre data `SL`. -/
def rrLamL : Type u := detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1

instance : AddCommGroup (rrLamL SL) := inferInstanceAs (AddCommGroup (detCx _ _ _ _))
instance : Module R (rrLamL SL) := inferInstanceAs (Module R (detCx _ _ _ _))
instance : Module.Invertible R (rrLamL SL) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hP1)
  invertible_hom _ _

/-- `⟨𝒪(D), L ⊗ ω^{-1}⟩ = Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`, the pairing line of (7.5.1). -/
def rrPairL : Type u := D.pairing SO.N0 →ₗ[R] D.pairing SL.M0

instance : AddCommMonoid (rrPairL SL SO D) :=
  inferInstanceAs (AddCommMonoid (D.pairing SO.N0 →ₗ[R] D.pairing SL.M0))
instance : Module R (rrPairL SL SO D) :=
  inferInstanceAs (Module R (D.pairing SO.N0 →ₗ[R] D.pairing SL.M0))

/-- (7.5.1) for `L = 𝒪(D)` (`var2OfSerreData`, D4e-1), on the lines `rrLamO`, `rrLamL`. -/
def nuChart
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
    (rrLamO SO →ₗ[R] rrLamL SL) ⊗[R] (rrLamO SO →ₗ[R] rrLamL SL) ≃ₗ[R]
      rrPairL SL SO D :=
  var2OfSerreData SL SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω

variable {W : Type u} [AddCommMonoid W] [Module R W]

/-- **Theorem 9.9(iii) on a two-chart curve.** For a vector bundle `E` (model `E`) whose
determinant is `L = 𝒪(D)`, `D` a relative effective divisor in the first chart:
`λ(E)^{12} ⊗ I c²(E)^{12} ≃ W^{rk E} ⊗ ⟨𝒪(D), L ⊗ ω^{-1}⟩^6`, where
`⟨𝒪(D), L ⊗ ω^{-1}⟩ = Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`. The (7.5.1) input is `var2OfSerreData`;
Mumford `μ : λ(𝒪)^{12} ≃ W` is an explicit hypothesis. That `L` is `det E` is not checked
here: `E` enters only through `λ(E)` and `rk E`. -/
def rr12Chart (E : RRBunModel R) (μ : ⨂[R]^12 (rrLamO SO) ≃ₗ[R] W)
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
    ⨂[R]^12 E.lam ⊗[R] ⨂[R]^12 (ic2 R E.lam (rrLamO SO) (rrLamL SL) E.rk) ≃ₗ[R]
      ⨂[R]^E.rk W ⊗[R] ⨂[R]^6 (rrPairL SL SO D) :=
  rr12 E.rk μ (nuChart SL SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω)

/-- **(9.9.1) on a two-chart curve**, literal form with `I c²(E)^{-12}`. -/
def rr12Chart' (E : RRBunModel R) (μ : ⨂[R]^12 (rrLamO SO) ≃ₗ[R] W)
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
    ⨂[R]^12 E.lam ≃ₗ[R]
      (⨂[R]^E.rk W ⊗[R] ⨂[R]^6 (rrPairL SL SO D)) ⊗[R]
        Module.Dual R (⨂[R]^12 (ic2 R E.lam (rrLamO SO) (rrLamL SL) E.rk)) :=
  rr12' E.rk μ (nuChart SL SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω)

end Chart

end ArithCoh.Deligne.RR
