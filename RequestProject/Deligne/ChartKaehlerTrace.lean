import RequestProject.Deligne.ChartOverlapDual
import RequestProject.Deligne.ComplexFibreKaehlerTraceChart
import RequestProject.Deligne.ComplexFibreLocCyc

/-!
# A06 M11f: `KaehlerTraceChart` constructed (handoff item 4)

* `b1 : Ω_{A₁/k} ≃ trD y₁`, `ω ↦ (c ↦ −Tr(c · ω/dy))`;
* **`b01_h1`**: `h1` of `KaehlerTraceChart`. Proof: `lmap_b01` (trace form of `b01`), `nu01_map1`
  (`ω/dx = −y² ω/dy`), `trace_betaL` (`L₁ ≃ L₀` is `ι`-semilinear), `lmap_twist`;
* **`A06.kaehlerTraceChart C σ hSmooth Ch : KaehlerTraceChart C σ Ch`** for every `SchemeP1Chart` of
  `X_σ` with finite torsion-free chart rings (`LocCyc` from FRR's `hSmooth`, M8);
* **`A06.arakelovAlgebraicSerreDualityRank_of_chart`**: FRR's statement from `e` (FRR's
  `omegaAdjKaehlerIso`, in exactly FRR's shape), `hSmooth`, and such a chart.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial AlgebraicGeometry
universe u
namespace ArithCoh.Deligne.A06.KTC
open ArithCoh.Deligne.A06.LC ArithCoh.Deligne.A06.TDH ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

variable {Y : Scheme.{u}} {k : Type u} [Field k] {φ : k →+* Γ(Y, ⊤)} (Ch : SchemeP1Chart φ)
attribute [local instance] alg0 alg1 algX01 st0 st1 stX stkX away0 away1

variable [IsAlgClosed k] [CharZero k]
  [Module.Finite k[X] Ch.A0] [Module.IsTorsionFree k[X] Ch.A0]
  [Module.Finite k[X] Ch.A1] [Module.IsTorsionFree k[X] Ch.A1]
  (hA0 : LocCyc k Ch.A0) (hA1 : LocCyc k Ch.A1)

local notation "K" => FractionRing k[X]

/-- **`b1`**: `Ω_{A₁/k} ≃ trD y₁`, `ω ↦ (c ↦ −Tr(c · ω/dy))` (the sign absorbs `dy = −x⁻² dx`). -/
def b1 : Ω[Ch.A1⁄k] ≃ₗ[k] trD (R := k) Ch.cover.y1 :=
  ((kdualX hA1).restrictScalars k).trans ((LinearEquiv.neg k).trans dualTrD)

lemma b1_apply (ω : Ω[Ch.A1⁄k]) (c : Ch.A1) : (b1 Ch hA1 ω).1 c = -kdualX hA1 ω c := rfl

lemma hxy01 : algebraMap Ch.A0 Ch.A01 (algebraMap k[X] Ch.A0 X) *
    algebraMap Ch.A1 Ch.A01 (algebraMap k[X] Ch.A1 X) = 1 := Ch.hxy

/-- **`h1` of `KaehlerTraceChart`**: `b01(ρ₁b • d(ρ₁a))(ρ₁c) = x⁻² · b1(b • da)(c)(x⁻¹)`. -/
theorem b01_h1 (b a c : Ch.A1) :
    (b01 Ch hA0 (Ch.ρ1 b • KaehlerDifferential.D k Ch.A01 (Ch.ρ1 a))).1 (Ch.cover.ρ1 c) =
      T (-2) * invert (toLaurent ((b1 Ch hA1 (b • KaehlerDifferential.D k Ch.A1 a)).1 c)) := by
  apply lmap_injective k
  set ω := b • KaehlerDifferential.D k Ch.A1 a
  have hω : Ch.ρ1 b • KaehlerDifferential.D k Ch.A01 (Ch.ρ1 a) = KaehlerDifferential.map k k Ch.A1 Ch.A01 ω := by
    rw [LinearMap.map_smul, KaehlerDifferential.map_D]; rfl
  have hxy := hxy01 Ch
  have hc : tauL (k := k) Ch.A0 Ch.A01 (Ch.cover.ρ1 c) = betaL hxy (algebraMap Ch.A1 (Lf k Ch.A1) c) :=
    (crossHom_algebraMap hxy c).symm
  rw [hω, lmap_b01, b1_apply, lmap_twist, nu01_map1 hxy hA0 hA1 ω, hc]
  set yL := algebraMap Ch.A1 (Lf k Ch.A1) (algebraMap k[X] Ch.A1 X)
  have key : betaL hxy (algebraMap Ch.A1 (Lf k Ch.A1) c) * (-betaL hxy yL ^ 2 * betaL hxy (nu hA1 ω)) =
      betaL hxy (-(yL ^ 2 * (algebraMap Ch.A1 (Lf k Ch.A1) c * nu hA1 ω))) := by
    simp only [map_mul, map_neg, map_pow]; ring
  have hyL : yL ^ 2 = algebraMap K (Lf k Ch.A1) (XK k ^ 2) := by rw [map_pow, ← algebraMap_xL Ch.A1]
  rw [key, trace_betaL, map_neg, hyL, trace_algebraMap_mul, ← kdualX_apply, map_neg, map_neg, map_mul, map_pow,
    iotaK_apply, iotaKHom_algebraMap, jinv_X, inv_pow, map_neg]
  ring

end ArithCoh.Deligne.A06.KTC

namespace ArithCoh.Deligne.A06
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.Archimedean

section chart
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]

/-- **The Kähler trace chart of `X_σ`** (handoff item 4): `b0 = Tr(· ω/dx)`, `b1 = −Tr(· ω/dy)`,
`b01` the localization of `b0`, for any chart with finite torsion-free chart rings. -/
def kaehlerTraceChart : KaehlerTraceChart C σ Ch where
  b0 := KTC.b0 Ch (LC.locCyc0 C.toProjectiveFlatRelativeCurve σ hSmooth Ch)
  b1 := KTC.b1 Ch (LC.locCyc1 C.toProjectiveFlatRelativeCurve σ hSmooth Ch)
  b01 := KTC.b01 Ch (LC.locCyc0 C.toProjectiveFlatRelativeCurve σ hSmooth Ch)
  h0 := KTC.b01_h0 Ch _
  h1 := KTC.b01_h1 Ch _ _

include hSmooth Ch in
/-- **FRR's `ArakelovAlgebraicSerreDualityRank` from `e`, `hSmooth` and a chart.** `e` is FRR's
`omegaAdjKaehlerIso C σ hSmooth`, in FRR's shape. -/
theorem arakelovAlgebraicSerreDualityRank_of_chart
    (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart e (kaehlerTraceChart C σ hSmooth Ch)

end chart
end ArithCoh.Deligne.A06
