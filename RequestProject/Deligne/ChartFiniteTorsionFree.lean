import RequestProject.Deligne.ChartFinite
import RequestProject.Deligne.ChartTorsionFree
import RequestProject.Deligne.ChartKaehlerTrace

/-!
# A06 M12: chart rings are finite and torsion-free; FRR's statement from `e`, `hSmooth` and a bare chart

* `SchemeP1Chart.finite0/1`: for `X` universally closed and locally of finite type over a field `k`,
  the chart rings of any `SchemeP1Chart` are finite over `k[x]`, `k[y]` (`CF.finite_of_cover`,
  valuative criterion);
* `SchemeP1Chart.torsionFree0/1`: if moreover `X` is smooth of relative dimension one over `k`
  (`k` algebraically closed, characteristic zero), they are torsion-free (`TF.isTorsionFree_of_locally`);
* `arakelovAlgebraicSerreDualityRank_of_schemeChart`: FRR's conclusion from `e`, `hSmooth` and any
  `SchemeP1Chart` of `X_σ`, with no finiteness or torsion-freeness inputs.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.RelativeCanonical
universe u
namespace ArithCoh.Deligne.A06

namespace SchemeP1Chart
variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))
  [UniversallyClosed f] [LocallyOfFiniteType f] (Ch : SchemeP1Chart (baseHom f))

/-- `Γ(U)` is finite over `k[x]`. -/
theorem finite0 : Module.Finite k[X] Ch.A0 :=
  CF.finite_of_cover f Ch.affU Ch.sup inf_le_left inf_le_right le_rfl Ch.x Ch.y Ch.infy.symm Ch.xy

/-- `Γ(V)` is finite over `k[y]`. -/
theorem finite1 : Module.Finite k[X] Ch.A1 :=
  CF.finite_of_cover f Ch.affV (by rw [sup_comm]; exact Ch.sup) inf_le_right inf_le_left
    (le_of_eq (inf_comm _ _)) Ch.y Ch.x Ch.infx.symm (by rw [mul_comm]; exact Ch.xy)

variable [CharZero k] [IsAlgClosed k] [SmoothOfRelativeDimension 1 f]

/-- `Γ(U)` is torsion-free over `k[x]`. -/
theorem torsionFree0 : Module.IsTorsionFree k[X] Ch.A0 :=
  haveI := finite0 f Ch
  TF.isTorsionFree_of_locally (LC.locally_smooth_sec f Ch.affU)

/-- `Γ(V)` is torsion-free over `k[y]`. -/
theorem torsionFree1 : Module.IsTorsionFree k[X] Ch.A1 :=
  haveI := finite1 f Ch
  TF.isTorsionFree_of_locally (LC.locally_smooth_sec f Ch.affV)

end SchemeP1Chart

section chart
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))

include hSmooth Ch in
/-- **FRR's `ArakelovAlgebraicSerreDualityRank` from `e`, `hSmooth` and any `SchemeP1Chart` of
`X_σ`** (finiteness and torsion-freeness of the chart rings are proved, not assumed). -/
theorem arakelovAlgebraicSerreDualityRank_of_schemeChart
    (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) 0) := by
  haveI := complexFibreMap_isProper C.toProjectiveFlatRelativeCurve σ
  haveI := complexFibreMap_smoothOfRelativeDimensionOne C.toProjectiveFlatRelativeCurve σ hSmooth
  haveI := SchemeP1Chart.finite0 (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Ch
  haveI := SchemeP1Chart.finite1 (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Ch
  haveI := SchemeP1Chart.torsionFree0 (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Ch
  haveI := SchemeP1Chart.torsionFree1 (complexFibreMap C.toProjectiveFlatRelativeCurve σ) Ch
  exact arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch e

end chart
end ArithCoh.Deligne.A06
