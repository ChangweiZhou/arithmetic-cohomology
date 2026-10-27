import GateAFiniteThetaModelCoordinateTransport
import GateAFiniteThetaOriginalQFieldMap
import GateAFiniteThetaNativeSourceOpen
import GateAFiniteThetaOriginalMarkedPower

/-! SOURCE ONLY. Assemble an ORIGINAL-coordinate map into the actual theta
source localization, prove injection from the already constructed field map,
and pull back EXACTLY the original multiplication puncture. The final
existence theorem has no supplied g, embedding or model-comparison premise.
Finite/etale/formal-model/all-component/TempObj identification remains owed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open GateAFiniteThetaModelFunctionField GateAFiniteThetaNativeSourceOpen

private theorem evalModelX {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (ev : R →ₐ[k] k) (V : VariableChange k) (x : R) :
    ev (algebraMap k R ((V.u : k)^2)*x+algebraMap k R V.r) =
      (V.u : k)^2*ev x+V.r := by
  simp only [map_add,map_mul,ev.commutes,Algebra.algebraMap_self_apply]

private theorem evalModelY {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (ev : R →ₐ[k] k) (V : VariableChange k) (x y : R) :
    ev (algebraMap k R ((V.u : k)^3)*y+
      algebraMap k R ((V.u : k)^2*V.s)*x+algebraMap k R V.t) =
      (V.u : k)^3*ev y+(V.u : k)^2*V.s*ev x+V.t := by
  simp only [map_add,map_mul,ev.commutes,Algebra.algebraMap_self_apply]

open TateCurvesTheta NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaActualPowerFractions
open GateAFiniteThetaDivisionSourceLift GateAFiniteThetaOriginalQFieldMap
open GateAFiniteThetaOriginalPowerMap GateAFiniteThetaFractionInjectivity GateATateModel
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- Generic record keeps all ring instances fixed before original data are substituted. -/
structure CoordinateWitness {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    (W : WeierstrassCurve k) (markedX markedY : ℕ → k) where
  denominator : S
  denominator_ne_zero : denominator ≠ 0
  coordinateMap : W.toAffine.CoordinateRing →ₐ[k] Localization.Away denominator
  coordinateMap_injective : Function.Injective coordinateMap
  markedEvaluations : ∀ j : ℕ,
    ∃ ev : Localization.Away denominator →ₐ[k] k,
      ev (coordinateMap (GateAKernels.TateFraction.xGen W)) = markedX j ∧
      ev (coordinateMap (GateAKernels.TateFraction.yGen W)) = markedY j

abbrev OriginalCoordinateWitness :=
  CoordinateWitness (S := WeierstrassCurve.Affine.CoordinateRing
    (Curve (divisionSourceParameter h27 D htwo w hb))) (localCurve h27 D w).E
    (fun j => ((modelChange h27 D w hw).u : K h27 D w)^2 *
      (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j) + (modelChange h27 D w hw).r)
    (fun j => ((modelChange h27 D w hw).u : K h27 D w)^3 *
      (localTate h27 D w hw).t.Y (evaluationUnit h27 D htwo w z j) +
      ((modelChange h27 D w hw).u : K h27 D w)^2 * (modelChange h27 D w hw).s *
      (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j) + (modelChange h27 D w hw).t)

include hw z tau htau in
/-- The actual shared witness is constructed, never supplied as a premise. -/
theorem exists_actualOriginalCoordinateWitness : Nonempty (OriginalCoordinateWitness h27 D htwo w hw hb z) := by
  let T := (localTate h27 D w hw).t
  let C := divisionSourceParameter h27 D htwo w hb
  have hroot : C.q^(2*1)=T.q := by
    simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z
  have h12 : (12 : K h27 D w) ≠ 0 := by norm_num
  obtain ⟨A,B,d,hd,hvals⟩ := exists_actual_power_fractions T C 1 (by decide) hroot h12
  let u0 := divisionWitness h27 D htwo w hw hb z tau htau 0
  have hu0 := power_offOrbit T 1 _
    (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau 0)
  have hD : d ≠ 0 := by
    intro hz
    exact (hvals u0 hu0).1 (by simp [hz])
  have hc := clearedRelation_from_values T C h12 2 A B d hD hd (fun u hu => (hvals u hu).2)
  let gT := GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B d hc hD
  have hgT : Function.Injective gT :=
    actual_fractionMap_injective T C 2 (by decide) hroot h12 A B d hc hD hd
      (fun u hu => (hvals u hu).2)
  letI : IsDomain (Localization.Away d) := IsLocalization.Away.isDomain _ hD
  obtain ⟨g,hg,hgx,hgy⟩ := exists_modelCoordinateMap (localCurve h27 D w).E
    (modelChange h27 D w hw) T.tateCurve (modelChange_smul h27 D w hw) gT hgT
  refine ⟨⟨d,hD,g,hg,fun j => ?_⟩⟩
  let u := divisionWitness h27 D htwo w hw hb z tau htau j
  have hu := power_offOrbit T 1 _
    (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j)
  let v : OffOrbit T := ⟨u.1^2,hu⟩
  have hv : v.1=evaluationUnit h27 D htwo w z j :=
    GateANativeThetaOriginalMarkedCoordinate.fixedEllCoordinate_square
      h27 D htwo w z tau htau j
  let ev := GateAFiniteThetaLocalizedEvaluation.localizedEvaluation C h12 d u (hvals u hu).1
  have hs := GateAFiniteThetaLocalizedEvaluation.localizedEvaluation_fractionMap
    T C h12 A B d hc hD u (hvals u hu).1 v (hvals u hu).2.1 (hvals u hu).2.2
  have hpx : GateAFiniteThetaLocalizedEvaluation.pointEvaluation T h12 v
      (GateAKernels.TateFraction.xGen T.tateCurve)=T.X v.1 := by
    change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2)
      (AdjoinRoot.mk _ (Polynomial.C (Polynomial.X : (K h27 D w)[X]))) = _
    rw [AdjoinRoot.evalEval_mk]
    simp [Polynomial.evalEval]
  have hpy : GateAFiniteThetaLocalizedEvaluation.pointEvaluation T h12 v
      (GateAKernels.TateFraction.yGen T.tateCurve)=T.Y v.1 := by
    change AdjoinRoot.evalEval (T.tatePoint_mem' h12 v.2)
      (AdjoinRoot.mk _ (Polynomial.X : Polynomial (Polynomial (K h27 D w)))) = _
    rw [AdjoinRoot.evalEval_mk]
    simp [Polynomial.evalEval]
  have hx : ev (gT (GateAKernels.TateFraction.xGen T.tateCurve)) =
      T.X (evaluationUnit h27 D htwo w z j) := by
    have he := (AlgHom.congr_fun hs (GateAKernels.TateFraction.xGen T.tateCurve)).trans hpx
    simpa only [AlgHom.comp_apply,hv] using he
  have hy : ev (gT (GateAKernels.TateFraction.yGen T.tateCurve)) =
      T.Y (evaluationUnit h27 D htwo w z j) := by
    have he := (AlgHom.congr_fun hs (GateAKernels.TateFraction.yGen T.tateCurve)).trans hpy
    simpa only [AlgHom.comp_apply,hv] using he
  refine ⟨ev,?_,?_⟩
  · exact (congrArg ev hgx).trans
      ((evalModelX ev (modelChange h27 D w hw)
        (gT (GateAKernels.TateFraction.xGen T.tateCurve))).trans
          (congrArg (fun x => ((modelChange h27 D w hw).u : K h27 D w)^2*x+
            (modelChange h27 D w hw).r) hx))
  · have hxy := evalModelY ev (modelChange h27 D w hw)
      (gT (GateAKernels.TateFraction.xGen T.tateCurve))
      (gT (GateAKernels.TateFraction.yGen T.tateCurve))
    have hvals : ((modelChange h27 D w hw).u : K h27 D w)^3 *
        ev (gT (GateAKernels.TateFraction.yGen T.tateCurve)) +
        ((modelChange h27 D w hw).u : K h27 D w)^2 * (modelChange h27 D w hw).s *
        ev (gT (GateAKernels.TateFraction.xGen T.tateCurve)) + (modelChange h27 D w hw).t =
        ((modelChange h27 D w hw).u : K h27 D w)^3 * T.Y (evaluationUnit h27 D htwo w z j) +
        ((modelChange h27 D w hw).u : K h27 D w)^2 * (modelChange h27 D w hw).s *
        T.X (evaluationUnit h27 D htwo w z j) + (modelChange h27 D w hw).t := by
      rw [hx,hy]
    exact (congrArg ev hgy).trans (hxy.trans hvals)

/-- Deterministic classical selection from the internally proved existence. -/
def actualOriginalCoordinateWitness (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) :
    OriginalCoordinateWitness h27 D htwo w hw hb z :=
  Classical.choice (exists_actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau)

include hw z tau htau in
/-- Original existence API, projecting the SAME internally constructed witness. -/
theorem exists_actualOriginalCoordinateMap :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w]
        Localization.Away d, Function.Injective g ∧ ∀ j : ℕ,
        ∃ ev : Localization.Away d →ₐ[K h27 D w] K h27 D w,
          ev (g (GateAKernels.TateFraction.xGen (localCurve h27 D w).E)) =
            ((modelChange h27 D w hw).u : K h27 D w)^2 *
              (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j)+
              (modelChange h27 D w hw).r ∧
          ev (g (GateAKernels.TateFraction.yGen (localCurve h27 D w).E)) =
            ((modelChange h27 D w hw).u : K h27 D w)^3 *
              (localTate h27 D w hw).t.Y (evaluationUnit h27 D htwo w z j)+
            ((modelChange h27 D w hw).u : K h27 D w)^2 *
              (modelChange h27 D w hw).s *
              (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j)+
              (modelChange h27 D w hw).t := by
  let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
  exact ⟨W.denominator,W.denominator_ne_zero,W.coordinateMap,
    W.coordinateMap_injective,W.markedEvaluations⟩

include hw z tau htau in
/-- Actual original native ring into its EXACT PsiSq-localized source open.
All data are assembled internally from original coefficients/common zero;
this asserts no finiteness, model isomorphism, graph quotient or TempObj. -/
theorem exists_actualNativeSourceOpen :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w]
        Localization.Away d, Function.Injective g ∧
        g (ActualOriginalThetaDivisionChartIso.sElem
          (localCurve h27 D w).E (localCurve h27 D w).level) ≠ 0 ∧
        Nontrivial (SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g) ∧
        ∃ f : (nativeAffine h27 D w).R →ₐ[K h27 D w]
          SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g,
          Function.Injective f := by
  let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
  let d := W.denominator
  have hd : d ≠ 0 := W.denominator_ne_zero
  let g := W.coordinateMap
  have hg : Function.Injective g := W.coordinateMap_injective
  have hmark := W.markedEvaluations
  have hq := originalPuncture_ne_zero (localCurve h27 D w).E
    (localCurve h27 D w).level g hg
  letI : IsDomain (Localization.Away d) := IsLocalization.Away.isDomain _ hd
  letI : IsDomain (SourcePuncturedRing (localCurve h27 D w).E
      (localCurve h27 D w).level g) := IsLocalization.Away.isDomain _ hq
  exact ⟨d,hd,g,hg,hq,inferInstance,nativeSourceOpenMap h27 D w g,
    nativeSourceOpenMap_injective h27 D w g hg⟩


end Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.exists_actualOriginalCoordinateMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.exists_actualNativeSourceOpen



#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.actualOriginalCoordinateWitness

#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.exists_actualOriginalCoordinateWitness
