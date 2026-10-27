import GateAFiniteThetaPolynomialSections
import GateAFiniteThetaLocalizedEvaluation

/-! SOURCE ONLY. Injectivity of the ACTUAL theta-coordinate fraction map.
The input value equations are exactly the constructed A/B/D specifications;
no nonconstancy, density or function-field embedding is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity
open TateCurvesTheta
open GateAFiniteThetaMonomialFamilies GateAFiniteThetaCoordinateSpan
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaPowerCoordinates
open GateAFiniteThetaGeneralPowerCoordinates GateAFiniteThetaPowerFaithfulness
open GateAFiniteThetaPolynomialSections GateAFiniteThetaLocalizedEvaluation
open GateAFiniteThetaActualPowerFractions
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem actual_fractionMap_injective (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) (h12 : (12 : K) ≠ 0)
    (A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (hrel : GateAKernels.TateFraction.clearedRel T.tateCurve A B D = 0) (hD : D ≠ 0)
    (hd : ∀ u : OffOrbit C, evaluationAlg C h12 D u =
      T.theta (-(u.1^m))^2 / C.theta (-u.1)^(m*2))
    (hcoords : ∀ u : OffOrbit C,
      (∀ k : ℤ, (T.q : K)^k * ((u.1^m : Kˣ) : K) ≠ 1) →
      evaluationAlg C h12 A u = T.X (u.1^m)*evaluationAlg C h12 D u ∧
      evaluationAlg C h12 B u = T.Y (u.1^m)*evaluationAlg C h12 D u^2) :
    Function.Injective (GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B D hrel hD) := by
  let g := GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B D hrel hD
  apply (injective_iff_map_eq_zero g).mpr
  intro r hr
  obtain ⟨n,hn,f,hf⟩ := exists_even_polynomialSection T h12 r
  let c : ℤ → K := conv f.1 T.thetaSqFam
  have hc : T.IsWeightFamily (2*(n+1)) (multiplier T^(2*(n+1))) c := by
    have h := f.2.conv T.isWeightFamily_thetaSqFam
    change T.IsWeightFamily (2*n+2) (multiplier T^(2*n)*multiplier T^2) c at h
    rw [← pow_add,show 2*n+2=2*(n+1) by ring] at h
    exact h
  let fs := pullbackEvenSection T C m hm hroot (n+1) c hc
  have hfs : normalizedEvaluation C (m*(2*(n+1))) fs = 0 := by
    funext u
    let v : Kˣ := u.1^m
    have hs := (f.2.conv_hasSum T.isWeightFamily_thetaSqFam v).tsum_eq
    change (∑' j : ℤ, c j*(v : K)^j) =
      (∑' j : ℤ, f.1 j*(v : K)^j)*(∑' j : ℤ, T.thetaSqFam j*(v : K)^j) at hs
    rw [(T.hasSum_thetaSqFam v).tsum_eq] at hs
    have hp := (powerPullback_hasSum c m hm u.1 (hc.summable v).hasSum).tsum_eq
    have hz : (∑' j : ℤ, powerPullback c m j*(u.1 : K)^j)=0 := by
      rw [hp,hs]
      by_cases huD : evaluationAlg C h12 D u=0
      · have ht2 : T.theta (-v)^2=0 := by
          have he := (hd u).symm.trans huD
          exact (div_eq_zero_iff.mp he).resolve_right
            (pow_ne_zero _ (C.theta_neg_ne_zero u.2))
        rw [ht2,mul_zero]
      · have ht : T.theta (-v) ≠ 0 := by
          intro he
          apply huD
          rw [hd,show T.theta (-(u.1^m))=0 from he,zero_pow (by decide : 2 ≠ 0),zero_div]
        have hv := offOrbit_of_theta_neg_ne_zero T v ht
        let v0 : OffOrbit T := ⟨v,hv⟩
        have he := localizedEvaluation_fractionMap T C h12 A B D hrel hD u huD v0
          (hcoords u hv).1 (hcoords u hv).2
        have hpoint := congrArg (fun a : WeierstrassCurve.Affine.CoordinateRing (Curve T) →ₐ[K] K => a r) he
        change localizedEvaluation C h12 D u huD (g r) = pointEvaluation T h12 v0 r at hpoint
        rw [hr,map_zero] at hpoint
        have hnorm := congrFun hf v0
        change (∑' j : ℤ, f.1 j*(v : K)^j)/T.theta (-v)^(2*n) = pointEvaluation T h12 v0 r at hnorm
        rw [← hpoint] at hnorm
        have hzero := (div_eq_zero_iff.mp hnorm).resolve_right (pow_ne_zero _ ht)
        rw [hzero,zero_mul]
    change (∑' j : ℤ, powerPullback c m j*(u.1 : K)^j)/C.theta (-u.1)^(m*(2*(n+1))) = 0
    rw [hz,zero_div]
  have hfs0 : fs=0 := normalizedEvaluation_injective C (m*(2*(n+1))) (by simpa only [map_zero] using hfs)
  have hc0 : c=0 := by
    funext j
    have he := congrFun (congrArg Subtype.val hfs0) (GateAFiniteThetaSourcePower.dilate m j)
    change powerPullback c m (GateAFiniteThetaSourcePower.dilate m j)=0 at he
    rw [powerPullback_at c m hm] at he
    exact he
  apply evaluation_injective T h12
  rw [map_zero]
  change evaluationAlg T h12 r=0
  funext v
  have hs := (f.2.conv_hasSum T.isWeightFamily_thetaSqFam v.1).tsum_eq
  change (∑' j : ℤ, c j*(v.1 : K)^j) =
    (∑' j : ℤ, f.1 j*(v.1 : K)^j)*(∑' j : ℤ, T.thetaSqFam j*(v.1 : K)^j) at hs
  rw [hc0,(T.hasSum_thetaSqFam v.1).tsum_eq] at hs
  simp only [Pi.zero_apply,zero_mul,tsum_zero] at hs
  have hz := (mul_eq_zero.mp hs.symm).resolve_right (pow_ne_zero _ (T.theta_neg_ne_zero v.2))
  have he := congrFun hf v
  change (∑' j : ℤ, f.1 j*(v.1 : K)^j)/T.theta (-v.1)^(2*n) = evaluationAlg T h12 r v at he
  rw [hz,zero_div] at he
  exact he.symm

end Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity
#print axioms Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity.actual_fractionMap_injective

namespace Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Function-field map derived from the actual coefficient injectivity proof,
not assumed as the missing original-normalization input. The original marked
QFieldX/invariant-field/source comparison remains a separate application. -/
noncomputable def actual_functionFieldMap (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) (h12 : (12 : K) ≠ 0)
    (A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C))
    (hrel : GateAKernels.TateFraction.clearedRel T.tateCurve A B D = 0) (hD : D ≠ 0)
    (hd : ∀ u : OffOrbit C, evaluationAlg C h12 D u =
      T.theta (-(u.1^m))^2 / C.theta (-u.1)^(m*2))
    (hcoords : ∀ u : OffOrbit C,
      (∀ k : ℤ, (T.q : K)^k * ((u.1^m : Kˣ) : K) ≠ 1) →
      evaluationAlg C h12 A u = T.X (u.1^m)*evaluationAlg C h12 D u ∧
      evaluationAlg C h12 B u = T.Y (u.1^m)*evaluationAlg C h12 D u^2) :
    (Curve T).FunctionField →ₐ[K] FractionRing (Localization.Away D) := by
  letI : IsDomain (Localization.Away D) := IsLocalization.Away.isDomain _ hD
  let g := GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B D hrel hD
  let gF := (IsScalarTower.toAlgHom K (Localization.Away D)
    (FractionRing (Localization.Away D))).comp g
  have hg : Function.Injective gF :=
    (IsFractionRing.injective (Localization.Away D) (FractionRing (Localization.Away D))).comp
      (actual_fractionMap_injective T C m hm hroot h12 A B D hrel hD hd hcoords)
  exact IsFractionRing.liftAlgHom (K := (Curve T).FunctionField) (g := gF) hg

end Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity
#print axioms Iut.SourceFaithful.GateAFiniteThetaFractionInjectivity.actual_functionFieldMap
