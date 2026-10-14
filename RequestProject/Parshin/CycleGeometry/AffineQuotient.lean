import RequestProject.Parshin.CycleGeometry.InfinityQuotient
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.Affine
open Polynomial

section Identity
variable {R : Type*} [CommRing R]
def first (x e : R) := e+x^2-4*x
def second (x e : R) := (first x e-8)*(2-x)+20
theorem cleared_quotient_equation (x e : R) (h : e^2=x^4-8*x^3-16*x-4) :
    2*(second x e)^2=(first x e)^3+36*first x e := by
  unfold second first
  linear_combination (-e-x^2+4*x+8)*h
theorem quotient_equation (x e t : R) (h : e^2=x^4-8*x^3-16*x-4)
    (ht : 2*t=1) : (second x e*t)^2=(first x e*t)^3+9*(first x e*t) := by
  have hc := cleared_quotient_equation x e h
  linear_combination t^3*hc+(-(second x e)^2*t^2+9*first x e*t*(2*t+1))*ht
theorem second_identity (x e t : R) (ht : 2*t=1) :
    second x e*t=(first x e-8)*(1-x*t)+10 := by
  unfold second
  linear_combination (first x e+2)*ht
end Identity

def sourcePolynomial : (ZMod 43)[X][X] :=
  (C (21*X)-X^2)^2-C (X^4-8*X^3-16*X-4)
abbrev Chart := AdjoinRoot sourcePolynomial
def x : Chart := AdjoinRoot.of sourcePolynomial X
def y : Chart := AdjoinRoot.root sourcePolynomial
def e : Chart := 21*x-y^2
def coefficientMap : ZMod 43 →+* Chart := (AdjoinRoot.of sourcePolynomial).comp C
def half : Chart := coefficientMap 22
def quotientX : Chart := first x e*half
def quotientY : Chart := second x e*half

theorem source_relation : e^2=x^4-8*x^3-16*x-4 := by
  have h := AdjoinRoot.eval₂_root sourcePolynomial
  change eval₂ (AdjoinRoot.of sourcePolynomial) (AdjoinRoot.root sourcePolynomial)
    ((C (21*X)-X^2)^2-C (X^4-8*X^3-16*X-4))=0 at h
  simp only [eval₂_sub,eval₂_mul,eval₂_one,eval₂_ofNat,eval₂_pow,eval₂_C,eval₂_X,
    map_sub,map_mul,map_pow,map_one,map_ofNat] at h
  exact sub_eq_zero.mp h
theorem half_identity : 2*half=1 := by
  have h := congrArg coefficientMap (by decide +kernel : (2:ZMod 43)*22=1)
  simpa only [map_mul,map_ofNat,map_one,half] using h
theorem affine_elliptic_equation : quotientY^2=quotientX^3+9*quotientX :=
  quotient_equation x e half source_relation half_identity

def quotientMap : SourceChannelSeventeen.Bridge.E.toAffine.CoordinateRing →+* Chart :=
  AdjoinRoot.lift (eval₂RingHom coefficientMap quotientX) quotientY (by
    simpa [SourceChannelSeventeen.Bridge.E,WeierstrassCurve.Affine.polynomial,
      eval₂_pow,eval₂_C,eval₂_X,map_ofNat] using sub_eq_zero.mpr affine_elliptic_equation)
def quotientMorphism : AlgebraicGeometry.Spec (CommRingCat.of Chart) ⟶
    AlgebraicGeometry.Spec (CommRingCat.of SourceChannelSeventeen.Bridge.E.toAffine.CoordinateRing) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom quotientMap)

def sourceEval (xx yy : ZMod 43)
    (h : (21*xx-yy^2)^2=xx^4-8*xx^3-16*xx-4) : Chart →+* ZMod 43 :=
  AdjoinRoot.lift (evalRingHom xx) yy (by
    simpa [sourcePolynomial,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X] using sub_eq_zero.mpr h)

theorem evaluated_quotient (xx yy : ZMod 43)
    (h : (21*xx-yy^2)^2=xx^4-8*xx^3-16*xx-4) :
    sourceEval xx yy h quotientX=(21*xx-yy^2+xx^2-4*xx)/2 ∧
    sourceEval xx yy h quotientY=(21*xx-yy^2+xx^2-4*xx-8)*(1-xx/2)+10 := by
  have hh : (22:ZMod 43)=(2:ZMod 43)⁻¹ := by decide +kernel
  constructor
  · simp [quotientX,first,sourceEval,x,e,y,half,coefficientMap,
      map_ofNat,div_eq_mul_inv,← hh]
  · have hs := second_identity xx (21*xx-yy^2) (22:ZMod 43) (by decide +kernel)
    simpa [quotientY,second,first,sourceEval,x,e,y,half,coefficientMap,
      map_ofNat,div_eq_mul_inv,← hh] using hs
end ArithCoh.Parshin.CycleGeometry.Affine
