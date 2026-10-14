import RequestProject.Parshin.SourceChannelSeventeen.ShadowGroupBridge
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.CycleGeometry.Infinity
open Polynomial
section Identities
variable {R : Type*} [CommRing R]
def denominator (z a : R) := 2-8*z-a
def nx (z : R) := 2*(z+2)^2
def ny (z a : R) := 2*(z+2)*((2*z-5)*denominator z a-4*z*(z+2)^2)

theorem cleared_elliptic_equation (z a : R)
    (h : a*denominator z a=4*z^2*(z+2)^2) :
    (ny z a)^2=(nx z)^3*denominator z a+9*nx z*(denominator z a)^3 := by
  unfold ny nx denominator at *
  linear_combination (a*(-18*z^2-72*z-72)-16*z^4-272*z^3-924*z^2-944*z-112)*h

theorem cleared_x_identity (z a : R)
    (h : a*denominator z a=4*z^2*(z+2)^2) :
    nx z*(2*z^2)=a*denominator z a := by unfold nx; linear_combination -h

theorem cleared_y_identity (z a : R)
    (h : a*denominator z a=4*z^2*(z+2)^2) :
    ny z a*(2*z^3)=((a-8*z^2)*(2*z-1)+20*z^3)*(denominator z a)^2 := by
  unfold ny denominator at *
  linear_combination (a*(2*z-1)+4*z^3+24*z^2-12*z+2)*h
end Identities

/-- The actual X=1 plane-chart ring at the two F43-rational infinity points. -/
def sourcePolynomial : (ZMod 43)[X][X] :=
    (C (21*X)-X^2)^2-C (1-8*X-16*X^3-4*X^4)
abbrev Chart := AdjoinRoot sourcePolynomial
def z : Chart := AdjoinRoot.of sourcePolynomial X
def y : Chart := AdjoinRoot.root sourcePolynomial
def e : Chart := 21*z-y^2
def a : Chart := e+1-4*z
def d : Chart := denominator z a

theorem source_relation : e^2=1-8*z-16*z^3-4*z^4 := by
  have h := AdjoinRoot.eval₂_root sourcePolynomial
  change eval₂ (AdjoinRoot.of sourcePolynomial) (AdjoinRoot.root sourcePolynomial)
    ((C (21*X)-X^2)^2-C (1-8*X-16*X^3-4*X^4))=0 at h
  simp only [eval₂_sub,eval₂_mul,eval₂_one,eval₂_ofNat,eval₂_pow,eval₂_C,eval₂_X,map_sub,map_mul,map_pow,map_one,map_ofNat] at h
  change e^2-(1-8*z-16*z^3-4*z^4)=0 at h
  exact sub_eq_zero.mp h

theorem chart_relation : a*d=4*z^2*(z+2)^2 := by
  simp only [a,d,denominator]
  linear_combination -source_relation

abbrev Local := Localization.Away d
def zL : Local := algebraMap Chart Local z
def aL : Local := algebraMap Chart Local a
def dL : Local := algebraMap Chart Local d
def u : Local := IsLocalization.Away.invSelf d

theorem denominator_inverse : dL*u=1 := IsLocalization.Away.mul_invSelf d

theorem local_relation : aL*denominator zL aL=4*zL^2*(zL+2)^2 := by
  have h := congrArg (algebraMap Chart Local) chart_relation
  simpa [aL,zL,d,denominator,map_ofNat] using h

def xLocal : Local := nx zL*u
def yLocal : Local := ny zL aL*u^2

theorem local_elliptic_equation : yLocal^2=xLocal^3+9*xLocal := by
  have hc := cleared_elliptic_equation zL aL local_relation
  have hu : denominator zL aL*u=1 := by simpa [dL,d,denominator,zL,aL,map_ofNat] using denominator_inverse
  have h3 : (denominator zL aL)^3*u^3=1 := by
    rw [← mul_pow,hu,one_pow]
  have h4 : (denominator zL aL)^4*u^4=1 := by
    rw [← mul_pow,hu,one_pow]
  unfold yLocal xLocal
  linear_combination u^4*hc+(nx zL)^3*u^3*(hu)+9*nx zL*u*(h3)

def baseMap : ZMod 43 →+* Local :=
  (algebraMap Chart Local).comp ((AdjoinRoot.of sourcePolynomial).comp C)

/-- A genuine ring homomorphism from E's affine coordinate ring to the
localized plane chart; Spec gives the actual local quotient morphism. -/
def quotientMap : SourceChannelSeventeen.Bridge.E.toAffine.CoordinateRing →+* Local :=
  AdjoinRoot.lift (eval₂RingHom baseMap xLocal) yLocal (by
    simpa [SourceChannelSeventeen.Bridge.E,WeierstrassCurve.Affine.polynomial,eval₂_pow,eval₂_C,eval₂_X,map_ofNat] using
      sub_eq_zero.mpr local_elliptic_equation)

def quotientMorphism : AlgebraicGeometry.Spec (CommRingCat.of Local) ⟶
    AlgebraicGeometry.Spec (CommRingCat.of SourceChannelSeventeen.Bridge.E.toAffine.CoordinateRing) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom quotientMap)

/-- The pole-free local formulas evaluate to T=(4,-10) at both rational
infinity points (where z=a=0). -/
theorem infinity_coordinates : (nx (0:ZMod 43))/denominator 0 0=4 ∧
    ny (0:ZMod 43) 0/(denominator 0 0)^2=33 := by decide +kernel
end ArithCoh.Parshin.CycleGeometry.Infinity

namespace ArithCoh.Parshin.CycleGeometry.Infinity
open Polynomial

def infinityEval (s : ZMod 43) (hs : s^2=1) : Chart →+* ZMod 43 :=
  AdjoinRoot.lift (evalRingHom 0) s (by
    simp [sourcePolynomial,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,hs])

theorem infinityEval_z (s : ZMod 43) (hs : s^2=1) : infinityEval s hs z=0 := by
  simp [infinityEval,z]
theorem infinityEval_a (s : ZMod 43) (hs : s^2=1) : infinityEval s hs a=0 := by
  simp [infinityEval,a,e,z,y,hs]
theorem infinityEval_d (s : ZMod 43) (hs : s^2=1) : infinityEval s hs d=2 := by
  simp [d,denominator,map_ofNat,infinityEval_z,infinityEval_a]

def infinityLocalEval (s : ZMod 43) (hs : s^2=1) : Local →+* ZMod 43 :=
  Localization.awayLift (infinityEval s hs) d (by
    rw [infinityEval_d]
    exact isUnit_iff_ne_zero.mpr (by decide +kernel))

theorem infinityLocalEval_u (s : ZMod 43) (hs : s^2=1) : infinityLocalEval s hs u=22 := by
  have h := congrArg (infinityLocalEval s hs) denominator_inverse
  have hd : infinityLocalEval s hs dL=2 := by
    unfold infinityLocalEval dL
    rw [IsLocalization.Away.lift_eq,infinityEval_d]
  simp only [map_mul,map_one,hd] at h
  apply mul_left_cancel₀ (by decide +kernel : (2:ZMod 43)≠0)
  exact h.trans (by decide +kernel : (1:ZMod 43)=2*22)

theorem infinityLocalEval_coordinates (s : ZMod 43) (hs : s^2=1) :
    infinityLocalEval s hs xLocal=4 ∧ infinityLocalEval s hs yLocal=33 := by
  have hz : infinityLocalEval s hs zL=0 := by
    unfold infinityLocalEval zL
    rw [IsLocalization.Away.lift_eq,infinityEval_z]
  have ha : infinityLocalEval s hs aL=0 := by
    unfold infinityLocalEval aL
    rw [IsLocalization.Away.lift_eq,infinityEval_a]
  simp [xLocal,yLocal,nx,ny,denominator,map_ofNat,hz,ha,infinityLocalEval_u]
  decide +kernel
end ArithCoh.Parshin.CycleGeometry.Infinity
