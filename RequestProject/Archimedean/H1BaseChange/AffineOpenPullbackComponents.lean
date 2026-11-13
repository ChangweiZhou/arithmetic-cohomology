import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackObjects

/-! The five canonical isomorphisms, with independently fixed endpoints.
The congruence step is generic in an equality; the exported affine-open map
instantiates it with the proved original chart square. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

def restrictToPullback : source f N U hU hV ≅ localPullback f N U hU hV :=
  (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app
    ((Scheme.Modules.pullback f).obj N)

def composePullback : localPullback f N U hU hV ≅ compositePullback f N U hU hV :=
  (Scheme.Modules.pullbackComp hV.fromSpec f).app N

def squarePullback (h : hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec) :
    compositePullback f N U hU hV ≅ affineCompositePullback f N U hU hV :=
  (Scheme.Modules.pullbackCongr h).app N

def decomposePullback :
    affineCompositePullback f N U hU hV ≅ affineIteratedPullback f N U hU hV :=
  (Scheme.Modules.pullbackComp (Spec.map (f.app U)) hU.fromSpec).symm.app N

def pullbackToRestrict : affineIteratedPullback f N U hU hV ≅ target f N U hU hV :=
  (Scheme.Modules.pullback (Spec.map (f.app U))).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app N)

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
