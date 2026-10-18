import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitCore

/-! Original adjunction-unit sections at the five named intermediate sheaves.
Each compatibility lemma concerns exactly one canonical component. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

def localUnit (s : Γ(N, U)) : Γ(localPullback f N U hU hV, ⊤) :=
  unitTop hV.fromSpec ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)
    (by rw [hV.fromSpec_preimage_self])
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)

def compositeUnit (s : Γ(N, U)) : Γ(compositePullback f N U hU hV, ⊤) :=
  unitTop (hV.fromSpec ≫ f) N U
    (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s

def affineCompositeUnit (s : Γ(N, U)) : Γ(affineCompositePullback f N U hU hV, ⊤) :=
  unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U
    (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
      Scheme.Hom.preimage_top]) s

def affineIteratedUnit (s : Γ(N, U)) : Γ(affineIteratedPullback f N U hU hV, ⊤) :=
  unitTop (Spec.map (f.app U)) ((Scheme.Modules.pullback hU.fromSpec).obj N) ⊤ le_top
    (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s)

def targetUnit (s : Γ(N, U)) : Γ(target f N U hU hV, ⊤) :=
  unitTop (Spec.map (f.app U)) (N.restrict hU.fromSpec) ⊤ le_top
    (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N).app ⊤
      (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s))

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
