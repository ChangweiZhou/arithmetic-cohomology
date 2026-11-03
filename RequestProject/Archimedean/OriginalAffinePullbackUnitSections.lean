import RequestProject.Archimedean.OriginalConormalKernelNormalization
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Original ideal generators pulled to the actual affine source chart.
The geometric conormal differential sends them to the pullback of their
literal original structural differentials. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)

def originalAffinePullbackUnitSection (M : Y.Modules) (s : Γ(M, U)) :
    Γ(((Scheme.Modules.pullback i).obj M).restrict (hU.preimage i).fromSpec, ⊤) :=
  ((Scheme.Modules.pullback i).obj M).presheaf.map
    (homOfLE (show (hU.preimage i).fromSpec ''ᵁ ⊤ ≤ i ⁻¹ᵁ U by simp)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U s)

variable {k : Type u} [CommRing k] (gY : Y ⟶ Spec (CommRingCat.of k))

theorem originalAffineConormalDifferential_unitSection
    (a : RingHom.ker (i.app U).hom) :
    ((Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
        (originalConormalDifferential gY i)).app ⊤
      (originalAffinePullbackUnitSection i U hU (immersionIdealSheaf i)
        ((originalIdealSectionsIso i U).inv a)) =
    originalAffinePullbackUnitSection i U hU gY.kaehler
      (gY.kaehlerToSections U (OmegaPull.dK gY U (a : Γ(Y, U)))) := by
  let g := (hU.preimage i).fromSpec
  have hV : g ''ᵁ ⊤ ≤ i ⁻¹ᵁ U := by simp [g]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (immersionIdealSheaf i)
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (originalConormalDifferential gY i)).naturality
      (homOfLE hV).op)
    (η.app U ((originalIdealSectionsIso i U).inv a))
  exact hn.trans
    (congrArg (fun x => ((Scheme.Modules.pullback i).obj gY.kaehler).presheaf.map
      (homOfLE hV).op x) (originalConormalDifferential_unit_kernel gY i U a))

end ArithCoh.Archimedean
