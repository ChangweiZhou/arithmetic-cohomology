import RequestProject.Archimedean.OriginalConormalDifferentialSections

/-! The global differential from the actual pulled-back kernel ideal. Its
section formula uses the two canonical adjunction units. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of A)) (i : X ⟶ Y)

def originalIdealDifferential : immersionIdealSheaf i ⟶
    (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj gY.kaehler) where
  val :=
    { app := fun U => by
        obtain ⟨U⟩ := U
        exact ConcreteCategory.ofHom (C := ModuleCat Γ(Y, U))
          (originalIdealDifferentialApp gY i U)
      naturality := by
        intro U V f
        obtain ⟨U⟩ := U
        obtain ⟨V⟩ := V
        ext x
        change originalConormalSectionDerivative gY i V
            (originalImmersionIdealValue i V
              ((immersionIdealSheaf i).presheaf.map f x)) =
          ((Scheme.Modules.pushforward i).obj
            ((Scheme.Modules.pullback i).obj gY.kaehler)).presheaf.map f
            (originalConormalSectionDerivative gY i U
              (originalImmersionIdealValue i U x))
        exact (congrArg (originalConormalSectionDerivative gY i V)
          (originalImmersionIdealValue_restrict i f.unop x).symm).trans
            (originalConormalSectionDerivative_restrict gY i f.unop
              (originalImmersionIdealValue i U x)).symm }

def originalConormalDifferential : immersionConormalSheaf i ⟶
    (Scheme.Modules.pullback i).obj gY.kaehler :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (originalIdealDifferential gY i)

theorem originalConormalDifferential_homEquiv :
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (originalConormalDifferential gY i) = originalIdealDifferential gY i :=
  Equiv.apply_symm_apply _ _

theorem originalConormalDifferential_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (immersionIdealSheaf i) ≫
      (Scheme.Modules.pushforward i).map (originalConormalDifferential gY i) =
        originalIdealDifferential gY i :=
  originalConormalDifferential_homEquiv gY i

theorem originalConormalDifferential_unit_section (U : Y.Opens)
    (x : Γ(immersionIdealSheaf i, U)) :
    (originalConormalDifferential gY i).app (i ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (immersionIdealSheaf i)).app U x) =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).app U
        (gY.kaehlerToSections U
          (OmegaPull.dK gY U (originalImmersionIdealValue i U x))) := by
  exact congrArg
    (fun f : immersionIdealSheaf i ⟶
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj gY.kaehler) =>
      f.app U x) (originalConormalDifferential_unit gY i)

end ArithCoh.Archimedean
