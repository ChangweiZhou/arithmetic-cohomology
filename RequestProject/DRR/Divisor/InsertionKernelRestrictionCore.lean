module
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.InsertionKernel
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! Actual insertion kernels under coefficient isomorphism and open restriction.
The comparisons are induced by the original adjunction unit squares and canonical
kernel functoriality, avoiding tensor-sheafification infrastructure. -/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.DRR.Divisor

def kernelSquareIso {C : Type*} [Category C] [Abelian C]
    {A B P Q E G H : C}
    (a : A ⟶ B) (b : A ⟶ P) (c : P ⟶ Q) (d : Q ⟶ E) (k : B ⟶ E)
    (p : P ⟶ G) (q : Q ⟶ H) (z : G ⟶ H)
    [IsIso b] [IsIso d] [IsIso k] [IsIso p] [IsIso q]
    (h : a ≫ k = (b ≫ c) ≫ d) (hz : c ≫ q = p ≫ z) :
    kernel a ≅ kernel z :=
  (kernelCompMono a k).symm ≪≫ kernelIsoOfEq h ≪≫
    kernelCompMono (b ≫ c) d ≪≫ kernelIsIsoComp b c ≪≫
    kernel.mapIso c z (asIso p) (asIso q) hz

variable {X D : Scheme.{0}} (ι : D ⟶ X)

/-- A genuine coefficient isomorphism transports the original insertion kernel. -/
def twistDownIsoOfIso {N P : X.Modules} (e : N ≅ P) :
    twistDown ι N ≅ twistDown ι P :=
  kernel.mapIso _ _ e
    ((Scheme.Modules.pullback ι ⋙ Scheme.Modules.pushforward ι).mapIso e)
    (by simpa only [Functor.id_map, Functor.comp_map] using
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.naturality e.hom).symm)

/-- The original kernel restricted to an open is the original restricted
insertion kernel on the actual pullback coefficient. -/
def twistDownRestrictionIso (N : X.Modules) (U : X.Opens) :
    (twistDown ι N).restrict U.ι ≅
      twistDown (ι ∣_ U) ((Scheme.Modules.pullback U.ι).obj N) := by
  let R := Scheme.Modules.restrictFunctor U.ι
  let P := (Scheme.Modules.pullback U.ι).obj N
  let z := (Scheme.Modules.pullbackPushforwardAdjunction (ι ∣_ U)).unit.app P
  have hfac₁ := exists_unit_factor (ι ∣_ U) U.ι ((ι ⁻¹ᵁ U).ι ≫ ι)
    (morphismRestrict_ι ι U) N
  have hfac₂ := exists_unit_factor (ι ⁻¹ᵁ U).ι ι ((ι ⁻¹ᵁ U).ι ≫ ι) rfl N
  let e₁ := Classical.choose hfac₁
  let e₂ := Classical.choose hfac₂
  have he₁ : IsIso e₁ := (Classical.choose_spec hfac₁).1
  have he₂ : IsIso e₂ := (Classical.choose_spec hfac₂).1
  have h₁ := (Classical.choose_spec hfac₁).2
  have h₂ := (Classical.choose_spec hfac₂).2
  haveI := he₁
  haveI := he₂
  let a := R.map ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)
  let b := R.map ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app N)
  let c := R.map ((Scheme.Modules.pushforward U.ι).map z)
  let d := R.map e₁
  let k := R.map ((Scheme.Modules.pushforward ι).map
    ((Scheme.Modules.pullbackPushforwardAdjunction (ι ⁻¹ᵁ U).ι).unit.app
      ((Scheme.Modules.pullback ι).obj N)) ≫ e₂)
  haveI : IsIso b := restrict_unit_open_isIso U N
  haveI : IsIso d := by dsimp [d]; infer_instance
  haveI := restrict_pushforward_unit_isIso U ι ((Scheme.Modules.pullback ι).obj N)
  haveI : IsIso k := by dsimp only [k]; rw [Functor.map_comp]; infer_instance
  have h : a ≫ k = (b ≫ c) ≫ d := by
    have hs := congrArg R.map (h₂.symm.trans h₁)
    simpa only [Functor.map_comp, Category.assoc] using hs
  let ε := (Scheme.Modules.restrictAdjunction U.ι).counit
  have hz : c ≫ ε.app _ = ε.app P ≫ z := by
    simpa only [Functor.comp_map, Functor.id_map] using ε.naturality z
  haveI : ReflectsLimits (Scheme.Modules.toPresheaf U.toScheme) :=
    reflectsLimits_of_reflectsIsomorphisms
  haveI : PreservesLimits (R ⋙ Scheme.Modules.toPresheaf U.toScheme) := by
    change PreservesLimits (Scheme.Modules.toPresheaf X ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat).obj U.ι.opensFunctor.op)
    haveI : PreservesLimits ((Functor.whiskeringLeft _ _ AddCommGrpCat).obj
        U.ι.opensFunctor.op) := whiskeringLeft_preservesLimits U.ι.opensFunctor.op
    exact comp_preservesLimits _ _
  haveI : PreservesLimits R :=
    preservesLimits_of_reflects_of_preserves R (Scheme.Modules.toPresheaf U.toScheme)
  exact PreservesKernel.iso (C := X.Modules) (D := U.toScheme.Modules) R _ ≪≫
    kernelSquareIso a b c d k (ε.app P) (ε.app _) z h hz

/-- An actual frame on the coefficient identifies its restricted insertion
kernel with the restricted kernel of the structure-module unit. -/
def twistDownLocalUnitFrameIso (N : X.Modules) (U : X.Opens)
    (e : N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    (twistDown ι N).restrict U.ι ≅
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf)).restrict U.ι :=
  twistDownRestrictionIso ι N U ≪≫
    twistDownIsoOfIso (ι ∣_ U)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app N).symm ≪≫ e ≪≫
        (ArithCoh.RelativeCanonical.pullbackUnitIso U.ι).symm) ≪≫
    (twistDownRestrictionIso ι (SheafOfModules.unit X.ringCatSheaf) U).symm

end ArithCoh.DRR.Divisor
