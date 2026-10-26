import FaltingsRROriginalAtlasConormalFreeCoordinate
import FaltingsRROriginalGlobalConormalUnit
import RequestProject.RelativeCanonical.OriginalRestrictionFrameCoordinatePullback
import RequestProject.Archimedean.OriginalPullbackUnitNaturality
import RequestProject.RelativeCanonical.RegularSequenceBridge
import RequestProject.RelativeCanonical.ConormalBasis

/-! PRIVATE UNCOMPILED SOURCE. Literal atlas-coordinate inverse equals the
original ideal adjunction-unit section. The global-chart unit application
is a concrete source dependency in GlobalConormalUnit02. All files remain uncompiled. No new frame,
equation, point chart, or normalization premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (k : C.regularImmersion.ι)
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (immersionIdealSheaf C.embedding).IsQuasicoherent :=
  immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion C.embedding
local notation "A" => C.regularImmersion
local notation "U" => (A).U k
local notation "V" => conormalCover C k
local notation "I" => immersionIdealSheaf C.embedding
local notation "F" => immersionConormalSheaf C.embedding
local notation "f₀" => fun v : Fin C.codimension =>
  ((A).equations k).get (Fin.cast ((A).length k).symm v)

/-- Original equation as an element of the SAME affine embedding kernel. -/
def originalArithmeticAtlasEquationIdeal (v : Fin C.codimension) : (A).ideal k :=
  ⟨f₀ v, by
    rw [RegularImmersionAtlas.ideal, ← (A).generates k]
    exact Ideal.subset_span (List.get_mem _ _)⟩

private theorem originalArithmeticAtlasEquation_conormal (v : Fin C.codimension) :
    ((A).ideal k).toCotangent (originalArithmeticAtlasEquationIdeal C k v) =
      (A).conormalBasis k v := by
  have hmpr : ∀ {B ι : Type} [CommRing B] (I₁ J₁ : Ideal B) (_ : I₁ = J₁)
      (hp : Module.Basis ι (B ⧸ I₁) I₁.Cotangent = Module.Basis ι (B ⧸ J₁) J₁.Cotangent)
      (b : Module.Basis ι (B ⧸ J₁) J₁.Cotangent) (w : ι) (x : B) (hxI : x ∈ I₁) (hxJ : x ∈ J₁),
      b w = J₁.toCotangent ⟨x, hxJ⟩ → (Eq.mpr hp b) w = I₁.toCotangent ⟨x, hxI⟩ := by
    intro B ι _ I₁ J₁ h hp b w x hxI hxJ hb
    subst h
    exact hb
  have hmp : ∀ {B ι : Type} [CommRing B] (I₁ J₁ : Ideal B) (_ : I₁ = J₁)
      (hp : Module.Basis ι (B ⧸ I₁) I₁.Cotangent = Module.Basis ι (B ⧸ J₁) J₁.Cotangent)
      (b : Module.Basis ι (B ⧸ I₁) I₁.Cotangent) (w : ι) (x : B) (hxI : x ∈ I₁) (hxJ : x ∈ J₁),
      b w = I₁.toCotangent ⟨x, hxI⟩ → (Eq.mp hp b) w = J₁.toCotangent ⟨x, hxJ⟩ := by
    intro B ι _ I₁ J₁ h hp b w x hxI hxJ hb
    subst h
    exact hb
  symm
  dsimp only [RegularImmersionAtlas.conormalBasis]
  refine hmpr _ _ ((A).generates k).symm _ _ v _ _ ?_ ?_
  · exact Ideal.subset_span (List.get_mem _ _)
  rw [Module.Basis.reindex_apply]
  dsimp only [listConormalBasis]
  refine hmp _ _ ?_ _ _ _ _ ?_ _ ?_
  · rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]
  · exact Ideal.subset_span ⟨_, rfl⟩
  dsimp only [regularConormalBasis]
  rw [Module.Basis.coe_mk]
  rfl

/-- Existing over-site coordinates evaluated on the actual restriction of
an actual section. Only the actual original restriction unit is used. -/
private theorem originalArithmeticConormalFrame_restriction_coordinate
    (s : Γ(F,V)) (j : Fin C.codimension) :
    ((arithmeticConormalFrame C k).hom ≫
      freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j).app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback (V).ι).inv.app F).app ⊤
        (pullbackSectionTop (V).ι F V (by simp) s)) =
      (V).topIso.inv (((conormalCoordinates C k).e V le_rfl) s j) := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback (V).ι).inv.app F
  let t := (arithmeticConormalFrame C k).hom ≫
    freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j
  change (e ≫ t).app ⊤ (pullbackSectionTop (V).ι F V (by simp) s) = _
  rw [pullbackProjection_sectionTop]
  change (V).toScheme.presheaf.map (homOfLE _).op
    (t.app ((V).ι ⁻¹ᵁ V)
      (e.app ((V).ι ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction (V).ι).unit.app F).app V s))) = _
  rw [originalRestrictPullback_unit_section]
  rw [← restrictionFrame_coordinate_app (arithmeticConormalFrame C k) V le_rfl s j]
  change (V).ι.appLE V ⊤ (by simp)
    (((conormalCoordinates C k).e V le_rfl) s j) = _
  have hi : (V).ι.appLE V ⊤ (by simp) = (V).topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    change C.X.presheaf.map _ = C.X.presheaf.map _
    exact congrArg C.X.presheaf.map (Subsingleton.elim _ _)
  rw [hi]

/-- The original inverse coordinate section IS the original pullback-unit
image of its own equation in the actual affine ideal. This is the exact
source section used by the frozen packet; it is not a newly chosen frame. -/
theorem originalArithmeticConormalCoordinate_unit (v : Fin C.codimension) :
    ((conormalCoordinates C k).e V le_rfl).symm (Pi.single v 1) =
      (((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).unit.app I).app U
        ((originalIdealSectionsIso C.embedding U).inv
          (originalArithmeticAtlasEquationIdeal C k v))) := by
  let x := originalArithmeticAtlasEquationIdeal C k v
  let s : Γ(F,V) :=
    (((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).unit.app I).app U
      ((originalIdealSectionsIso C.embedding U).inv x))
  apply ((conormalCoordinates C k).e V le_rfl).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  apply (ConcreteCategory.bijective_of_isIso (V).topIso.inv).1
  have hglobal := originalArithmeticGlobalConormalChart_unit C k x
  have hfree := congrArg
    (fun z => (((A).conormalSheafFreeIso k).hom ≫
      freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j).app ⊤ z) hglobal
  dsimp only [x] at hfree
  rw [originalArithmeticAtlasEquation_conormal] at hfree
  have hleft := originalArithmeticConormalFrame_restriction_coordinate C k s j
  have hright := originalArithmeticConormalChartBasis_projection C k v j
  have hvalue : (V).topIso.inv (((conormalCoordinates C k).e V le_rfl) s j) =
      if v = j then 1 else 0 := by
    rw [← hleft]
    change (((A).globalConormalChartIso k).hom ≫ ((A).conormalSheafFreeIso k).hom ≫
      freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j).app ⊤
        (((Scheme.Modules.restrictFunctorIsoPullback (V).ι).inv.app F).app ⊤
          (pullbackSectionTop (V).ι F V (by simp) s)) = _
    exact hfree.trans hright
  rw [hvalue]
  by_cases hvj : v = j <;> simp [Pi.single_apply,hvj]

end ArithCoh.Faltings.RiemannRochConstruction
