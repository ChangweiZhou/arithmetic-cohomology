import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.RelativeCanonical.AffineFreeFrameCoordinates
import RequestProject.RelativeCanonical.OriginalFreeFramePullbackUnit
import RequestProject.RelativeCanonical.OriginalPullbackTopSection

/-! PRIVATE SOURCE / UNCOMPILED. Exact existing free-frame projection at
one ORIGINAL arithmetic conormal chart. No replacement frame or coordinate
normalization is supplied. This is the suffix of the actual atlas-unit
application needed by the frozen original adjunction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (k : C.regularImmersion.ι)
local instance : IsClosedImmersion C.embedding := C.closed
local notation "A" => C.regularImmersion
local notation "V" => conormalCover C k
local notation "Q" => (A).quotientRing k
local notation "M" => ModuleCat.of Q ((A).conormal k)
local notation "q" => (A).sourceChartMap k
local notation "e" => (A).conormalSheafFreeIso k
local notation "b" => (A).conormalBasis k

/-- Original affine conormal basis class, pulled by the original source
chart, has exactly its original coordinate vector. -/
theorem originalArithmeticConormalChartBasis_projection
    (v j : Fin C.codimension) :
    ((e).hom ≫ freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j).app ⊤
      (pullbackSectionTop q ((A).quotientConormalSheaf k) ⊤
        (by simp) (tilde.toOpen M ⊤ (b v))) =
      (if v = j then 1 else 0 : Γ((V).toScheme, ⊤)) := by
  let t : tilde M ≅ SheafOfModules.free
      (R := (Spec Q).ringCatSheaf) (Fin C.codimension) :=
    (tilde.functor Q).mapIso (b).repr.toModuleIso ≪≫
      tildeFinsupp (R := Q) (Fin C.codimension)
  let r : M ⟶ ModuleCat.of Q Q :=
    (b).repr.toModuleIso.hom ≫ ModuleCat.ofHom
      (Finsupp.lapply j : (Fin C.codimension →₀ Q) →ₗ[Q] Q)
  have hr : r (b v) = if v = j then 1 else 0 := by
    change (b).repr (b v) j = _
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
  have ht : t.hom ≫ freeSheafProjection (Spec Q).ringCatSheaf C.codimension j =
      (tilde.functor Q).map r ≫ (tildeSelf (R := Q)).hom := by
    simp only [t, r, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
    rw [tildeFinsupp_projection, ← CategoryTheory.Functor.map_comp_assoc]
  have hn : ((tilde.functor Q).map r).app ⊤ (tilde.toOpen M ⊤ (b v)) =
      tilde.toOpen (ModuleCat.of Q Q) ⊤ (r (b v)) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app r ⊤) (b v)
  have hs : (t.hom ≫ freeSheafProjection (Spec Q).ringCatSheaf C.codimension j).app ⊤
      (tilde.toOpen M ⊤ (b v)) = (if v = j then 1 else 0 : Γ(Spec Q, ⊤)) := by
    rw [ht, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [hn]
    rw [hr]
    change tilde.toOpen (ModuleCat.of Q Q) ⊤ (if v = j then (1 : Q) else 0) = _
    rw [tilde_toOpen_self_top]
    split_ifs
    · exact map_one (Scheme.ΓSpecIso Q).inv.hom
    · exact map_zero (Scheme.ΓSpecIso Q).inv.hom
  have hc : ((e).hom ≫ freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j).app
      (q ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((A).quotientConormalSheaf k)).app ⊤ (tilde.toOpen M ⊤ (b v))) =
      (q).app ⊤ (if v = j then 1 else 0 : Γ(Spec Q, ⊤)) := by
    have hu := ConcreteCategory.congr_hom (congrArg (fun z => z.app ⊤)
      (pullbackFreeFrame_projection_unit q t j)) (tilde.toOpen M ⊤ (b v))
    refine hu.trans ?_
    change (q).app ⊤ ((t.hom ≫ freeSheafProjection (Spec Q).ringCatSheaf C.codimension j).app ⊤
      (tilde.toOpen M ⊤ (b v))) = _
    rw [hs]
  refine (pullbackProjection_sectionTop_scalar q ((A).quotientConormalSheaf k)
    ((e).hom ≫ freeSheafProjection (V).toScheme.ringCatSheaf C.codimension j)
      ⊤ _ (tilde.toOpen M ⊤ (b v)) _ hc).trans ?_
  split_ifs
  · exact map_one (Scheme.Hom.appLE q ⊤ ⊤ (by simp)).hom
  · exact map_zero (Scheme.Hom.appLE q ⊤ ⊤ (by simp)).hom

end ArithCoh.Faltings.RiemannRochConstruction
