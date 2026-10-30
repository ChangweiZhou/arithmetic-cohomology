import FaltingsRRActualConormalEquationCoordinates

/-! Narrow private original equation/conormal-frame normalization bodies from checked b461. No legacy/full owner imports or replacements. Exact final consumer: original residue quotient overlap, global trace-dual lattice and finite norm in intrinsic arithmetic-surface Faltings–RR. -/

/-! Source body selection: RequestProject/SerreLambda/ExtIdealRestriction.lean -/


/-! Naturality of the actual ideal-section comparison under open restriction.
The comparison is fixed by the genuine sheaf kernel inclusion. No affine or
quasicoherence hypothesis is required for this first geometric square. -/


noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)


private theorem idealSectionsIso_hom_inclusion (U : Y.Opens) :
    (idealSectionsIso i U).hom ≫
        ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype =
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map (immersionIdealInclusion i) := by
  dsimp only [idealSectionsIso, Iso.trans_hom]
  rw [Category.assoc]
  erw [ModuleCat.kernelIsoKer_hom_ker_subtype]
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rfl


private theorem idealSectionsIso_val (U : Y.Opens) (x : Γ(immersionIdealSheaf i, U)) :
    ((idealSectionsIso i U).hom x).val = (immersionIdealInclusion i).val.app (op U) x :=
by
  simpa only [ModuleCat.comp_apply] using
    (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (idealSectionsIso_hom_inclusion i U)) x)


private theorem idealSectionsIso_restriction {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(immersionIdealSheaf i, U)) :
    ((idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op x)).val =
      Y.presheaf.map (homOfLE h).op (((idealSectionsIso i U).hom x).val) := by
  rw [idealSectionsIso_val, idealSectionsIso_val]
  exact PresheafOfModules.naturality_apply (immersionIdealInclusion i).val (homOfLE h).op x


private theorem idealSectionsIso_restriction_inv {U V : Y.Opens} (h : V ≤ U)
    (x : RingHom.ker (i.app U).hom) :
    ((idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op
          ((idealSectionsIso i U).inv x))).val =
      Y.presheaf.map (homOfLE h).op x.val := by
  rw [idealSectionsIso_restriction, Iso.inv_hom_id_apply]

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtConormalTensorRestriction.lean -/


/-! The actual ambient restriction carries the actual embedding kernel into
the new kernel. On pure tensors, the existing tensor/conormal identification
commutes with the resulting actual Ideal.mapCotangent map. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)


private theorem immersionKernel_restriction_le {U V : Y.Opens} (h : V ≤ U) :
    RingHom.ker (i.app U).hom ≤
      (RingHom.ker (i.app V).hom).comap (Y.presheaf.map (homOfLE h).op).hom := by
  intro r hr
  let x : RingHom.ker (i.app U).hom := ⟨r, hr⟩
  let y := (idealSectionsIso i V).hom
    ((immersionIdealSheaf i).presheaf.map (homOfLE h).op ((idealSectionsIso i U).inv x))
  have hy : y.val = (Y.presheaf.map (homOfLE h).op).hom r :=
    idealSectionsIso_restriction_inv i h x
  change (Y.presheaf.map (homOfLE h).op).hom r ∈ RingHom.ker (i.app V).hom
  rw [← hy]
  exact y.property

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtIdealBaseChange.lean -/


/-! The actual ambient restriction on the actual kernel ideals, its genuine
tensor linearization, and the induced map between the existing tilde models.
The sheaf map's unit is proved to be the actual kernel restriction. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)


private def idealKernelCoeffMap :
    RingHom.ker (i.app U).hom →ₛₗ[(Y.presheaf.map (homOfLE h).op).hom]
      RingHom.ker (i.app V).hom where
  toFun x := ⟨(Y.presheaf.map (homOfLE h).op).hom x.val,
    immersionKernel_restriction_le i h x.property⟩
  map_add' x y := Subtype.ext ((Y.presheaf.map (homOfLE h).op).hom.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((Y.presheaf.map (homOfLE h).op).hom.map_mul r x.val)


end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtGlobalConormalRestriction.lean -/


/-! The actual conormal class section comes from the original pullback unit
I → i_*i^*I. Its restriction square is a square of the existing sheaf map,
before imposing affine coordinates or choosing an equation basis. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)


private def immersionConormalClassSection (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) : Γ(immersionConormalSheaf i, i ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (immersionIdealSheaf i)).app U ((idealSectionsIso i U).inv x)


private theorem immersionConormalClassSection_restriction {U V : Y.Opens}
    (h : V ≤ U) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i V (idealKernelCoeffMap i h x) =
      (immersionConormalSheaf i).presheaf.map
        (homOfLE (i.preimage_mono h)).op (immersionConormalClassSection i U x) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (immersionIdealSheaf i)
  have hx : (idealSectionsIso i V).inv (idealKernelCoeffMap i h x) =
      (immersionIdealSheaf i).presheaf.map (homOfLE h).op
        ((idealSectionsIso i U).inv x) := by
    apply (idealSectionsIso i V).toLinearEquiv.injective
    change (idealSectionsIso i V).hom
        ((idealSectionsIso i V).inv (idealKernelCoeffMap i h x)) =
      (idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op
          ((idealSectionsIso i U).inv x))
    rw [Iso.inv_hom_id_apply]
    apply Subtype.ext
    exact (idealSectionsIso_restriction_inv i h x).symm
  change η.app V ((idealSectionsIso i V).inv (idealKernelCoeffMap i h x)) = _
  rw [hx]
  exact PresheafOfModules.naturality_apply η.val (homOfLE h).op
    ((idealSectionsIso i U).inv x)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtConormalClassAlgebra.lean -/


/-! The original geometric conormal class map is semilinear for the actual
map on structure-sheaf sections. These laws retain its original definition. -/


noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y)


private def immersionConormalClassMap (U : Y.Opens) :
    RingHom.ker (i.app U).hom →ₛₗ[(i.app U).hom]
      Γ(immersionConormalSheaf i, i ⁻¹ᵁ U) where
  toFun := immersionConormalClassSection i U
  map_add' x y := by
    unfold immersionConormalClassSection
    rw [map_add, map_add]
  map_smul' r x := by
    unfold immersionConormalClassSection
    rw [map_smul, Scheme.Modules.Hom.app_smul]
    rfl

@[simp] private theorem immersionConormalClassMap_apply (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassMap i U x = immersionConormalClassSection i U x := rfl


private theorem immersionConormalClassSection_smul (U : Y.Opens)
    (r : Γ(Y, U)) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (r • x) =
      (i.app U).hom r • immersionConormalClassSection i U x :=
  (immersionConormalClassMap i U).map_smulₛₗ r x

private theorem immersionConormalClassSection_add (U : Y.Opens)
    (x y : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (x + y) =
      immersionConormalClassSection i U x + immersionConormalClassSection i U y :=
  (immersionConormalClassMap i U).map_add x y


private theorem immersionConormalClassSection_sum_smul (U : Y.Opens) {n : ℕ}
    (r : Fin n → Γ(Y, U)) (x : Fin n → RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U (∑ b, r b • x b) =
      ∑ b, (i.app U).hom (r b) • immersionConormalClassSection i U (x b) := by
  change immersionConormalClassMap i U (∑ b, r b • x b) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact immersionConormalClassSection_smul i U (r b) (x b)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtAffineSectionCoordinates.lean -/


/-!
# Actual affine chart section coordinates

The two affine Spec models are identified with the sections of the original
module sheaf by the existing affineOpenSectionsLinearIso. The geometric unit
and the canonical restriction-composition maps induce the original presheaf
restriction, with its actual restriction-of-scalars action.
-/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {Y : Scheme.{u}} (M : Y.Modules)


private def affineSpecSectionsIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj (M.restrict hU.fromSpec) ≅
      ModuleCat.of Γ(Y, U) Γ(M, U) :=
  (moduleSpecΓFunctor (R := Γ(Y, U))).mapIso
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M) ≪≫
    ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU


private theorem affineSpecSectionsIso_forget (U : Y.Opens) (hU : IsAffineOpen U) :
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map (affineSpecSectionsIso M U hU).hom =
      M.presheaf.map (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op := by
  change M.presheaf.map (eqToHom (show U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤) =
      hU.fromSpec ''ᵁ ⊤ by simp only [IsAffineOpen.fromSpec, Scheme.Hom.comp_image])).op ≫
    (M.restrict U.ι).presheaf.map
      (eqToHom (show (⊤ : U.toScheme.Opens) = hU.isoSpec.inv ''ᵁ ⊤ by simp)).op ≫
    M.presheaf.map (eqToHom U.ι_image_top.symm).op = _
  rw [Scheme.Modules.restrict_map, ← M.presheaf.map_comp, ← M.presheaf.map_comp]
  congr 1


private theorem affineSpecSectionsIso_apply (U : Y.Opens) (hU : IsAffineOpen U)
    (x : Γ(M.restrict hU.fromSpec, ⊤)) :
    (affineSpecSectionsIso M U hU).hom x =
      M.presheaf.map (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op x :=
  ConcreteCategory.congr_hom (affineSpecSectionsIso_forget M U hU) x

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtGlobalConormalCoordinates.lean -/


/-! The actual affine-chart pullback unit in the original section coordinates.
This is the source-chart input for evaluating the global conormal class map. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda

universe u
variable {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U)


private theorem affineSpecSectionsIso_inv_forget :
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map (affineSpecSectionsIso M U hU).inv =
      M.presheaf.map (eqToHom (show hU.fromSpec ''ᵁ ⊤ = U by simp)).op := by
  let F := forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat
  let e := affineSpecSectionsIso M U hU
  apply (cancel_mono (F.map e.hom)).mp
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [affineSpecSectionsIso_forget, ← M.presheaf.map_comp]
  symm
  exact (congrArg M.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
    (M.presheaf.map_id _)


private theorem affinePullbackUnit_originalSections :
    ((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U ≫
      ((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
        (eqToHom hU.fromSpec_preimage_self.symm).op =
      (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
          (affineSpecSectionsIso M U hU).inv ≫
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app M).app ⊤ := by
  let g := hU.fromSpec
  let e := (Scheme.Modules.restrictFunctorIsoPullback g).app M
  have hu := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj M) => k.app U)
    (pullbackUnit_restrict g M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hu
  rw [← hu, Category.assoc]
  have hn := e.hom.mapPresheaf.naturality
    (eqToHom hU.fromSpec_preimage_self.symm).op
  change (M.restrict g).presheaf.map
      (eqToHom hU.fromSpec_preimage_self.symm).op ≫ e.hom.app ⊤ =
    e.hom.app (g ⁻¹ᵁ U) ≫ ((Scheme.Modules.pullback g).obj M).presheaf.map
      (eqToHom hU.fromSpec_preimage_self.symm).op at hn
  simp only [e, Iso.app_hom, g] at hn
  rw [← hn, ← Category.assoc]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrict_map,
    ← M.presheaf.map_comp, affineSpecSectionsIso_inv_forget]
  exact congrArg (fun k => M.presheaf.map k ≫ e.hom.app ⊤) (Subsingleton.elim _ _)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtGlobalConormalClassTransport.lean -/


/-! A section-level equation for the original class definition, and its
transport through an abstract chart. The concrete chart is never unfolded. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u


private theorem immersionConormalClassSection_eq_unit {X Y : Scheme.{u}}
    (i : X ⟶ Y) (U : Y.Opens) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i U x =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (immersionIdealSheaf i)).app U ((idealSectionsIso i U).inv x) := rfl


private theorem affineChartGenerator_transport {X Y : Scheme.{u}}
    (i : X ⟶ Y) (U : Y.Opens) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (F : X.Modules) (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (e : F.restrict hV.fromSpec ≅ P)
    (s : Γ(F, i ⁻¹ᵁ U)) {t : Γ(F, i ⁻¹ᵁ U)} (z : Γ(P, ⊤))
    (hraw : e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv t) = z)
    (hs : s = t) :
    e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv s) = z :=
  (congrArg
    (fun q : Γ(F, i ⁻¹ᵁ U) =>
      e.hom.app ⊤ ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv q)) hs).trans hraw

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtAffineTildeUnit.lean -/


/-! The specific existing affine tilde/pullback comparison sends the actual
composite geometric unit to the actual tensor unit. This fixes its coefficient
map without introducing a new affine comparison or a coherence assumption. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {B A : CommRingCat.{u}} (φ : B ⟶ A) (M : ModuleCat.{u} B)


private def affineTildeGeometricUnit :
    M ⟶ (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).obj
      ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) :=
  (tilde.adjunction (R := B)).unit.app M ≫
    (moduleSpecΓFunctor (R := B)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)) ≫
    (affinePushforwardSectionsNatIso φ).hom.app
      ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M))


private theorem affineTildeGeometricUnit_eq :
    affineTildeGeometricUnit φ M =
      (((tilde.adjunction (R := B)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
          (affinePushforwardSectionsNatIso φ)).unit.app M := by
  simp [affineTildeGeometricUnit, Adjunction.ofNatIsoRight,
    Adjunction.mkOfHomEquiv, Adjunction.comp_unit_app, Adjunction.homEquiv,
    Adjunction.equivHomsetRightOfNatIso, Category.assoc]


private theorem affineTildePullbackIso_unit :
    affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
          ((affineTildePullbackIso φ).hom.app M) ≫
        (ModuleCat.restrictScalars φ.hom).map
          (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv =
      (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M := by
  rw [affineTildeGeometricUnit_eq, ← Category.assoc]
  rw [show affineTildePullbackIso φ =
    (((tilde.adjunction (R := B)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
          (affinePushforwardSectionsNatIso φ)).leftAdjointUniq
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := A))) from rfl]
  rw [Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.comp_unit_app]
  change ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).hom) ≫
      (ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv = _
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl


private theorem affineTildePullbackIso_unit_apply (x : M) :
    ((ModuleCat.restrictScalars φ.hom).map
        (tilde.isoTop ((ModuleCat.extendScalars φ.hom).obj M)).inv)
      (((moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map
          ((affineTildePullbackIso φ).hom.app M)) (affineTildeGeometricUnit φ M x)) =
      (1 : A) ⊗ₜ[B,φ.hom] x := by
  simpa only [ModuleCat.comp_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using
      (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (affineTildePullbackIso_unit φ M)) x)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtIdealAffineUnit.lean -/


/-! The existing affine ideal tilde comparison is the adjoint of the actual
section-to-kernel identification. This identifies its map on the tilde unit
and makes it usable in the concrete chart-restriction square. -/


noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]


private def idealAffineSectionsIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj
      ((immersionIdealSheaf i).restrict hU.fromSpec) ≅
      ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) :=
  (moduleSpecΓFunctor (R := Γ(Y, U))).mapIso
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app (immersionIdealSheaf i)) ≪≫
    ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso (immersionIdealSheaf i) U hU ≪≫
    idealSectionsIso i U


private theorem idealAffineTildeIso_unit (U : Y.Opens) (hU : IsAffineOpen U) :
    (tilde.adjunction (R := Γ(Y, U))).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, U))).map (idealAffineTildeIso i U hU).inv =
        (idealAffineSectionsIso i U hU).inv := by
  let M := immersionIdealSheaf i
  let F := (M.restrict U.ι).restrict hU.isoSpec.inv
  let a := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M
  let e := ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU ≪≫ idealSectionsIso i U
  let G := moduleSpecΓFunctor (R := Γ(Y, U))
  let adj := tilde.adjunction (R := Γ(Y, U))
  change adj.unit.app _ ≫ G.map ((tilde.functor Γ(Y, U)).map e.inv ≫
      F.fromTildeΓ ≫ a.inv) = e.inv ≫ G.map a.inv
  rw [Functor.map_comp, Functor.map_comp]
  have hn := adj.unit.naturality e.inv
  change e.inv ≫ adj.unit.app _ =
    adj.unit.app _ ≫ G.map ((tilde.functor Γ(Y, U)).map e.inv) at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  have ht := adj.right_triangle_components F
  change adj.unit.app _ ≫ G.map F.fromTildeΓ = 𝟙 _ at ht
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (fun k : G.obj F ⟶ G.obj F => e.inv ≫ k ≫ G.map a.inv) ht


private theorem idealAffineTildeIso_unit_coordinates (U : Y.Opens) (hU : IsAffineOpen U) :
    (tilde.adjunction (R := Γ(Y, U))).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, U))).map (idealAffineTildeIso i U hU).inv ≫
        (idealAffineSectionsIso i U hU).hom = 𝟙 _ := by
  rw [← Category.assoc, idealAffineTildeIso_unit, Iso.inv_hom_id]

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtAffineConormalUnit.lean -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
private def conormalClassHom {B : Type} [CommRing B] (I : Ideal B) :
    ModuleCat.of B I ⟶ (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
      (ModuleCat.of (B ⧸ I) I.Cotangent) :=
  ModuleCat.semilinearMapAddEquiv _ _ _
    (show I →ₛₗ[Ideal.Quotient.mk I] I.Cotangent from
      { toFun := I.toCotangent
        map_add' := I.toCotangent.map_add
        map_smul' := fun r x => by
          rw [I.toCotangent.map_smul]
          exact (algebraMap_smul (B ⧸ I) r (I.toCotangent x)).symm })


private theorem affineIdealPullbackConormalIso_hom {B : Type} [CommRing B] (I : Ideal B) :
    (affineIdealPullbackConormalIso I).hom =
      (affineTildePullbackIso (CommRingCat.ofHom (Ideal.Quotient.mk I))).hom.app
          (ModuleCat.of B I) ≫
        (tilde.functor (CommRingCat.of (B ⧸ I))).map
          (quotientTensorConormalEquivOverQuotient I).toModuleIso.hom := rfl

private theorem conormalTildeIsoTop_naturality {R : CommRingCat.{0}}
    {M N : ModuleCat R} (a : M ⟶ N) :
    (moduleSpecΓFunctor (R := R)).map ((tilde.functor R).map a) ≫ (tilde.isoTop N).inv =
      (tilde.isoTop M).inv ≫ a :=
  (tilde.toTildeΓNatIso (R := R)).inv.naturality a


private theorem affineIdealPullbackConormalIso_unit {B : Type} [CommRing B]
    (I : Ideal B) :
    affineTildeGeometricUnit (CommRingCat.ofHom (Ideal.Quotient.mk I))
        (ModuleCat.of B I) ≫
      (moduleSpecΓFunctor (R := CommRingCat.of (B ⧸ I)) ⋙ ModuleCat.restrictScalars
        (Ideal.Quotient.mk I)).map (affineIdealPullbackConormalIso I).hom ≫
      (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map
        (tilde.isoTop (R := CommRingCat.of (B ⧸ I)) (ModuleCat.of (B ⧸ I) I.Cotangent)).inv =
      conormalClassHom I := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let K := ModuleCat.of B I
  let T := (ModuleCat.extendScalars q.hom).obj K
  let C := ModuleCat.of (B ⧸ I) I.Cotangent
  let e : T ≅ C := (quotientTensorConormalEquivOverQuotient I).toModuleIso
  let F := ModuleCat.restrictScalars q.hom
  let G := moduleSpecΓFunctor (R := CommRingCat.of (B ⧸ I))
  have hn := conormalTildeIsoTop_naturality e.hom
  rw [affineIdealPullbackConormalIso_hom]
  rw [Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp, hn, Functor.map_comp]
  trans (ModuleCat.extendRestrictScalarsAdj q.hom).unit.app K ≫ F.map e.hom
  · simpa only [Functor.comp_map, Category.assoc] using
      congrArg (fun a => a ≫ F.map e.hom) (affineTildePullbackIso_unit q K)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change quotientTensorConormalEquiv I (1 ⊗ₜ[B] x) = I.toCotangent x
    exact (quotientTensorConormalEquiv_generator I 1 x).trans (by simp)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtSourceConormalUnit.lean -/


/-! Evaluation of the existing source-ring conormal comparison on its actual
pullback unit.  The comparison is the original one for the surjective ring map. -/


noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical


private theorem pullbackUnit_factor_top {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : p = f ≫ g)
    (M : Z.Modules) (N : Y.Modules) (a : (Scheme.Modules.pullback g).obj M ⟶ N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ ≫
      ((Scheme.Modules.pullback f).map a).app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
      a.app ⊤ ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ := by
  subst p
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app]
  have hu := pullbackUnit_comp_inv_app f g M (⊤ : Z.Opens)
  have hn := congrArg (fun k : (Scheme.Modules.pullback g).obj M ⟶
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj N) => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top] at hn
  calc
    _ = (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)).app ⊤) ≫
          ((Scheme.Modules.pullback f).map a).app ⊤ := by
        simpa only [Category.assoc] using
          congrArg (fun k => k ≫ ((Scheme.Modules.pullback f).map a).app ⊤) hu.symm
    _ = _ := by rw [Category.assoc, ← hn]


private theorem pullbackUnit_factorIso_top {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : p = f ≫ g)
    (M : Z.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ≅ N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp f g).symm.app M ≪≫
        (Scheme.Modules.pullback f).mapIso e).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
      e.hom.app ⊤ ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ := by
  simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, Category.assoc] using
      pullbackUnit_factor_top f g p h M N e.hom


private theorem affineSourceConormalIso_unit_top {B A : CommRingCat.{0}}
    (φ : B ⟶ A) (hφ : Function.Surjective φ.hom) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤ ≫
        (affineSourceConormalIso φ hφ).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))))).unit.app
        (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤ ≫
      (affineIdealPullbackConormalIso (RingHom.ker φ.hom)).hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))).unit.app
          (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom)
            (RingHom.ker φ.hom).Cotangent))).app ⊤ := by
  exact pullbackUnit_factorIso_top
    (X := Spec A) (Y := Spec (CommRingCat.of (B ⧸ RingHom.ker φ.hom))) (Z := Spec B)
    (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))))
    (Spec.map φ) (affineQuotient_spec_factor φ hφ)
    (tilde (ModuleCat.of B (RingHom.ker φ.hom)))
    (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent))
    (affineIdealPullbackConormalIso (RingHom.ker φ.hom))

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtSourceConormalGenerators.lean -/


/-! The actual source-ring conormal chart comparison on an ideal generator. -/


noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical


private theorem sourceUnit_generator_of_unit_square {B C A : CommRingCat.{0}}
    (q : B ⟶ C) (μ : C ⟶ A) (φ : B ⟶ A)
    (M : ModuleCat B) (N : ModuleCat C)
    (c : (Scheme.Modules.pullback (Spec.map q)).obj (tilde M) ⟶ tilde N)
    (e : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶
      (Scheme.Modules.pullback (Spec.map μ)).obj (tilde N))
    (k₀ : M ⟶ (ModuleCat.restrictScalars q.hom).obj N)
    (he : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde M)).app ⊤ ≫ e.app ⊤ =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤ ≫ c.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
        (tilde N)).app ⊤)
    (hc : affineTildeGeometricUnit q M ≫
      (moduleSpecΓFunctor (R := C) ⋙ ModuleCat.restrictScalars q.hom).map c ≫
      (ModuleCat.restrictScalars q.hom).map (tilde.isoTop (R := C) N).inv = k₀)
    (x : M) :
    e.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤) ((tilde.isoTop (R := C) N).hom (k₀ x)) := by
  have hx := ConcreteCategory.congr_hom hc x
  change (tilde.isoTop (R := C) N).inv
    (c.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
      (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x))) = k₀ x at hx
  have hg : c.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
      (tilde.isoTop (R := C) N).hom (k₀ x) := by
    apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := C) N).inv).1
    simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using hx
  have hs := ConcreteCategory.congr_hom he ((tilde.isoTop (R := B) M).hom x)
  change e.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤)
      (c.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x))) at hs
  exact hs.trans (congrArg
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤) hg)


private theorem affineSourceConormalIso_generator {B A : CommRingCat.{0}}
    (φ : B ⟶ A) (hφ : Function.Surjective φ.hom) (x : RingHom.ker φ.hom) :
    (affineSourceConormalIso φ hφ).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤)
          ((tilde.isoTop (ModuleCat.of B (RingHom.ker φ.hom))).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))).unit.app
        (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom)
          (RingHom.ker φ.hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (B ⧸ RingHom.ker φ.hom))
        (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent)).hom
          ((RingHom.ker φ.hom).toCotangent x)) := by
  exact sourceUnit_generator_of_unit_square
    (B := B) (C := CommRingCat.of (B ⧸ RingHom.ker φ.hom)) (A := A)
    (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom)))
    (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom) φ
    (ModuleCat.of B (RingHom.ker φ.hom))
    (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent)
    (affineIdealPullbackConormalIso (RingHom.ker φ.hom)).hom
    (affineSourceConormalIso φ hφ).hom (conormalClassHom (RingHom.ker φ.hom))
    (affineSourceConormalIso_unit_top φ hφ)
    (affineIdealPullbackConormalIso_unit (RingHom.ker φ.hom)) x

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtGlobalConormalChartUnitCore.lean -/


/-! The original global conormal chart comparison on its actual class sections.
All geometric unit calculations are made over abstract schemes before the
single specialization to the existing affine chart isomorphism. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical


private theorem pullbackUnit_chartIso_top
    {S T X Y : Scheme.{0}}
    (i : X ⟶ Y) (g : S ⟶ X) (p : S ⟶ T) (q : T ⟶ Y)
    [IsOpenImmersion g] [IsOpenImmersion q]
    (h : g ≫ i = p ≫ q)
    (M : Y.Modules) (N : T.Modules) (P : S.Modules)
    (e : M.restrict q ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P)
    (U : Y.Opens)
    (hg : g ⁻¹ᵁ (i ⁻¹ᵁ U) = ⊤)
    (hq : q ⁻¹ᵁ U = ⊤) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pullback i).obj M)).app (i ⁻¹ᵁ U) ≫
      ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback i).obj M)).presheaf.map
          (eqToHom hg.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app
        ((Scheme.Modules.pullback i).obj M)).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).app
          ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackComp g i).app M ≪≫
        (Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp p q).symm.app M ≪≫
        (Scheme.Modules.pullback p).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback q).symm.app M ≪≫ e) ≪≫
        a).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U ≫
      ((Scheme.Modules.pullback q).obj M).presheaf.map
        (eqToHom hq.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
      a.hom.app ⊤ := by
  let F : X.Modules := (Scheme.Modules.pullback i).obj M
  let G : S.Modules := (Scheme.Modules.pullback g).obj F
  let H : S.Modules := (Scheme.Modules.pullback (g ≫ i)).obj M
  let J : S.Modules := (Scheme.Modules.pullback (p ≫ q)).obj M
  let Q : T.Modules := (Scheme.Modules.pullback q).obj M
  let R : S.Modules := (Scheme.Modules.pullback p).obj Q
  let L : S.Modules := (Scheme.Modules.pullback p).obj N
  let c : G ⟶ H := (Scheme.Modules.pullbackComp g i).hom.app M
  let d : H ⟶ J := (Scheme.Modules.pullbackCongr h).hom.app M
  let b : J ⟶ R := (Scheme.Modules.pullbackComp p q).inv.app M
  let β : Q ⟶ N := (Scheme.Modules.restrictFunctorIsoPullback q).inv.app M ≫ e.hom
  let ui := ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U
  let ug := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (i ⁻¹ᵁ U)
  let ugi := ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M).app U
  let upq := ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app M).app U
  let uq := ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U
  let upQ : Q ⟶ (Scheme.Modules.pushforward p).obj R :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app Q
  let upN : N ⟶ (Scheme.Modules.pushforward p).obj L :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N
  have hgi : (g ≫ i) ⁻¹ᵁ U = ⊤ := by
    simpa only [Scheme.Hom.comp_preimage] using hg
  have hpq : (p ≫ q) ⁻¹ᵁ U = ⊤ := by
    simp only [Scheme.Hom.comp_preimage, hq, Scheme.Hom.preimage_top]
  let tG := G.presheaf.map (eqToHom hg.symm).op
  let tH := H.presheaf.map (eqToHom hgi.symm).op
  let tJ := J.presheaf.map (eqToHom hpq.symm).op
  let tR := R.presheaf.map (eqToHom hpq.symm).op
  let tQ := Q.presheaf.map (eqToHom hq.symm).op
  have hc : tG ≫ c.app ⊤ = c.app ((g ≫ i) ⁻¹ᵁ U) ≫ tH :=
    c.mapPresheaf.naturality (eqToHom hgi.symm).op
  have hu₁ : ui ≫ ug ≫ tG ≫ c.app ⊤ = ugi ≫ tH := by
    calc
      _ = (ui ≫ ug ≫ c.app ((g ≫ i) ⁻¹ᵁ U)) ≫ tH := by
        rw [hc]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ H.presheaf.obj (op ((g ≫ i) ⁻¹ᵁ U)) =>
            k ≫ tH) (pullbackUnit_comp_app g i M U)
  have hd : tH ≫ d.app ⊤ =
      d.app ((g ≫ i) ⁻¹ᵁ U) ≫ J.presheaf.map (eqToHom hgi.symm).op :=
    d.mapPresheaf.naturality (eqToHom hgi.symm).op
  have ht : J.presheaf.map (eqToHom hgi.symm).op =
      ((Scheme.Modules.pushforwardCongr h).hom.app J).app U ≫ tJ := by
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    change J.presheaf.map _ = J.presheaf.map _ ≫ J.presheaf.map _
    rw [← J.presheaf.map_comp]
    exact congrArg J.presheaf.map (Subsingleton.elim _ _)
  have hcongr := congrArg
    (fun k : M ⟶ (Scheme.Modules.pushforward (p ≫ q)).obj J => k.app U)
    (pullbackUnit_congr h M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hcongr
  have hu₂ : ugi ≫ tH ≫ d.app ⊤ = upq ≫ tJ := by
    calc
      _ = (ugi ≫ d.app ((g ≫ i) ⁻¹ᵁ U) ≫
          ((Scheme.Modules.pushforwardCongr h).hom.app J).app U) ≫ tJ := by
        rw [hd, ht]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ J.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tJ) hcongr
  have hb : tJ ≫ b.app ⊤ = b.app ((p ≫ q) ⁻¹ᵁ U) ≫ tR :=
    b.mapPresheaf.naturality (eqToHom hpq.symm).op
  have hη := upQ.mapPresheaf.naturality (eqToHom hq.symm).op
  simp only [Scheme.Modules.mapPresheaf_app,
    Scheme.Modules.pushforward_obj_presheaf_map] at hη
  have hpre : ((Opens.map p.base).map (eqToHom hq.symm)).op =
      (eqToHom hpq.symm).op := Subsingleton.elim _ _
  rw [hpre] at hη
  change tQ ≫ upQ.app ⊤ = upQ.app (q ⁻¹ᵁ U) ≫ tR at hη
  have hu₃ : upq ≫ tJ ≫ b.app ⊤ = uq ≫ tQ ≫ upQ.app ⊤ := by
    calc
      _ = (upq ≫ b.app ((p ≫ q) ⁻¹ᵁ U)) ≫ tR := by
        rw [hb]
        simp only [Category.assoc]
      _ = (uq ≫ upQ.app (q ⁻¹ᵁ U)) ≫ tR := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ R.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tR) (pullbackUnit_comp_inv_app p q M U).symm
      _ = _ := by
        rw [Category.assoc, ← hη]
  have hβ := congrArg
    (fun k : Q ⟶ (Scheme.Modules.pushforward p).obj L => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality β)
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top] at hβ
  change β.app ⊤ ≫ upN.app ⊤ =
    upQ.app ⊤ ≫ ((Scheme.Modules.pullback p).map β).app ⊤ at hβ
  have hcancel (k : G.presheaf.obj (op ⊤) ⟶ P.presheaf.obj (op ⊤)) :
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫ k = k := by
    rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app,Category.id_comp]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app]
  change ui ≫ ug ≫ tG ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫
      c.app ⊤ ≫ d.app ⊤ ≫ b.app ⊤ ≫
      ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ =
    uq ≫ tQ ≫ ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫ upN.app ⊤ ≫ a.hom.app ⊤
  rw [hcancel]
  calc
    _ = (ui ≫ ug ≫ tG ≫ c.app ⊤) ≫ d.app ⊤ ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      simp only [Category.assoc]
    _ = (ugi ≫ tH ≫ d.app ⊤) ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₁]
      simp only [Category.assoc]
    _ = (upq ≫ tJ ≫ b.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₂]
      simp only [Category.assoc]
    _ = (uq ≫ tQ ≫ upQ.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by rw [hu₃]
    _ = _ := by
      simpa only [β, Scheme.Modules.Hom.comp_app, Category.assoc] using congrArg
        (fun k : Q.presheaf.obj (op ⊤) ⟶ L.presheaf.obj (op ⊤) =>
          uq ≫ tQ ≫ k ≫ a.hom.app ⊤) hβ.symm


@[reassoc]
private theorem affinePullbackUnit_originalSections_inv
    {Y : Scheme.{0}} (M : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U ≫
      ((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
        (eqToHom hU.fromSpec_preimage_self.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app M).app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
      (affineSpecSectionsIso M U hU).inv := by
  rw [← Category.assoc, affinePullbackUnit_originalSections, Category.assoc,
    ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app,
    Scheme.Modules.Hom.id_app]
  erw [Category.comp_id]


private theorem affineChartIso_unit {X Y : Scheme.{0}} (i : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (p : Spec Γ(X, i ⁻¹ᵁ U) ⟶ Spec Γ(Y, U))
    (h : hV.fromSpec ≫ i = p ≫ hU.fromSpec)
    (M : Y.Modules) (N : (Spec Γ(Y, U)).Modules)
    (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (e : M.restrict hU.fromSpec ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U ≫
      (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
        (affineSpecSectionsIso ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ U) hV).inv ≫
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app
          ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackComp hV.fromSpec i).app M ≪≫
        (Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp p hU.fromSpec).symm.app M ≪≫
        (Scheme.Modules.pullback p).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app M ≪≫ e) ≪≫
        a).hom.app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
        (affineSpecSectionsIso M U hU).inv ≫
      e.hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
      a.hom.app ⊤ := by
  have hc := pullbackUnit_chartIso_top
    (S := Spec Γ(X, i ⁻¹ᵁ U)) (T := Spec Γ(Y, U)) (X := X) (Y := Y)
    i hV.fromSpec p hU.fromSpec h M N P e a U
    hV.fromSpec_preimage_self hU.fromSpec_preimage_self
  rw [affinePullbackUnit_originalSections_inv_assoc
      ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ U) hV,
    affinePullbackUnit_originalSections_inv_assoc M U hU] at hc
  exact hc

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent]


private theorem conormalAffineSpecIso_unit (U : Y.Opens) (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (immersionIdealSheaf i)).app U ≫
      (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
        (affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
          (hU.preimage i)).inv ≫
      (conormalAffineSpecIso i U hU).hom.app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
        (affineSpecSectionsIso (immersionIdealSheaf i) U hU).inv ≫
      (idealAffineTildeIso i U hU).hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (i.app U))).unit.app
        (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))).app ⊤ ≫
      (affineSourceConormalIso (i.app U) (i.app_surjective U hU)).hom.app ⊤ := by
  have hsquare : (hU.preimage i).fromSpec ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  exact affineChartIso_unit (X := X) (Y := Y)
    i U hU (hU.preimage i) (Spec.map (i.app U)) hsquare
    (immersionIdealSheaf i)
    (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (idealAffineTildeIso i U hU)
    (affineSourceConormalIso (i.app U) (i.app_surjective U hU))


private theorem affineTildeIso_generator_of_unit {B : CommRingCat.{0}}
    (M : (Spec B).Modules) (K : ModuleCat B)
    (e : M ≅ tilde K)
    (s : (moduleSpecΓFunctor (R := B)).obj M ≅ K)
    (h : (tilde.adjunction (R := B)).unit.app K ≫
      (moduleSpecΓFunctor (R := B)).map e.inv = s.inv)
    (x : K) :
    e.hom.app ⊤ (s.inv x) = (tilde.isoTop (R := B) K).hom x := by
  have hx := ConcreteCategory.congr_hom h x
  change e.inv.app ⊤ ((tilde.isoTop (R := B) K).hom x) = s.inv x at hx
  apply (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).1
  have he := ConcreteCategory.congr_hom
    (congrArg (fun k : M ⟶ M => k.app ⊤) e.hom_inv_id) (s.inv x)
  change e.inv.app ⊤ (e.hom.app ⊤ (s.inv x)) = s.inv x at he
  exact he.trans hx.symm

omit [IsClosedImmersion i] in

private theorem idealAffineTildeIso_generator (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :
    (idealAffineTildeIso i U hU).hom.app ⊤
      ((affineSpecSectionsIso (immersionIdealSheaf i) U hU).inv
        ((idealSectionsIso i U).inv x)) =
    (tilde.isoTop (R := Γ(Y, U))
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom x := by
  exact affineTildeIso_generator_of_unit (B := Γ(Y, U))
    ((immersionIdealSheaf i).restrict hU.fromSpec)
    (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))
    (idealAffineTildeIso i U hU) (idealAffineSectionsIso i U hU)
    (idealAffineTildeIso_unit i U hU) x


private theorem chartUnit_generator_of_unit_eq
    {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (p : Spec Γ(X, i ⁻¹ᵁ U) ⟶ Spec Γ(Y, U))
    (M : Y.Modules) (F : X.Modules)
    (N : (Spec Γ(Y, U)).Modules) (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (K : ModuleCat.{0} Γ(Y, U))
    (η : M ⟶ (Scheme.Modules.pushforward i).obj F)
    (τ : ModuleCat.of Γ(Y, U) Γ(M, U) ≅ K)
    (e : F.restrict hV.fromSpec ≅ P)
    (t : M.restrict hU.fromSpec ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P)
    (h : η.app U ≫
        (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
          (affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv ≫ e.hom.app ⊤ =
      (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
          (affineSpecSectionsIso M U hU).inv ≫ t.hom.app ⊤ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
        a.hom.app ⊤)
    (x : K) (y : Γ(N, ⊤)) (z : Γ(P, ⊤))
    (ht : t.hom.app ⊤ ((affineSpecSectionsIso M U hU).inv (τ.inv x)) = y)
    (ha : a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) y) = z) :
    e.hom.app ⊤
      ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv (η.app U (τ.inv x))) = z := by
  have hx := ConcreteCategory.congr_hom h (τ.inv x)
  change e.hom.app ⊤
      ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv (η.app U (τ.inv x))) =
    a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤)
        (t.hom.app ⊤ ((affineSpecSectionsIso M U hU).inv (τ.inv x)))) at hx
  exact hx.trans ((congrArg
    (fun w : Γ(N, ⊤) => a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) w))
    ht).trans ha)


private def conormalAffineSpecIso_generator_proof (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :=
  chartUnit_generator_of_unit_eq (X := X) (Y := Y)
    i U hU (hU.preimage i) (Spec.map (i.app U))
    (immersionIdealSheaf i) (immersionConormalSheaf i)
    (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (immersionIdealSheaf i))
    (idealSectionsIso i U)
    (conormalAffineSpecIso i U hU) (idealAffineTildeIso i U hU)
    (affineSourceConormalIso (i.app U) (i.app_surjective U hU))
    (conormalAffineSpecIso_unit i U hU) x
    ((tilde.isoTop (R := Γ(Y, U))
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom x)
    ((((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)))
    (idealAffineTildeIso_generator i U hU x)
    (affineSourceConormalIso_generator (i.app U) (i.app_surjective U hU) x)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtGlobalConormalChartUnit.lean -/


/-! The explicit original global-chart generator identity, checked against
the imported closed proof-producing application. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [hi : IsClosedImmersion i]
  [hI : (immersionIdealSheaf i).IsQuasicoherent]


private theorem conormalAffineSpecIso_generator (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :
    (conormalAffineSpecIso i U hU).hom.app ⊤
      ((affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
        (hU.preimage i)).inv (immersionConormalClassSection i U x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)) := by
  exact affineChartGenerator_transport (X := X) (Y := Y)
    i U (hU.preimage i) (immersionConormalSheaf i)
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (conormalAffineSpecIso i U hU)
    (immersionConormalClassSection i U x)
    ((((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)))
    (@conormalAffineSpecIso_generator_proof X Y i hi hI U hU x)
    (immersionConormalClassSection_eq_unit i U x)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtEquationChangeConormalTransition.lean -/


/-!
# The actual common-ideal conormal transition

Regular equation bases are transported only along their proved equality with
one fixed ideal. Their matrix is computed on the actual classes in I/I².
The dual transition then follows from the existing determinant-frame theorem.
-/


noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B] {n : ℕ}


private def regularConormalBasisOfIdeal (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    Module.Basis (Fin n) (B ⧸ I) I.Cotangent := by
  subst I
  exact regularConormalBasis f hf


private theorem regularConormalBasisOfIdeal_apply (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hI : familyIdeal f = I)
    (i : Fin n) :
    regularConormalBasisOfIdeal f hf I hI i =
      I.toCotangent ⟨f i, hI ▸ (familyEquation f i).property⟩ := by
  subst I
  simp only [regularConormalBasisOfIdeal, regularConormalBasis, Module.Basis.mk_apply,
    familyClass, familyEquation]


end ArithCoh.SerreLambda.ExtEquationChange

/-! Source body selection: RequestProject/SerreLambda/ExtAtlasEquationFamily.lean -/


/-! The literal atlas equation lists indexed by the common codimension.
Only the recorded list-length equality changes the finite index type. -/


noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section List
variable {B : Type} [CommRing B]


private def fixedLengthEquationFamily (rs : List B) (n : ℕ) (h : rs.length = n) : Fin n → B :=
  h ▸ rs.get

private theorem fixedLengthEquationFamily_regular (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (h : rs.length = n) :
    RegularEquationFamily n (fixedLengthEquationFamily rs n h) := by
  subst n
  exact regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using hr)

private theorem fixedLengthEquationFamily_ideal (rs : List B) (n : ℕ) (h : rs.length = n) :
    familyIdeal (fixedLengthEquationFamily rs n h) = Ideal.ofList rs := by
  subst n
  change familyIdeal rs.get = Ideal.ofList rs
  rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]

end List

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)


private def atlasEquationFamily (j : A.ι) : Fin c → Γ(Y, A.U j) :=
  fixedLengthEquationFamily (A.equations j) c (A.length j)

omit [IsClosedImmersion i] in
private theorem atlasEquationFamily_regular (j : A.ι) :
    RegularEquationFamily c (atlasEquationFamily A j) :=
  fixedLengthEquationFamily_regular (A.equations j) (A.regular j) c (A.length j)

omit [IsClosedImmersion i] in
private theorem atlasEquationFamily_ideal (j : A.ι) :
    familyIdeal (atlasEquationFamily A j) = A.ideal j :=
  (fixedLengthEquationFamily_ideal (A.equations j) c (A.length j)).trans (A.generates j)


private def atlasEquationFamilyOn (j : A.ι) {V : Y.Opens} (h : V ≤ A.U j) : Fin c → Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom ∘ atlasEquationFamily A j


end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtOverFrameGenerator.lean -/

/-! Generator computation for the existing restriction-to-over frame. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical

section Free
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private theorem ιFree_freeSheafProjection (n : ℕ) (b j : Fin n) :
    SheafOfModules.ιFree b ≫ freeSheafProjection R n j =
      if b = j then 𝟙 (SheafOfModules.unit R) else 0 := by
  classical
  let f := fun _ : Fin n => SheafOfModules.unit R
  change Sigma.ι f b ≫ ((biproduct.isoCoproduct f).inv ≫
    (biproduct.isoProduct f).hom) ≫ Pi.π f j = _
  simp only [biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
    Category.assoc, Pi.lift_π, Sigma.ι_desc_assoc]
  simpa using biproduct.ι_π f b j

private theorem freeSheafEvaluationIso_ιFree (n : ℕ) (b : Fin n) (Q : Cᵒᵖ) :
    (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree (R := R) b).val.app Q (1 : R.val.obj Q)) = Pi.single b 1 := by
  classical
  funext j
  have he := ConcreteCategory.congr_hom (freeSheafEvaluationIso_projection R n Q j)
    ((SheafOfModules.ιFree (R := R) b).val.app Q (1 : R.val.obj Q))
  change (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree (R := R) b).val.app Q (1 : R.val.obj Q)) j =
    (SheafOfModules.ιFree b ≫ freeSheafProjection R n j).val.app Q
      (1 : R.val.obj Q) at he
  rw [he, ιFree_freeSheafProjection]
  split_ifs with hb
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hb)]
    rfl
end Free

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}
local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

private theorem overEquivInverseUnit_hom_one (Q : (Over U)ᵒᵖ) :
    (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) =
      (1 : (X.ringCatSheaf.over U).val.obj Q) := by
  let E := Scheme.Modules.overEquiv U
  have hu : (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom.val.app Q
      (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) := by
    change (PresheafOfModules.unit (X.ringCatSheaf.over U).val).map
      (U.overEquivalence.unitInv.app Q.unop).op
        (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop)))
    exact PresheafOfModules.unit_map_one (X.ringCatSheaf.over U).val
      (U.overEquivalence.unitInv.app Q.unop).op
  have hi := congrArg
    ((E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q) hu
  have hcMap := congrArg (fun k => k.val.app Q)
    (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom_inv_id
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcMap)
    (1 : (X.ringCatSheaf.over U).val.obj Q)
  change _ = (1 : (X.ringCatSheaf.over U).val.obj Q) at hc
  change (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q
    (1 : U.toScheme.ringCatSheaf.val.obj
      (op (U.overEquivalence.functor.obj Q.unop))) = _
  exact hi.symm.trans hc


private theorem moduleRankFrameOfRestrictionIso_generator {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.val.app (op ⊤) (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    (moduleRankFrameOfRestrictionIso t).e U le_rfl s = Pi.single b 1 := by
  classical
  let E := Scheme.Modules.overEquiv U
  let Q : (Over U)ᵒᵖ := op (Over.mk (homOfLE (show U ≤ U from le_rfl)))
  let V : U.toScheme.Opens := U.overEquivalence.functor.obj Q.unop
  let g : V ⟶ ⊤ := homOfLE le_top
  let k : U.ι ''ᵁ V ⟶ U := U.ι.opensFunctor.map g ≫ eqToHom U.ι_image_top
  have hV : t.hom.val.app (op V) (F.presheaf.map k.op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V)) := by
    have hn := PresheafOfModules.naturality_apply t.hom.val g.op
      (F.presheaf.map (eqToHom U.ι_image_top).op s)
    rw [h] at hn
    have hi := PresheafOfModules.naturality_apply
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val g.op
      (1 : Γ(U.toScheme, ⊤))
    simp only [SheafOfModules.unit_val, PresheafOfModules.unit_map_one] at hi
    simpa only [k, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      hn.trans hi.symm
  let a := (E.unitIso.app (F.over U)).hom ≫
    E.inverse.map (((Scheme.Modules.overFunctorEquiv U).app F).hom ≫ t.hom)
  have ha : a.val.app Q s =
      (E.inverse.map (SheafOfModules.ιFree b)).val.app Q
        (1 : Γ(U.toScheme, V)) := by
    change t.hom.val.app (op V)
      (F.presheaf.map (U.overEquivalence.unitInv.app Q.unop).left.op s) =
        (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V))
    have hk : (U.overEquivalence.unitInv.app Q.unop).left = k := Subsingleton.elim _ _
    rw [hk]
    exact hV
  let p := (asIso (sigmaComparison E.inverse
      (fun _ : Fin n => SheafOfModules.unit U.toScheme.ringCatSheaf))).symm ≪≫
    Sigma.mapIso (fun _ : Fin n => U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)
  have hp : E.inverse.map (SheafOfModules.ιFree b) ≫ p.hom =
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom ≫
        SheafOfModules.ιFree b := by
    change E.inverse.map (Sigma.ι (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf) b) ≫
      inv (sigmaComparison E.inverse (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf)) ≫
      CategoryTheory.Limits.Sigma.map (fun _ : Fin n =>
        (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom) = _
    rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_map]
    rfl
  have hgen : (overFreeIsoOfRestrictIso t).hom.val.app Q s =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        (1 : (X.ringCatSheaf.over U).val.obj Q) := by
    change p.hom.val.app Q (a.val.app Q s) = _
    rw [ha]
    have hpMap := congrArg (fun z => z.val.app Q) hp
    have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hpMap)
      (1 : Γ(U.toScheme, V))
    change p.hom.val.app Q
      ((E.inverse.map (SheafOfModules.ιFree b)).val.app Q (1 : Γ(U.toScheme, V))) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        ((U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
          (1 : Γ(U.toScheme, V))) at hp'
    rw [overEquivInverseUnit_hom_one] at hp'
    exact hp'
  change (freeSheafEvaluationIso (X.ringCatSheaf.over U) n Q).hom
    ((overFreeIsoOfRestrictIso t).hom.val.app Q s) = _
  rw [hgen]
  exact freeSheafEvaluationIso_ιFree (X.ringCatSheaf.over U) n b Q

end ArithCoh.RelativeCanonical

/-! Source body selection: RequestProject/SerreLambda/ExtConormalFrameGeneratorCore.lean -/


/-! Generator normalization for the original global conormal frames.
All comparisons retain the existing equation basis and existing sheaf frames. -/


noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Basis
variable {B : Type} [CommRing B]


private theorem fixedLengthConormalBasis_eq (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (hn : rs.length = n)
    (I : Ideal B) (hI : Ideal.ofList rs = I) :
    (show Module.Basis (Fin n) (B ⧸ I) I.Cotangent from by
      rw [← hI]
      exact (listConormalBasis rs hr).reindex (finCongr hn)) =
      ExtEquationChange.regularConormalBasisOfIdeal
        (fixedLengthEquationFamily rs n hn)
        (fixedLengthEquationFamily_regular rs hr n hn) I
        ((fixedLengthEquationFamily_ideal rs n hn).trans hI) := by
  subst I
  subst n
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  apply eq_of_heq
  unfold listConormalBasis ExtEquationChange.regularConormalBasisOfIdeal
  simp only [fixedLengthEquationFamily, Eq.mp, Eq.mpr, eqRec_heq_iff_heq,
    heq_eqRec_iff_heq]
  rfl

end Basis

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)


private def atlasEquationKernel (j : A.ι) (b : Fin c) : A.ideal j :=
  ⟨atlasEquationFamily A j b, by
    rw [← atlasEquationFamily_ideal A j]
    exact Ideal.subset_span ⟨b, rfl⟩⟩

omit [IsClosedImmersion i] in
@[simp] private theorem atlasEquationKernel_val (j : A.ι) (b : Fin c) :
    (atlasEquationKernel A j b : Γ(Y, A.U j)) = atlasEquationFamily A j b := rfl


omit [IsClosedImmersion i] in
private theorem atlasConormalBasis_eq (j : A.ι) :
    A.conormalBasis j =
      ExtEquationChange.regularConormalBasisOfIdeal
        (atlasEquationFamily A j) (atlasEquationFamily_regular A j)
        (A.ideal j) (atlasEquationFamily_ideal A j) := by
  exact fixedLengthConormalBasis_eq (A.equations j) (A.regular j) c
    (A.length j) (A.ideal j) (A.generates j)


omit [IsClosedImmersion i] in
private theorem atlasConormalBasis_equation_repr (j : A.ι) (b : Fin c) :
    (A.conormalBasis j).repr
      ((A.ideal j).toCotangent
        ⟨atlasEquationFamily A j b,
          (atlasEquationFamily_ideal A j) ▸
            (familyEquation (atlasEquationFamily A j) b).property⟩) =
      Finsupp.single b 1 := by
  rw [atlasConormalBasis_eq]
  rw [← ExtEquationChange.regularConormalBasisOfIdeal_apply]
  exact Module.Basis.repr_self _ _


private theorem tildeFinsupp_single {R : CommRingCat.{0}} {n : ℕ} (b : Fin n) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R))) ≫
      (tildeFinsupp (R := R) (Fin n)).hom =
    SheafOfModules.ιFree b := by
  let C := (tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R (Fin n))
  let H : IsColimit C :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R (Fin n))
  let e : (Discrete.functor fun _ : Fin n => ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor fun _ : Fin n => SheafOfModules.unit (Spec R).ringCatSheaf :=
    Discrete.natIso (fun _ => tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm C).symm H)
    (coproductIsCoproduct (fun _ : Fin n => SheafOfModules.unit (Spec R).ringCatSheaf))
    (Discrete.mk b)
  change (𝟙 _ ≫ tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R)))) ≫
    (tildeFinsupp (R := R) (Fin n)).hom = SheafOfModules.ιFree b at h
  simpa only [Category.id_comp] using h


private theorem pullbackFreeIso_unit_generator {S T : Scheme.{0}} (f : S ⟶ T)
    {n : ℕ} (b : Fin n) :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom.val.app (op ⊤)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.free (R := T.ringCatSheaf) (Fin n))).app ⊤)
          ((SheafOfModules.ιFree (R := T.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(T, ⊤)))) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
    (SheafOfModules.ιFree (R := T.ringCatSheaf) b)
  simp only [Functor.id_map, Functor.comp_map] at hn
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  have hi : (Scheme.Modules.pullback f).map
      (SheafOfModules.ιFree (R := T.ringCatSheaf) b) ≫
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
        SheafOfModules.ιFree b :=
    SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom b
  have he :
      SheafOfModules.ιFree (R := T.ringCatSheaf) b ≫
          (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (SheafOfModules.free (R := T.ringCatSheaf) (Fin n)) ≫
          (Scheme.Modules.pushforward f).map
            (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward f).map (SheafOfModules.ιFree b) := by
    rw [← Category.assoc, hn]
    rw [Category.assoc, ← Functor.map_comp,
      hi, Functor.map_comp]
    rw [Adjunction.homEquiv_unit] at hu
    change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _ at hu
    rw [← Category.assoc, hu]
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : T.Opens)) he) (1 : Γ(T, ⊤))
  change _ = (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤)
    ((f.app ⊤).hom (1 : Γ(T, ⊤))) at hp
  simpa only [map_one] using hp


private theorem tildeFreeIso_generator {R : CommRingCat.{0}} {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    (((tilde.functor R).mapIso e.toModuleIso ≪≫
      tildeFinsupp (R := R) (Fin n)).hom).val.app (op ⊤)
        ((tilde.isoTop M).hom x) =
      (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) b).val.app (op ⊤) (1 : Γ(Spec R, ⊤)) := by
  have he := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app e.toModuleIso.hom ⊤) x
  change (tilde.map e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop M).hom x) =
    (tilde.isoTop (ModuleCat.of R (Fin n →₀ R))).hom (e x) at he
  have hi := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app
      (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R))) ⊤) (1 : R)
  change (tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R)))).val.app
      (op ⊤) ((tilde.isoTop (ModuleCat.of R R)).hom (1 : R)) =
    (tilde.isoTop (ModuleCat.of R (Fin n →₀ R))).hom (Finsupp.single b 1) at hi
  have hone : (tilde.isoTop (ModuleCat.of R R)).hom (1 : R) =
      (1 : Γ(Spec R, ⊤)) := by
    change algebraMap R Γ(Spec R, ⊤) 1 = 1
    exact map_one _
  change (tildeFinsupp (R := R) (Fin n)).hom.val.app (op ⊤)
    ((tilde.map e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop M).hom x)) = _
  rw [he, hx, ← hi, hone]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : (Spec R).Opens))
      (tildeFinsupp_single (R := R) b)) (1 : Γ(Spec R, ⊤))


private theorem pullbackTildeFreeIso_chain_generator {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    (((Scheme.Modules.pullback f).mapIso
        ((tilde.functor R).mapIso e.toModuleIso ≪≫
          tildeFinsupp (R := R) (Fin n)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom).val.app (op ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
          ((tilde.isoTop M).hom x)) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  let q := ((tilde.functor R).mapIso e.toModuleIso ≪≫
    tildeFinsupp (R := R) (Fin n)).hom
  have hn := congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : (Spec R).Opens))
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q).symm
  have hn' := ConcreteCategory.congr_hom hn ((tilde.isoTop M).hom x)
  change (((Scheme.Modules.pullback f).map q).val.app (op ⊤))
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
          ((tilde.isoTop M).hom x)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.free (R := (Spec R).ringCatSheaf) (Fin n))).app ⊤)
          (q.val.app (op ⊤) ((tilde.isoTop M).hom x)) at hn'
  change (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom.val.app (op ⊤)
    ((((Scheme.Modules.pullback f).map q).val.app (op ⊤)) _) = _
  rw [hn', tildeFreeIso_generator M e x b hx]
  exact pullbackFreeIso_unit_generator f b


private theorem pullbackTildeFreeIso_generator {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (q : (Scheme.Modules.pullback f).obj (tilde M) ≅
      SheafOfModules.free (R := S.ringCatSheaf) (Fin n))
    (hq : q.hom = (((Scheme.Modules.pullback f).mapIso
        ((tilde.functor R).mapIso e.toModuleIso ≪≫
          tildeFinsupp (R := R) (Fin n)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    q.hom.val.app (op ⊤)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
        ((tilde.isoTop M).hom x)) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  rw [hq]
  exact pullbackTildeFreeIso_chain_generator f M e x b hx


private theorem affineOpenChartIso_chain_generator {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (s : Γ(F, U)) (z : Γ(N, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z) :
    (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom.app ⊤
        (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z := by
  let a := hU.isoSpec.hom
  let G := (Scheme.Modules.pullback p).obj N
  have hn := e.hom.mapPresheaf.naturality
    (homOfLE (a.image_preimage_le (⊤ : (Spec Γ(X, U)).Opens))).op
  simp only [Scheme.Hom.preimage_top, Scheme.Modules.mapPresheaf_app] at hn
  have hprefix :
      F.presheaf.map (eqToHom U.ι_image_top).op ≫
        ((Scheme.Modules.restrictFunctorCongr
          (show a ≫ hU.fromSpec = U.ι by
            simp only [a, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).inv.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorComp a hU.fromSpec).hom.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctor a).map e.hom).app ⊤ =
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).map
          (affineSpecSectionsIso F U hU).inv ≫
        e.hom.app ⊤ ≫ ((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤ := by
    rw [affineSpecSectionsIso_inv_forget,
      Scheme.Modules.restrictFunctorCongr_inv_app_app,
      Scheme.Modules.restrictFunctorComp_hom_app_app,
      Scheme.Modules.restrictAdjunction_unit_app_app]
    change F.presheaf.map _ ≫ F.presheaf.map _ ≫ F.presheaf.map _ ≫
        e.hom.app (a ''ᵁ ⊤) =
      F.presheaf.map _ ≫ e.hom.app ⊤ ≫ G.presheaf.map _
    rw [← hn, Scheme.Modules.restrict_map]
    simp only [← Category.assoc, ← F.presheaf.map_comp]
    exact congrArg (fun k => F.presheaf.map k ≫ e.hom.app (a ''ᵁ ⊤))
      (Subsingleton.elim _ _)
  have hu := congrArg (fun k : G ⟶ (Scheme.Modules.pushforward a).obj
      ((Scheme.Modules.pullback a).obj G) => k.app ⊤)
    (pullbackUnit_restrict a G)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Hom.preimage_top] at hu
  have hc := pullbackUnit_comp_app a p N (⊤ : Z.Opens)
  simp only [Scheme.Hom.preimage_top] at hc
  have hprefix_s := ConcreteCategory.congr_hom hprefix s
  simp only [ConcreteCategory.comp_apply] at hprefix_s
  change _ = ((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
    (e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s)) at hprefix_s
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Scheme.Modules.Hom.comp_app]
  change
    (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
      ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
        ((((Scheme.Modules.restrictFunctor a).map e.hom).app ⊤)
          ((((Scheme.Modules.restrictFunctorComp a hU.fromSpec).hom.app F).app ⊤)
            ((((Scheme.Modules.restrictFunctorCongr _).inv.app F).app ⊤)
              (F.presheaf.map (eqToHom U.ι_image_top).op s))))) = _
  calc
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
            (e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s)))) :=
      congrArg (fun q => (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤) q)) hprefix_s
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
            ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z))) :=
      congrArg (fun q => (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤ q))) he
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G).app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z)) :=
      congrArg (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        (ConcreteCategory.congr_hom hu
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z))
    _ = _ := ConcreteCategory.congr_hom hc z


private theorem affineOpenChartIso_generator {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (q : F.restrict U.ι ≅ (Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N)
    (hq : q.hom =
      (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom)
    (s : Γ(F, U)) (z : Γ(N, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z) :
    q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z := by
  rw [hq]
  exact affineOpenChartIso_chain_generator F U hU p N e s z he


private theorem sectionMap_comp_generator {S : Scheme.{0}} (F G H : S.Modules)
    (a : F ⟶ G) (b : G ⟶ H) (t : F ⟶ H) (ht : t = a ≫ b)
    (s : Γ(F, ⊤)) (y : Γ(G, ⊤)) (z : Γ(H, ⊤))
    (ha : a.app ⊤ s = y) (hb : b.app ⊤ y = z) : t.app ⊤ s = z := by
  rw [ht, Scheme.Modules.Hom.comp_app]
  change b.app ⊤ (a.app ⊤ s) = z
  exact (congrArg (b.app ⊤) ha).trans hb

variable [(immersionIdealSheaf i).IsQuasicoherent]


private theorem globalConormalChartIso_hom (j : A.ι) :
    (A.globalConormalChartIso j).hom =
      (((Scheme.Modules.restrictFunctorCongr
          (show ((A.affine j).preimage i).isoSpec.hom ≫
              ((A.affine j).preimage i).fromSpec = (i ⁻¹ᵁ A.U j).ι by
            simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app
            (immersionConormalSheaf i)).symm ≪≫
        (Scheme.Modules.restrictFunctorComp ((A.affine j).preimage i).isoSpec.hom
          ((A.affine j).preimage i).fromSpec).app (immersionConormalSheaf i) ≪≫
        (Scheme.Modules.restrictFunctor ((A.affine j).preimage i).isoSpec.hom).mapIso
          (conormalAffineSpecIso i (A.U j) (A.affine j)) ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback
          ((A.affine j).preimage i).isoSpec.hom).app
          ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
              (A.quotientConormalSheaf j)) ≪≫
        (Scheme.Modules.pullbackComp ((A.affine j).preimage i).isoSpec.hom
          (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
            (A.quotientConormalSheaf j)).hom := rfl


omit [(immersionIdealSheaf i).IsQuasicoherent] in
private theorem conormalSheafFreeIso_hom (j : A.ι) :
    (A.conormalSheafFreeIso j).hom =
      ((Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
        ((tilde.functor (A.quotientRing j)).mapIso (A.conormalBasis j).repr.toModuleIso ≪≫
          tildeFinsupp (R := A.quotientRing j) (Fin c)) ≪≫
        SheafOfModules.pullbackObjFreeIso (A.sourceChartMap j).toRingCatSheafHom
          (Fin c)).hom := rfl


private theorem globalConormalFrame_hom (j : A.ι) :
    (A.globalConormalFrame j).hom =
      (A.globalConormalChartIso j).hom ≫ (A.conormalSheafFreeIso j).hom := rfl


omit [(immersionIdealSheaf i).IsQuasicoherent] in
private theorem conormalSheafFreeIso_class_generator (j : A.ι) (x : A.ideal j)
    (b : Fin c) (hx : (A.conormalBasis j).repr ((A.ideal j).toCotangent x) =
      Finsupp.single b 1) :
    (A.conormalSheafFreeIso j).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (A.sourceChartMap j)).unit.app
          (A.quotientConormalSheaf j)).app ⊤)
        ((tilde.isoTop (ModuleCat.of (A.quotientRing j) (A.conormal j))).hom
          ((A.ideal j).toCotangent x))) =
      (SheafOfModules.ιFree (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ((i ⁻¹ᵁ A.U j).toScheme, ⊤)) := by
  exact pullbackTildeFreeIso_generator
    (R := A.quotientRing j) (S := (i ⁻¹ᵁ A.U j).toScheme) (n := c)
    (A.sourceChartMap j)
    (ModuleCat.of (A.quotientRing j) (A.conormal j)) (A.conormalBasis j).repr
    (A.conormalSheafFreeIso j) (conormalSheafFreeIso_hom A j)
    ((A.ideal j).toCotangent x) b hx


private def globalConormalChartIso_class_proof (j : A.ι) (x : A.ideal j) :=
  affineOpenChartIso_generator
    (X := X) (Z := Spec (A.quotientRing j))
    (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) ((A.affine j).preimage i)
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))
    (A.quotientConormalSheaf j) (conormalAffineSpecIso i (A.U j) (A.affine j))
    (A.globalConormalChartIso j) (globalConormalChartIso_hom A j)
    _ _ (conormalAffineSpecIso_generator i (A.U j) (A.affine j) x)

end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtConormalFrameGenerators.lean -/


/-! Generator normalization for the original global conormal frame. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

private theorem affineOpenChartIso_literalTarget {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (P : U.toScheme.Modules)
    (d : (Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N ≅ P)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (q : F.restrict U.ι ≅ P)
    (hq : q.hom =
      (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom ≫ d.hom)
    (s : Γ(F, U)) (z : Γ(N, ⊤)) (w : Γ(P, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z)
    (hd : d.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z) = w) :
    q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = w := by
  have hchain := affineOpenChartIso_chain_generator F U hU p N e s z he
  exact sectionMap_comp_generator
    (S := U.toScheme) (F.restrict U.ι)
    ((Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N) P
    _ d.hom q.hom hq _ _ _ hchain hd


private theorem restrictionFrame_app_generator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {G : U.toScheme.Modules} {n : ℕ}
    (q : F.restrict U.ι ≅ G)
    (e : G ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (ht : t.hom = q.hom ≫ e.hom)
    (s : Γ(F, U)) (z : Γ(G, ⊤)) (b : Fin n)
    (hq : q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = z)
    (he : e.hom.app ⊤ z = (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤)) := by
  exact sectionMap_comp_generator (S := U.toScheme) (F.restrict U.ι) G
    (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    q.hom e.hom t.hom ht _ _ _ hq he


private theorem restrictionFrameCoordinates_of_app_generator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    (moduleRankFrameOfRestrictionIso t).e U le_rfl s = Pi.single b 1 := by
  exact moduleRankFrameOfRestrictionIso_generator t b s h


private theorem moduleHom_val_app_of_app {S : Scheme.{0}} {M N : S.Modules}
    (φ : M ⟶ N) (U : S.Opens) (s : Γ(M, U)) (z : Γ(N, U))
    (h : φ.app U s = z) : φ.val.app (op U) s = z := h


private theorem restrictionFrameCoordinates_literalFrame {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (E : ModuleRankFrameOn F U n) (hE : E = moduleRankFrameOfRestrictionIso t)
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    E.e U le_rfl s = Pi.single b 1 := by
  subst E
  exact restrictionFrameCoordinates_of_app_generator t b s h

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]


private def atlasConormalPresentationIso (j : A.ι) :
    (Scheme.Modules.pullback
      (((A.affine j).preimage i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
          (A.quotientConormalSheaf j) ≅ A.conormalSheaf j := Iso.refl _

omit [(immersionIdealSheaf i).IsQuasicoherent] in
private theorem atlasConormalPresentationIso_hom (j : A.ι) :
    (atlasConormalPresentationIso A j).hom = 𝟙 (A.conormalSheaf j) := rfl


omit [(immersionIdealSheaf i).IsQuasicoherent] in
private theorem atlasConormalPresentationIso_unit (j : A.ι)
    (z : Γ(A.quotientConormalSheaf j, ⊤)) :
    (atlasConormalPresentationIso A j).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (((A.affine j).preimage i).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).unit.app
            (A.quotientConormalSheaf j)).app ⊤) z) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (A.sourceChartMap j)).unit.app
        (A.quotientConormalSheaf j)).app ⊤) z := by
  rw [atlasConormalPresentationIso_hom]
  rfl

private theorem globalConormalChartIso_hom_presentation (j : A.ι) :
    (A.globalConormalChartIso j).hom =
      (((Scheme.Modules.restrictFunctorCongr
          (show ((A.affine j).preimage i).isoSpec.hom ≫
              ((A.affine j).preimage i).fromSpec = (i ⁻¹ᵁ A.U j).ι by
            simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app
            (immersionConormalSheaf i)).symm ≪≫
        (Scheme.Modules.restrictFunctorComp ((A.affine j).preimage i).isoSpec.hom
          ((A.affine j).preimage i).fromSpec).app (immersionConormalSheaf i) ≪≫
        (Scheme.Modules.restrictFunctor ((A.affine j).preimage i).isoSpec.hom).mapIso
          (conormalAffineSpecIso i (A.U j) (A.affine j)) ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback
          ((A.affine j).preimage i).isoSpec.hom).app
          ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
              (A.quotientConormalSheaf j)) ≪≫
        (Scheme.Modules.pullbackComp ((A.affine j).preimage i).isoSpec.hom
          (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
            (A.quotientConormalSheaf j)).hom ≫ (atlasConormalPresentationIso A j).hom := by
  rw [atlasConormalPresentationIso_hom]
  exact (Category.comp_id (A.globalConormalChartIso j).hom).symm.trans
    (congrArg (fun k => k ≫ 𝟙 (A.conormalSheaf j)) (globalConormalChartIso_hom A j))


private def globalConormalChartIso_class_proof_literal (j : A.ι) (x : A.ideal j) :=
  affineOpenChartIso_literalTarget
    (X := X) (Z := Spec (A.quotientRing j))
    (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) ((A.affine j).preimage i)
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))
    (A.quotientConormalSheaf j) (A.conormalSheaf j) (atlasConormalPresentationIso A j)
    (conormalAffineSpecIso i (A.U j) (A.affine j))
    (A.globalConormalChartIso j) (globalConormalChartIso_hom_presentation A j)
    _ _ _ (conormalAffineSpecIso_generator i (A.U j) (A.affine j) x)
    (atlasConormalPresentationIso_unit A j
      ((tilde.isoTop (ModuleCat.of (A.quotientRing j) (A.conormal j))).hom
        ((A.ideal j).toCotangent x)))


private def globalConormalFrame_equation_generator_proof (j : A.ι) (b : Fin c) :=
  restrictionFrame_app_generator
    (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j)
    (G := A.conormalSheaf j) (n := c)
    (A.globalConormalChartIso j) (A.conormalSheafFreeIso j)
    (A.globalConormalFrame j) (globalConormalFrame_hom A j)
    _ _ b
    (globalConormalChartIso_class_proof_literal A j (atlasEquationKernel A j b))
    (conormalSheafFreeIso_class_generator A j (atlasEquationKernel A j b) b
      (atlasConormalBasis_equation_repr A j b))


private theorem globalConormalFrame_equation_coordinates (j : A.ι) (b : Fin c) :
    @ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (moduleRankFrameOfRestrictionIso
        (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j) (n := c)
        (A.globalConormalFrame j))
      (i ⁻¹ᵁ A.U j) le_rfl
        (immersionConormalClassSection i (A.U j)
          (atlasEquationKernel A j b)) =
      Pi.single b 1 := by
  have hgen := globalConormalFrame_equation_generator_proof A j b
  have actualResult := restrictionFrameCoordinates_literalFrame
    (X := X) (U := i ⁻¹ᵁ A.U j) (F := immersionConormalSheaf i) (n := c)
    (A.globalConormalFrame j)
    (moduleRankFrameOfRestrictionIso
      (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j) (n := c)
      (A.globalConormalFrame j)) rfl b _ hgen
  exact actualResult


end ArithCoh.SerreLambda

/-! Source body selection: RequestProject/SerreLambda/ExtAtlasFrameTransition.lean -/


/-! Actual equation matrices compute the transition of the existing global
conormal frames, hence the existing S5B inverse-determinant cocycle. -/


noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

private abbrev atlasConormalCover (j : A.ι) : X.Opens := i ⁻¹ᵁ A.U j


private def atlasConormalCoordinates (j : A.ι) :
    ModuleRankFrameOn (immersionConormalSheaf i) (atlasConormalCover A j) c :=
  moduleRankFrameOfRestrictionIso (X := X) (F := immersionConormalSheaf i)
    (U := i ⁻¹ᵁ A.U j) (n := c) (A.globalConormalFrame j)

private def atlasEquationIdealElement (j : A.ι) (b : Fin c) : A.ideal j :=
  atlasEquationKernel A j b

private def atlasRestrictedIdealElement (j : A.ι) {V : Y.Opens} (h : V ≤ A.U j) (b : Fin c) :
    RingHom.ker (i.app V).hom := idealKernelCoeffMap i h (atlasEquationIdealElement A j b)


private theorem atlasConormalCoordinates_equation_on (j : A.ι) {V : Y.Opens}
    (h : V ≤ A.U j) (b : Fin c) :
    (@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ V) (i.preimage_mono h)
      (immersionConormalClassSection i V (atlasRestrictedIdealElement A j h b)) =
      Pi.single b 1 := by
  classical
  have hgen := globalConormalFrame_equation_coordinates A j b
  ext a
  have hr := @ModuleRankFrameOn.res X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
    (atlasConormalCoordinates A j) (i ⁻¹ᵁ A.U j) (i ⁻¹ᵁ V)
    le_rfl (i.preimage_mono h)
    (immersionConormalClassSection i (A.U j) (atlasEquationIdealElement A j b)) a
  rw [← immersionConormalClassSection_restriction] at hr
  change _ = resO (i.preimage_mono h)
    ((@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ A.U j) le_rfl
      (immersionConormalClassSection i (A.U j) (atlasEquationIdealElement A j b)) a) at hr
  conv_rhs at hr => dsimp only [atlasConormalCoordinates, atlasEquationIdealElement]
  rw [hgen] at hr
  have hdelta : resO (i.preimage_mono h)
      ((Pi.single b (1 : Γ(X, i ⁻¹ᵁ A.U j)) : Fin c → Γ(X, i ⁻¹ᵁ A.U j)) a) =
      (Pi.single b (1 : Γ(X, i ⁻¹ᵁ V)) : Fin c → Γ(X, i ⁻¹ᵁ V)) a := by
    by_cases hab : b = a <;> simp [Pi.single_apply, hab]
  exact hr.trans hdelta


private theorem atlasConormalFrameTransition_eq_matrix (j k : A.ι) {V : Y.Opens}
    (hj : V ≤ A.U j) (hk : V ≤ A.U k) (a : Matrix (Fin c) (Fin c) Γ(Y, V))
    (ha : ∀ b, atlasEquationFamilyOn A j hj b =
      ∑ d, a b d * atlasEquationFamilyOn A k hk d) :
    frameTransitionMatrix (atlasConormalCover A) (atlasConormalCoordinates A)
      k j (i ⁻¹ᵁ V) (i.preimage_mono hk) (i.preimage_mono hj) =
      a.transpose.map (i.app V).hom := by
  classical
  have hclass (b : Fin c) :
      immersionConormalClassSection i V (atlasRestrictedIdealElement A j hj b) =
      ∑ d, (i.app V).hom (a b d) •
        immersionConormalClassSection i V (atlasRestrictedIdealElement A k hk d) := by
    have hx : atlasRestrictedIdealElement A j hj b =
        ∑ d, a b d • atlasRestrictedIdealElement A k hk d := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using ha b
    rw [hx, immersionConormalClassSection_sum_smul]
  ext r b
  rw [frameTransitionMatrix_apply]
  have hjb := (atlasConormalCoordinates_equation_on A j hj b)
  have hpre : ((@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ V) (i.preimage_mono hj)).symm
      (Pi.single b 1) =
      immersionConormalClassSection i V (atlasRestrictedIdealElement A j hj b) := by
    exact (LinearEquiv.symm_apply_eq _).2 hjb.symm
  rw [hpre, hclass, map_sum]
  simp only [map_smul, atlasConormalCoordinates_equation_on, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.map_apply, Matrix.transpose_apply]
  simp


private theorem atlasNormalDeterminantCocycle_equation_matrix (j k : A.ι) {V : Y.Opens}
    (hj : V ≤ A.U j) (hk : V ≤ A.U k) (a : Matrix (Fin c) (Fin c) Γ(Y, V))
    (ha : ∀ b, atlasEquationFamilyOn A j hj b =
      ∑ d, a b d * atlasEquationFamilyOn A k hk d) :
    resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
      ((normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).transition j k) =
      (i.app V).hom a.det := by
  change resO _ (frameTransitionMatrix (atlasConormalCover A) (atlasConormalCoordinates A)
    k j _ inf_le_right inf_le_left).det = _
  rw [frameTransitionDet_res, atlasConormalFrameTransition_eq_matrix A j k hj hk a ha]
  simpa only [RingHom.mapMatrix_apply, Matrix.det_transpose] using
    ((i.app V).hom.map_det a.transpose).symm

end ArithCoh.SerreLambda


namespace ArithCoh.Faltings.RiemannRochConstruction
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom
open ResidueJacobianCoordinates
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)


theorem actualConormalEquationMatrix_exists (j k : C.regularImmersion.ι)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hj : V.1 ≤ C.regularImmersion.U j) (hk : V.1 ≤ C.regularImmersion.U k) :
    ∃ A : Matrix (Fin C.codimension) (Fin C.codimension) Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1),
      (∀ b, residueAtlasEquationFamilyOn C j hj b =
        ∑ d, A b d * residueAtlasEquationFamilyOn C k hk d) ∧
      resO (le_inf (C.embedding.preimage_mono hj) (C.embedding.preimage_mono hk))
        ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition j k) =
        C.embedding.app V.1 A.det := by
  classical
  letI : IsClosedImmersion C.embedding := C.closed
  letI := immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion C.embedding
  have hm (b : Fin C.codimension) : residueAtlasEquationFamilyOn C j hj b ∈
      Ideal.span (Set.range (residueAtlasEquationFamilyOn C k hk)) := by
    rw [residueAtlasEquationFamilyOn_ideal C k V.2 hk,
      ← residueAtlasEquationFamilyOn_ideal C j V.2 hj]
    exact Ideal.subset_span ⟨b,rfl⟩
  have hx (b : Fin C.codimension) : ∃ row : Fin C.codimension → Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1),
      ∑ d, row d * residueAtlasEquationFamilyOn C k hk d =
        residueAtlasEquationFamilyOn C j hj b := by
    simpa only [smul_eq_mul] using
      (Submodule.mem_span_range_iff_exists_fun Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)).mp (hm b)
  choose A hA using hx
  refine ⟨A,(fun b => (hA b).symm),?_⟩
  exact ArithCoh.SerreLambda.atlasNormalDeterminantCocycle_equation_matrix
    C.regularImmersion j k hj hk A (fun b => (hA b).symm)

end ArithCoh.Faltings.RiemannRochConstruction
