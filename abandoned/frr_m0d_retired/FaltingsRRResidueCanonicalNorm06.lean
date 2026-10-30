import FaltingsRRResidueCanonicalNorm05
import RequestProject.Archimedean.OriginalConormalFrameRefinement
import RequestProject.Archimedean.ComplexFibreConormalBasisCoordinates
import RequestProject.RelativeCanonical.OriginalFreeFrameProjectionNaturality
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-!
# Residue norm on `omegaAdj`: chart-independence, part VI (conormal basis refinement)

The transported original equation basis `conormalBasis` is compatible with a further
open refinement `β : T ⟶ B`: the basis of the composite refinement is the scalar
extension of the basis of `T` (`conormalBasis_refine`). The proof compares the frame
coordinates of the restrictions of one fixed chart section, using the proved frame
square `OriginalConormalFrameRefinement.conormalFrame_square`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section GenericChart

variable {X : Scheme.{0}} (L : X.Modules) {A : CommRingCat.{0}} (c : Spec A ⟶ X)
  [IsOpenImmersion c] (P : ModuleCat.{0} A) (std : L.restrict c ≅ tilde P)

/-- The refined presentation along a further affine open refinement `F`. -/
def chartJ {T : CommRingCat.{0}} (F : A ⟶ T) [IsOpenImmersion (Spec.map F)] :
    L.restrict (Spec.map F ≫ c) ≅ tilde ((ModuleCat.extendScalars F.hom).obj P) :=
  (Scheme.Modules.restrictFunctorComp (Spec.map F) c).app L ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map F)).mapIso std ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map F)).app (tilde P) ≪≫
    (affineTildePullbackIso F).app P

theorem modules_iso_hom_inv_app {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) (z : Γ(N, U)) : e.hom.app U (e.inv.app U z) = z :=
  congrArg (fun q => q.app U z) e.inv_hom_id

/-- The section of the refined chart obtained by restricting the chart section of `p`. -/
def chartRestrictedSection {T : CommRingCat.{0}} (F : A ⟶ T) [IsOpenImmersion (Spec.map F)]
    (p : P) : Γ(L.restrict (Spec.map F ≫ c), ⊤) :=
  ((Scheme.Modules.restrictFunctorComp (Spec.map F) c).app L).inv.app ⊤
    ((L.restrict c).presheaf.map (homOfLE (le_top : Spec.map F ''ᵁ ⊤ ≤ ⊤)).op
      (std.inv.app ⊤ (tilde.toOpen P ⊤ p)))

/-- Generator formula for the refined presentation. -/
theorem chartJ_hom_restrictedSection {T : CommRingCat.{0}} (F : A ⟶ T)
    [IsOpenImmersion (Spec.map F)] (p : P) :
    (chartJ L c P std F).hom.app ⊤ (chartRestrictedSection L c P std F p) =
      tilde.toOpen ((ModuleCat.extendScalars F.hom).obj P) ⊤ ((1 : T) ⊗ₜ[A, F.hom] p) := by
  unfold chartJ chartRestrictedSection
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [modules_iso_hom_inv_app]
  have h2 : ((Scheme.Modules.restrictFunctor (Spec.map F)).mapIso std).hom.app ⊤
      ((L.restrict c).presheaf.map (homOfLE (le_top : Spec.map F ''ᵁ ⊤ ≤ ⊤)).op
        (std.inv.app ⊤ (tilde.toOpen P ⊤ p))) =
      (tilde P).presheaf.map (homOfLE (le_top : Spec.map F ''ᵁ ⊤ ≤ ⊤)).op
        (tilde.toOpen P ⊤ p) := by
    change std.hom.app _ _ = _
    have hn := congrArg (fun z => z (std.inv.app ⊤ (tilde.toOpen P ⊤ p)))
      (std.hom.mapPresheaf.naturality (homOfLE (le_top : Spec.map F ''ᵁ ⊤ ≤ ⊤)).op)
    refine hn.trans ?_
    change (tilde P).presheaf.map _ (std.hom.app ⊤ (std.inv.app ⊤ (tilde.toOpen P ⊤ p))) = _
    rw [modules_iso_hom_inv_app]
  erw [h2]
  exact (congrArg (fun z => ((affineTildePullbackIso F).hom.app P).app ⊤ z)
    (restrictFunctorIsoPullback_hom_top (Spec.map F) (tilde P) (tilde.toOpen P ⊤ p))).trans
    (affineTildePullbackIso_sectionTop F P p)

theorem chartJ_inv_toOpen {T : CommRingCat.{0}} (F : A ⟶ T)
    [IsOpenImmersion (Spec.map F)] (p : P) :
    (chartJ L c P std F).inv.app ⊤
        (tilde.toOpen ((ModuleCat.extendScalars F.hom).obj P) ⊤ ((1 : T) ⊗ₜ[A, F.hom] p)) =
      chartRestrictedSection L c P std F p := by
  rw [← chartJ_hom_restrictedSection L c P std F p]
  exact congrArg (fun q => q.app ⊤ (chartRestrictedSection L c P std F p))
    (chartJ L c P std F).hom_inv_id

variable {T B : CommRingCat.{0}} (f : A ⟶ T) (β : T ⟶ B)
  [IsOpenImmersion (Spec.map f)] [IsOpenImmersion (Spec.map β)]
  [IsOpenImmersion (Spec.map (f ≫ β))]
  (hcomp : Spec.map (f ≫ β) ≫ c = Spec.map β ≫ (Spec.map f ≫ c))

/-- The restriction comparison of the two refined charts. -/
abbrev chartRestrictionIso :
    L.restrict (Spec.map (f ≫ β) ≫ c) ≅ (L.restrict (Spec.map f ≫ c)).restrict (Spec.map β) :=
  (Scheme.Modules.restrictFunctorCongr hcomp).app L ≪≫
    (Scheme.Modules.restrictFunctorComp (Spec.map β) (Spec.map f ≫ c)).app L

theorem chartRestrictionIso_restrictedSection (p : P) :
    (chartRestrictionIso L c f β hcomp).hom.app ⊤
        (chartRestrictedSection L c P std (f ≫ β) p) =
      (L.restrict (Spec.map f ≫ c)).presheaf.map
        (homOfLE (le_top : Spec.map β ''ᵁ ⊤ ≤ ⊤)).op
        (chartRestrictedSection L c P std f p) := by
  unfold chartRestrictedSection
  generalize std.inv.app ⊤ (tilde.toOpen P ⊤ p) = s
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom,
    Iso.app_inv, Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app, Scheme.Modules.restrict_map]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

variable {n : ℕ}
  (ΦT : L.restrict (Spec.map f ≫ c) ≅ SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin n))
  (ΦB : L.restrict (Spec.map (f ≫ β) ≫ c) ≅
    SheafOfModules.free (R := (Spec B).ringCatSheaf) (Fin n))
  (hsq : ΦB.hom = (chartRestrictionIso L c f β hcomp).hom ≫
    (Scheme.Modules.restrictFunctor (Spec.map β)).map ΦT.hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map β)).hom.app
      (SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin n)) ≫
    (SheafOfModules.pullbackObjFreeIso (Spec.map β).toRingCatSheafHom (Fin n)).hom)

include hsq in
/-- Coordinates of a restricted section in the refined frame are the scalar images of
its coordinates in the original frame. -/
theorem frame_coordinate_restrict (r : Fin n)
    (z : Γ(L.restrict (Spec.map f ≫ c), ⊤)) (y : Γ(L.restrict (Spec.map (f ≫ β) ≫ c), ⊤))
    (hy : (chartRestrictionIso L c f β hcomp).hom.app ⊤ y =
      (L.restrict (Spec.map f ≫ c)).presheaf.map
        (homOfLE (le_top : Spec.map β ''ᵁ ⊤ ≤ ⊤)).op z) :
    (ΦB.hom ≫ freeSheafProjection (Spec B).ringCatSheaf n r).app ⊤ y =
      (Spec.map β).app ⊤ ((ΦT.hom ≫ freeSheafProjection (Spec T).ringCatSheaf n r).app ⊤ z) := by
  rw [hsq]
  simp only [Category.assoc]
  rw [pullbackObjFreeIso_projection]
  rw [← (Scheme.Modules.restrictFunctorIsoPullback (Spec.map β)).hom.naturality_assoc,
    ← Functor.map_comp_assoc]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hy]
  have hnat := congrArg (fun q => q z)
    ((ΦT.hom ≫ freeSheafProjection (Spec T).ringCatSheaf n r).mapPresheaf.naturality
      (homOfLE (le_top : Spec.map β ''ᵁ ⊤ ≤ ⊤)).op)
  simp only [ConcreteCategory.comp_apply] at hnat
  erw [hnat]
  have hr := restrictFunctorIsoPullback_hom_top (Spec.map β)
    (SheafOfModules.unit (Spec T).ringCatSheaf)
    ((ΦT.hom ≫ freeSheafProjection (Spec T).ringCatSheaf n r).app ⊤ z)
  erw [hr]
  rw [pullbackProjection_sectionTop]
  erw [ArithCoh.SerreLambda.pullbackUnitIso_unit_top]
  erw [show (homOfLE (show (⊤ : (Spec B).Opens) ≤ Spec.map β ⁻¹ᵁ ⊤ by simp)).op = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id]
  rfl

variable (bT : Module.Basis (Fin n) T ((ModuleCat.extendScalars f.hom).obj P))
  (bB : Module.Basis (Fin n) B ((ModuleCat.extendScalars (f ≫ β).hom).obj P))
  (hT : ∀ x r, (Scheme.ΓSpecIso T).inv (bT.repr x r) =
    ((chartJ L c P std f).inv ≫ ΦT.hom ≫ freeSheafProjection (Spec T).ringCatSheaf n r).app ⊤
      (tilde.toOpen _ ⊤ x))
  (hB : ∀ x r, (Scheme.ΓSpecIso B).inv (bB.repr x r) =
    ((chartJ L c P std (f ≫ β)).inv ≫ ΦB.hom ≫ freeSheafProjection (Spec B).ringCatSheaf n r).app ⊤
      (tilde.toOpen _ ⊤ x))

include hsq hT hB in
theorem basis_coord_one_tmul (p : P) (r : Fin n) :
    bB.repr ((1 : B) ⊗ₜ[A, (f ≫ β).hom] p) r = β (bT.repr ((1 : T) ⊗ₜ[A, f.hom] p) r) := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1
  rw [hB, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [chartJ_inv_toOpen L c P std (f ≫ β) p,
    frame_coordinate_restrict L c f β hcomp ΦT ΦB hsq r _ _
      (chartRestrictionIso_restrictedSection L c P std f β hcomp p),
    ← chartJ_inv_toOpen L c P std f p]
  have h := hT ((1 : T) ⊗ₜ[A, f.hom] p) r
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
  rw [← h]
  have hn := congrArg (fun q => q.hom (bT.repr ((1 : T) ⊗ₜ[A, f.hom] p) r))
    (Scheme.ΓSpecIso_inv_naturality β)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hn
  exact hn.symm

theorem extendScalars_one_tmul_smul {R S : CommRingCat.{0}} (g : R ⟶ S) {M : ModuleCat.{0} R}
    (t : R) (y : M) :
    ((1 : S) ⊗ₜ[R, g.hom] (t • y) : (ModuleCat.extendScalars g.hom).obj M) =
      g t • ((1 : S) ⊗ₜ[R, g.hom] y : (ModuleCat.extendScalars g.hom).obj M) := by
  rw [ModuleCat.ExtendScalars.smul_tmul, ← TensorProduct.smul_tmul, mul_one]
  congr 1
  exact mul_one (g.hom t)

include hsq hT hB in
theorem basis_coord_refine_tmul (t : T) (p : P) (r : Fin n) :
    bB.repr ((ModuleCat.extendScalarsComp f.hom β.hom).inv.app P
      ((1 : B) ⊗ₜ[T, β.hom] (t • ((1 : T) ⊗ₜ[A, f.hom] p :
        (ModuleCat.extendScalars f.hom).obj P)))) r =
      β (bT.repr (t • ((1 : T) ⊗ₜ[A, f.hom] p : (ModuleCat.extendScalars f.hom).obj P)) r) := by
  have h2 : (ModuleCat.extendScalarsComp f.hom β.hom).inv.app P
      ((1 : B) ⊗ₜ[T, β.hom] ((1 : T) ⊗ₜ[A, f.hom] p :
        (ModuleCat.extendScalars f.hom).obj P)) =
      ((1 : B) ⊗ₜ[A, (f ≫ β).hom] p : (ModuleCat.extendScalars (f ≫ β).hom).obj P) := by
    have h := ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom β.hom P p
    erw [← h]
    exact ((ModuleCat.extendScalarsComp f.hom β.hom).app P).hom_inv_id_apply _
  erw [extendScalars_one_tmul_smul β t]
  rw [map_smul, h2, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    basis_coord_one_tmul L c P std f β hcomp ΦT ΦB hsq bT bB hT hB p r]

include hsq hT hB in
/-- **Basis refinement, coordinate form.** -/
theorem basis_coord_refine (m : (ModuleCat.extendScalars f.hom).obj P) (r : Fin n) :
    bB.repr ((ModuleCat.extendScalarsComp f.hom β.hom).inv.app P
      ((1 : B) ⊗ₜ[T, β.hom] m)) r = β (bT.repr m r) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, Finsupp.zero_apply]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hx, hy]
  | tmul t p =>
    have h1 := ModuleCat.ExtendScalars.smul_tmul (f := f.hom) (M := P) t 1 p
    rw [mul_one] at h1
    rw [← h1]
    exact basis_coord_refine_tmul L c P std f β hcomp ΦT ΦB hsq bT bB hT hB t p r

end GenericChart

section ConormalRefine

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (i : Fin (C.dimension + 1))
  {T B : CommRingCat.{0}} (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T) (β : T ⟶ B)
  [IsOpenImmersion (Spec.map f)] [IsOpenImmersion (Spec.map β)]
  (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

/-- **Conormal basis refinement.** The transported original equation basis of a
composite refinement is the scalar extension of the basis of the first refinement. -/
theorem conormalBasis_refine (v : Fin C.codimension) :
    conormalBasis C σ i (f ≫ β) k (Spec.map β ≫ a)
        (OriginalConormalFrameRefinement.factorization C σ i f β k a h) v =
      (ModuleCat.extendScalarsComp f.hom β.hom).inv.app
        (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
        ((1 : B) ⊗ₜ[T, β.hom] conormalBasis C σ i f k a h v) := by
  apply (conormalBasis C σ i (f ≫ β) k (Spec.map β ≫ a)
    (OriginalConormalFrameRefinement.factorization C σ i f β k a h)).repr.injective
  ext r
  rw [basis_coord_refine (complexLine C.toProjectiveFlatRelativeCurve σ
      (immersionConormalSheaf C.embedding))
    (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).fromSpec
    (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)
    (standardConormalIso C.toProjectiveFlatRelativeCurve σ i) f β
    (OriginalConormalFrameRefinement.chartMap_comp C σ i f β)
    (refinedConormalFrame C σ T (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h)
    (refinedConormalFrame C σ B (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β)) k
      (Spec.map β ≫ a) (OriginalConormalFrameRefinement.factorization C σ i f β k a h))
    (OriginalConormalFrameRefinement.conormalFrame_square C σ i f β k a h)
    (conormalBasis C σ i f k a h)
    (conormalBasis C σ i (f ≫ β) k (Spec.map β ≫ a)
      (OriginalConormalFrameRefinement.factorization C σ i f β k a h))
    (fun x r => (conormalBasis_coordinate_toOpen C σ i f k a h x r).symm)
    (fun x r => (conormalBasis_coordinate_toOpen C σ i (f ≫ β) k (Spec.map β ≫ a)
      (OriginalConormalFrameRefinement.factorization C σ i f β k a h) x r).symm)]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

end ConormalRefine

end ArithCoh.Faltings.ResidueCanonicalNorm
