module

public import RequestProject.SerreLambda.ExtIdealCoefficientRestriction
public import RequestProject.RelativeCanonical.PullbackUnit

/-! Equation determinant frames and the genuine coefficient restriction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section AffineUnit
variable {R T : CommRingCat.{0}} (β : R ⟶ T)

/-- The scalar coefficient homomorphism into its actual restricted module. -/
def affineScalarCoefficientHom :
    ModuleCat.of R R ⟶ (ModuleCat.restrictScalars β.hom).obj (ModuleCat.of T T) :=
  ModuleCat.semilinearMapAddEquiv _ _ _ β.hom.toSemilinearMap

/-- The geometric unit uniquely determines the coefficient sheaf map. -/
theorem affineTildeCoefficientMap_eq_of_unit
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} T}
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N)
    (q : (Scheme.Modules.pullback (Spec.map β)).obj (tilde M) ⟶ tilde N)
    (hq : affineTildeGeometricUnit β M ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map q ≫
      (ModuleCat.restrictScalars β.hom).map (tilde.isoTop N).inv = k) :
    q = affineTildeCoefficientMap β k := by
  let adj := (((tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β))).ofNatIsoRight
      (affinePushforwardSectionsNatIso β))
  apply (adj.homEquiv M (tilde N)).injective
  apply (cancel_mono ((ModuleCat.restrictScalars β.hom).map
    (tilde.isoTop N).inv)).mp
  change (adj.unit.app M ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map q) ≫ _ =
    (adj.unit.app M ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map
        (affineTildeCoefficientMap β k)) ≫ _
  have hu : adj.unit.app M = affineTildeGeometricUnit β M :=
    (affineTildeGeometricUnit_eq β M).symm
  rw [hu]
  simpa only [Category.assoc] using hq.trans (affineTildeCoefficientMap_unit β k).symm

/-- The canonical structure-module comparison has exactly the scalar
coefficient map as its geometric unit. -/
theorem affineTildeScalarCoefficientMap_unit :
    affineTildeGeometricUnit β (ModuleCat.of R R) ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map
        (pullbackUnitIso (Spec.map β)).hom ≫
      (ModuleCat.restrictScalars β.hom).map
        (tilde.isoTop (ModuleCat.of T T)).inv = affineScalarCoefficientHom β := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (Spec.map β).toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at hu
  have honeR : (tilde.isoTop (ModuleCat.of R R)).hom (1 : R) =
      (1 : Γ(Spec R, ⊤)) := by
    change algebraMap R Γ(Spec R, ⊤) 1 = 1
    exact map_one _
  have honeT : (tilde.isoTop (ModuleCat.of T T)).hom (1 : T) =
      (1 : Γ(Spec T, ⊤)) := by
    change algebraMap T Γ(Spec T, ⊤) 1 = 1
    exact map_one _
  have he := ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : (Spec R).Opens)) hu)
      (1 : Γ(Spec R, ⊤))
  change (pullbackUnitIso (Spec.map β)).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app
        (SheafOfModules.unit (Spec R).ringCatSheaf)).app ⊤ (1 : Γ(Spec R, ⊤))) =
      (Spec.map β).app ⊤ (1 : Γ(Spec R, ⊤)) at he
  change (tilde.isoTop (ModuleCat.of T T)).inv
      ((pullbackUnitIso (Spec.map β)).hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app
          (SheafOfModules.unit (Spec R).ringCatSheaf)).app ⊤
          ((tilde.isoTop (ModuleCat.of R R)).hom (1 : R)))) = β.hom 1
  rw [honeR, he, ((Spec.map β).app ⊤).hom.map_one, ← honeT]
  exact ((tilde.isoTop (ModuleCat.of T T)).toLinearEquiv.symm_apply_apply 1).trans
    β.hom.map_one.symm

/-- Scalar coefficient restriction is the existing canonical pullback unit. -/
theorem affineTildeScalarCoefficientMap_eq :
    affineTildeCoefficientMap β (affineScalarCoefficientHom β) =
      (pullbackUnitIso (Spec.map β)).hom :=
  (affineTildeCoefficientMap_eq_of_unit β (affineScalarCoefficientHom β)
    (pullbackUnitIso (Spec.map β)).hom (affineTildeScalarCoefficientMap_unit β)).symm

/-- The tilde frame of an actual module frame. -/
def affineTildeModuleFrame {R : CommRingCat.{0}} {M : ModuleCat.{0} R}
    (e : M ≅ ModuleCat.of R R) :
    tilde M ≅ SheafOfModules.unit (Spec R).ringCatSheaf :=
  (tilde.functor R).mapIso e ≪≫ tildeSelf

/-- A literal coefficient-frame square becomes the canonical sheaf-frame
square; no geometric comparison is defined by this identity. -/
theorem affineTildeCoefficientMap_frame
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} T}
    (u : M ≅ ModuleCat.of R R) (v : N ≅ ModuleCat.of T T)
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N)
    (hk : u.hom ≫ affineScalarCoefficientHom β =
      k ≫ (ModuleCat.restrictScalars β.hom).map v.hom) :
    (Scheme.Modules.pullback (Spec.map β)).map (affineTildeModuleFrame u).hom ≫
        (pullbackUnitIso (Spec.map β)).hom =
      affineTildeCoefficientMap β k ≫ (affineTildeModuleFrame v).hom := by
  have hs := affineTildeCoefficientMap_square β u.hom v.hom k
    (affineScalarCoefficientHom β) hk
  rw [affineTildeScalarCoefficientMap_eq] at hs
  simpa only [affineTildeModuleFrame, Iso.trans_hom, Functor.mapIso_hom,
    tildeSelf, Iso.refl_hom, Category.comp_id] using hs

end AffineUnit

section EquationFrame
variable {B S : Type} [CommRing B] [CommRing S] {n : ℕ}

/-- The actual dual determinant frame on a specified geometric ideal. -/
def equationDualConormalTildeFrameAtIdeal (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I) :
    tilde (R := CommRingCat.of (B ⧸ I)) (idealDualConormalModule I n) ≅
      SheafOfModules.unit (Spec (CommRingCat.of (B ⧸ I))).ringCatSheaf :=
  (tilde.functor (CommRingCat.of (B ⧸ I))).mapIso
    (dualDeterminantFrame (regularConormalBasisOfIdeal f hf I hfI)).toModuleIso ≪≫
      tildeSelf

/-- The every-wedge-certified dual restriction has its genuine equation
frame coefficient, with the original ordered conormal basis on both sides. -/
theorem equationConormalDualRestrictionHom_frame (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) :
    (dualDeterminantFrame (regularConormalBasis f hf)).toModuleIso.hom ≫
        affineScalarCoefficientHom (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)) =
      equationConormalDualRestrictionHom ρ f hf hg ≫
        (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
          (dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change equationQuotientCoeffMap ρ f (dualDeterminantFrame (regularConormalBasis f hf) x) =
    dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)
      ((dualDeterminantFrame (regularConormalBasis (ρ ∘ f) hg)).symm
        (equationQuotientCoeffMap ρ f (dualDeterminantFrame (regularConormalBasis f hf) x)))
  exact (LinearEquiv.apply_symm_apply _ _).symm

/-- The genuine dual conormal restriction commutes with the genuine
ordered determinant frames and canonical scalar pullback. -/
theorem equationDualConormalTildeFrameAtIdeal_restriction
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (J : Ideal S) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J ρ
      (equationIdeals_coefficient_le ρ f I J hfI hfJ))))).map
        (equationDualConormalTildeFrameAtIdeal f hf I hfI).hom ≫
      (pullbackUnitIso (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J ρ
        (equationIdeals_coefficient_le ρ f I J hfI hfJ))))).hom =
    equationDualConormalRestrictionAtIdeal ρ hρ f hf I J hfI hfJ ≫
      (equationDualConormalTildeFrameAtIdeal (ρ ∘ f)
        (equationFamily_regular_of_flat ρ hρ f hf) J hfJ).hom := by
  subst I; subst J
  exact affineTildeCoefficientMap_frame
    (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
    (dualDeterminantFrame (regularConormalBasis f hf)).toModuleIso
    (dualDeterminantFrame (regularConormalBasis (ρ ∘ f)
      (equationFamily_regular_of_flat ρ hρ f hf))).toModuleIso
    (equationConormalDualRestrictionHom ρ f hf (equationFamily_regular_of_flat ρ hρ f hf))
    (equationConormalDualRestrictionHom_frame ρ f hf (equationFamily_regular_of_flat ρ hρ f hf))

end EquationFrame

end ArithCoh.SerreLambda
