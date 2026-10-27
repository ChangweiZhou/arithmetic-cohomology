import FaltingsRREquationChainResolution
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! SOURCE ONLY / UNCOMPILED. Compare the literal Mathlib extMk coordinate
with the retained-row Yoneda coordinate. The sign is NOT suppressed:
Mathlib's cone triangle uses -fst, and its Hom differential in degree q is
(-1)^(q+1) times precomposition with the resolution differential. Their
actual one-row calculation below gives (-1)^(q+1), hence choose(N+1,2).
No comparison scalar, chosen resolution, or Ext equality is a hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Localization CochainComplex CochainComplex.HomComplex
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
universe u
variable {B : Type u} [CommRing B] {n : ℕ}
  (F : Fin n → B) (hF : RegularEquationFamily n F)
local notation "R" => equationChainProjectiveResolution F hF
local notation "K" => (R).cochainComplex
local notation "single" => CochainComplex.singleFunctor (ModuleCat B) 0

private theorem equationProjection_inclusion (q : ℕ) :
    equationResolutionProjection F (q+1) ≫ equationResolutionInclusion F q =
      ModuleCat.ofHom (equationDifferential F q) := rfl

private def equationProjectionCocycle (q : ℕ) :
    Cocycle K ((single).obj (equationSyzygy F q)) (q : ℤ) :=
  Cocycle.toSingleMk (((R).cochainComplexXIso (-q) q rfl).hom ≫ equationResolutionProjection F q)
    (by omega) (-(q+1)) (by omega) (by
      rw [ProjectiveResolution.cochainComplex_d R _ _ (q+1) q rfl rfl]
      simp only [Category.assoc,Iso.inv_hom_id_assoc,
        equationChainProjectiveResolution_projection,Category.comp_zero])

private def equationProjectionExt (q : ℕ) :
    Ext (equationSyzygy F 0) (equationSyzygy F q) q :=
  (R).extMk (equationResolutionProjection F q) (q+1) rfl
    (equationChainProjectiveResolution_projection F hF q)

private theorem equationProjectionExt_cocycle (q : ℕ) :
    equationProjectionExt F hF q =
      (R).extEquivCohomologyClass.symm (.mk (equationProjectionCocycle F hF q)) := rfl

private def equationProjectionLiftCochain (q : ℕ) :
    Cochain K ((single).obj (ModuleCat.of B (EquationTerm B n q))) (q : ℤ) :=
  Cochain.toSingleMk ((R).cochainComplexXIso (-q) q rfl).hom (by omega)

/-- The actual cone lift condition, with the Hom differential sign retained. -/
private theorem equationProjectionLift_condition (q : ℕ) :
    Cochain.δ (q : ℤ) (q+1 : ℕ)
      (equationProjectionLiftCochain F hF q) +
      (((q : ℤ).negOnePow • equationProjectionCocycle F hF (q+1) :
          Cocycle K ((single).obj (equationSyzygy F (q+1))) (q+1 : ℕ)) :
        Cochain K ((single).obj (equationSyzygy F (q+1))) (q+1 : ℕ)).comp
        (Cochain.ofHom ((single).map (equationResolutionInclusion F q))) (add_zero _) = 0 := by
  rw [equationProjectionLiftCochain,
    Cochain.δ_toSingleMk _ _ _ (-(q+1)) (by omega)]
  simp only [Cocycle.coe_units_smul,equationProjectionCocycle,Cocycle.toSingleMk_coe,
    Cochain.units_smul_comp]
  rw [← Cochain.toSingleMk_postcomp]
  simp only [Category.assoc,equationProjection_inclusion,
    ProjectiveResolution.cochainComplex_d R _ _ (q+1) q rfl rfl,
    Iso.inv_hom_id_assoc,equationChainComplex_d]
  rw [Int.natCast_add,Int.natCast_one,Int.negOnePow_succ,Units.neg_smul]
  exact neg_add_cancel _

private def equationProjectionConeLift (q : ℕ) :
    Cocycle K
      (mappingCone ((single).map (equationResolutionInclusion F q))) (q : ℤ) :=
  mappingCone.liftCocycle ((single).map (equationResolutionInclusion F q))
    ((q : ℤ).negOnePow • equationProjectionCocycle F hF (q+1))
    (equationProjectionLiftCochain F hF q) (by omega)
    (equationProjectionLift_condition F hF q)

/-- Projection from the actual lift is the actual syzygy cochain. -/
private theorem equationProjectionConeLift_projection (q : ℕ) :
    (equationProjectionConeLift F hF q).postcomp
      (mappingCone.descShortComplex ((equationResolutionRow F q).map single)) =
        equationProjectionCocycle F hF q := by
  apply Subtype.ext
  apply (Cochain.toSingleEquiv (p := -(q : ℤ)) (q := 0) (n := (q : ℤ)) (by omega)).injective
  simp [equationProjectionConeLift,mappingCone.liftCocycle,mappingCone.liftCochain,
    equationProjectionLiftCochain,equationProjectionCocycle,
    Cocycle.postcomp,Cochain.toSingleEquiv,Cochain.comp_v,
    mappingCone.inl_v_descShortComplex_f,mappingCone.inr_f_descShortComplex_f,
    equationResolutionRow,Category.assoc]

/-- The literal cone connecting arrow is MINUS fst. This is the point at
which the derived-category convention contributes its additional minus. -/
private theorem equationProjectionConeLift_boundary (q : ℕ) :
    ShiftedHom.comp (Cocycle.equivHomShift.symm (equationProjectionConeLift F hF q))
      (mappingCone.triangle ((single).map (equationResolutionInclusion F q))).mor₃
      (show (1 : ℤ) + q = (q+1 : ℕ) by omega) =
    Cocycle.equivHomShift.symm
      (((q+1 : ℕ) : ℤ).negOnePow • equationProjectionCocycle F hF (q+1)) := by
  apply Cocycle.equivHomShift.injective
  apply Subtype.ext
  -- The codomain is single in degree zero: test its one actual component.
  apply (Cochain.toSingleEquiv (p := -((q+1 : ℕ) : ℤ)) (q := 0)
    (n := ((q+1 : ℕ) : ℤ)) (by omega)).injective
  simp [Cochain.toSingleEquiv,ShiftedHom.comp,
    Cocycle.equivHomShift_apply,Cocycle.equivHomShift_symm_apply,
    Cochain.rightUnshift_v, Cochain.rightShift_v,
    shiftFunctor_map_f',shiftFunctorAdd'_inv_app_f',shiftFunctorObjXIso,
    equationProjectionConeLift,mappingCone.liftCocycle,
    mappingCone.triangle,Cocycle.homOf,
    mappingCone.liftCochain_v_fst_v,
    equationProjectionCocycle,Category.assoc,
    Int.natCast_add,Int.natCast_one,Int.negOnePow_succ,Units.neg_smul]

/-- Degree zero is the original augmentation and hence the identity Ext class. -/
private theorem equationProjectionExt_zero :
    equationProjectionExt F hF 0 = Ext.mk₀ (𝟙 (equationSyzygy F 0)) := by
  letI := HasDerivedCategory.standard (ModuleCat B)
  have hπ : Cocycle.equivHomShift.symm (equationProjectionCocycle F hF 0) =
      ShiftedHom.mk₀ 0 rfl (R).π' := by
    apply Cocycle.equivHomShift.injective
    apply Subtype.ext
    apply (Cochain.toSingleEquiv (p := 0) (q := 0) (n := 0) rfl).injective
    simp [equationProjectionCocycle,Cochain.toSingleEquiv,
      Cocycle.equivHomShift_apply,Cocycle.equivHomShift_symm_apply,
      ShiftedHom.mk₀,shiftFunctorZero',shiftFunctorZero_inv_app_f,
      Cochain.rightUnshift_v,shiftFunctorObjXIso,
      ProjectiveResolution.π'_f_zero,equationChainAugmentation_f_zero,
      equationResolutionProjection]
  apply Ext.ext
  rw [equationProjectionExt_cocycle,
    ProjectiveResolution.extEquivCohomologyClass_symm_mk_hom,hπ,Ext.mk₀_hom]
  simp [ShiftedHom.comp,ShiftedHom.map,ShiftedHom.mk₀,Category.assoc]

/-- The fixed projective-resolution roof, with its degree-zero unit isos
cancelled. This is a specialization of the existing extMk readback, not
another Ext normalization. -/
private theorem equationProjectionExt_hom [HasDerivedCategory (ModuleCat B)] (q : ℕ) :
    (equationProjectionExt F hF q).hom =
      inv (DerivedCategory.Q.map (R).π') ≫
        ShiftedHom.map (Cocycle.equivHomShift.symm
          (equationProjectionCocycle F hF q)) DerivedCategory.Q := by
  rw [equationProjectionExt_cocycle,
    ProjectiveResolution.extEquivCohomologyClass_symm_mk_hom]
  simp only [DerivedCategory.singleFunctorIsoCompQ,Iso.refl_hom,Iso.refl_inv,
    NatTrans.id_app,Category.id_comp,ShiftedHom.comp_mk₀_id,ShiftedHom.mk₀_comp]

/-- The SAME retained row's connecting roof. Its source/target are the
literal single complexes used in equationProjectionCocycle. -/
private theorem equationRowExtClass_hom [HasDerivedCategory (ModuleCat B)] (q : ℕ) :
    (equationResolutionRow_shortExact F hF q).extClass.hom =
      (ShiftedHom.mk₀ (0 : ℤ) rfl
        (inv (DerivedCategory.Q.map
          (mappingCone.descShortComplex ((equationResolutionRow F q).map single))))).comp
        (ShiftedHom.map
          (mappingCone.triangle ((single).map (equationResolutionInclusion F q))).mor₃
          DerivedCategory.Q) (add_zero 1) := by
  rw [ShortComplex.ShortExact.extClass_hom,ShiftedHom.mk₀_comp]
  dsimp [ShortComplex.ShortExact.singleδ,DerivedCategory.triangleOfSESδ]
  simp only [DerivedCategory.singleFunctorsPostcompQIso_hom_hom,
    DerivedCategory.singleFunctorsPostcompQIso_inv_hom,NatTrans.id_app,
    Category.id_comp,Category.assoc]
  simp [CochainComplex.singleFunctors,ShiftedHom.map]

/-- One actual retained row, computed by the displayed cone lift. -/
private theorem equationProjectionExt_succ (q : ℕ) :
    (equationProjectionExt F hF q).comp
      (equationResolutionRow_shortExact F hF q).extClass rfl =
    ((q+1 : ℕ) : ℤ).negOnePow • equationProjectionExt F hF (q+1) := by
  letI := HasDerivedCategory.standard (ModuleCat B)
  let S := (equationResolutionRow F q).map single
  let π := mappingCone.descShortComplex S
  letI : QuasiIso π := mappingCone.quasiIso_descShortComplex
    ((equationResolutionRow_shortExact F hF q).map_of_exact single)
  let l := Cocycle.equivHomShift.symm (equationProjectionConeLift F hF q)
  let z := Cocycle.equivHomShift.symm (equationProjectionCocycle F hF q)
  let t := (mappingCone.triangle ((single).map (equationResolutionInclusion F q))).mor₃
  let w := Cocycle.equivHomShift.symm
    (((q+1 : ℕ) : ℤ).negOnePow • equationProjectionCocycle F hF (q+1))
  have hproj : l.comp (ShiftedHom.mk₀ (0 : ℤ) rfl π) (zero_add _) = z := by
    rw [ShiftedHom.comp_mk₀,← Cocycle.equivHomShift_symm_postcomp,
      equationProjectionConeLift_projection]
  have hprojMap : (l.map DerivedCategory.Q).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map π)) (zero_add _) =
        z.map DerivedCategory.Q := by
    rw [← ShiftedHom.map_mk₀,← ShiftedHom.map_comp,hproj]
  have hboundary : l.comp t (show (1 : ℤ) + q = (q+1 : ℕ) by omega) = w :=
    equationProjectionConeLift_boundary F hF q
  have hboundaryMap : (l.map DerivedCategory.Q).comp (t.map DerivedCategory.Q)
      (show (1 : ℤ) + q = (q+1 : ℕ) by omega) = w.map DerivedCategory.Q := by
    rw [← ShiftedHom.map_comp,hboundary]
  have hroof : (z.map DerivedCategory.Q).comp
      (equationResolutionRow_shortExact F hF q).extClass.hom
      (show (1 : ℤ) + q = (q+1 : ℕ) by omega) = w.map DerivedCategory.Q := by
    rw [← hprojMap,equationRowExtClass_hom]
    rw [ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero _) (by omega),
      ShiftedHom.mk₀_comp_mk₀_assoc]
    simpa only [IsIso.hom_inv_id,ShiftedHom.mk₀_id_comp] using hboundaryMap
  apply Ext.ext
  simp only [Units.smul_def,Ext.comp_hom,Ext.smul_hom,equationProjectionExt_hom]
  change inv (DerivedCategory.Q.map (R).π') ≫
      ((z.map DerivedCategory.Q).comp
        (equationResolutionRow_shortExact F hF q).extClass.hom
        (show (1 : ℤ) + q = (q+1 : ℕ) by omega)) = _
  rw [hroof]
  simp only [w,Units.smul_def,map_zsmul,ShiftedHom.map_smul,Linear.comp_smul]

/-- The entire retained sequence of rows, including its actual degree sign. -/
private theorem equationProjectionExt_eq_extension (q : ℕ) :
    equationProjectionExt F hF q =
      ((Nat.choose (q+1) 2 : ℕ) : ℤ).negOnePow • equationExtension F hF q := by
  induction q with
  | zero => simpa [equationExtension] using equationProjectionExt_zero F hF
  | succ q ih =>
    have hh := equationProjectionExt_succ F hF q
    rw [ih] at hh
    have hsign : ((Nat.choose (q+2) 2 : ℕ) : ℤ).negOnePow =
        ((q+1 : ℕ) : ℤ).negOnePow * ((Nat.choose (q+1) 2 : ℕ) : ℤ).negOnePow := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Int.negOnePow_add]
    rw [hsign,equationExtension]
    symm
    calc
      _ = ((q+1 : ℕ) : ℤ).negOnePow •
          ((((Nat.choose (q+1) 2 : ℕ) : ℤ).negOnePow • equationExtension F hF q).comp
            (equationResolutionRow_shortExact F hF q).extClass rfl) := by
        simp only [Units.smul_def,Ext.smul_comp,smul_smul,Units.val_mul]
      _ = ((q+1 : ℕ) : ℤ).negOnePow •
          (((q+1 : ℕ) : ℤ).negOnePow • equationProjectionExt F hF (q+1)) :=
        congrArg (fun a => ((q+1 : ℕ) : ℤ).negOnePow • a) hh
      _ = equationProjectionExt F hF (q+1) := by
        rw [smul_smul,Int.units_mul_self,one_smul]

/-- Every literal top cochain, not only the selected generator, has the
computed Mathlib-to-Yoneda coordinate. -/
theorem equationChainProjectiveResolution_top_extMk_map
    {m : ℕ} (F : Fin (m+1) → B) (hF : RegularEquationFamily (m+1) F)
    (φ : EquationHomTerm B (m+1) (m+1)) :
    (equationChainProjectiveResolution F hF).extMk (ModuleCat.ofHom φ) (m+2) rfl
      (equationChainProjectiveResolution_top_closed F hF φ) =
    ((Nat.choose (m+2) 2 : ℕ) : ℤ).negOnePow • equationTopExtMap F hF φ := by
  let ψ := equationTopSyzygyHomEquiv F hF φ
  have hψ : equationResolutionProjection F (m+1) ≫ ψ = ModuleCat.ofHom φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg φ ((equationTopImageEquiv F hF).symm_apply_apply x)
  have hh := (equationChainProjectiveResolution F hF).extMk_comp_mk₀
    (equationResolutionProjection F (m+1)) (m+2) rfl
    (equationChainProjectiveResolution_projection F hF (m+1)) ψ
  rw [hψ] at hh
  rw [← hh]
  change (equationProjectionExt F hF (m+1)).comp (Ext.mk₀ ψ) (add_zero _) = _
  rw [equationProjectionExt_eq_extension]
  simp only [Units.smul_def,Ext.smul_comp,equationTopExtMap,
    LinearMap.comp_apply,equationExtensionMap_apply]

/-- The precise generator bridge. The sign comes from the retained cone
calculation above and is never replaced by an arbitrary unit. -/
theorem equationChainProjectiveResolution_top_extMk
    {m : ℕ} (F : Fin (m+1) → B) (hF : RegularEquationFamily (m+1) F) :
    (equationChainProjectiveResolution F hF).extMk
      (ModuleCat.ofHom ((equationTopHomEquiv B (m+1)).symm 1)) (m+2) rfl
      (equationChainProjectiveResolution_top_closed F hF _) =
    ((Nat.choose (m+2) 2 : ℕ) : ℤ).negOnePow • equationTopExtGenerator F hF :=
  equationChainProjectiveResolution_top_extMk_map F hF _

end ArithCoh.SerreLambda
