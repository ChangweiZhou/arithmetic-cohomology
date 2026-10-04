module

public import RequestProject.PNSerreDuality.S3BCycleCorrection
public import RequestProject.Curves.RelativeCurve
public import RequestProject.Projective.P1Structure
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-! The arithmetic test sheaf is the genuine categorical cokernel of multiplication
by two on O on P1 over Z. Its finite presentation is constructed, so the sealed
S3B augmentation and trace apply without flatness or projectivity of the sheaf. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.P1Geom

local instance torsionHasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance torsionHasWeakSheafifyOver (X : Scheme.{0}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.PNSerre

/-- The actual multiplication-by-two morphism, not a formal coefficient matrix. -/
def p1TwoTwistMap : PNTwist ℤ 1 0 ⟶ PNTwist ℤ 1 0 :=
  (2 : ℤ) • 𝟙 _

/-- Evaluation of the genuine multiplication map on any actual section. -/
@[simp] theorem p1TwoTwistMap_app (W : (space ℤ 1).Opens) (s : Γ(PNTwist ℤ 1 0, W)) :
    p1TwoTwistMap.app W s = s + s := by
  simp [p1TwoTwistMap, two_smul]

/-- The actual arithmetic torsion sheaf O/2O. -/
def p1TwoCokernel : (space ℤ 1).Modules := cokernel p1TwoTwistMap

/-- The genuine quotient morphism. -/
def p1TwoCokernelπ : PNTwist ℤ 1 0 ⟶ p1TwoCokernel := cokernel.π p1TwoTwistMap

instance : Epi p1TwoCokernelπ := inferInstanceAs (Epi (cokernel.π p1TwoTwistMap))

def p1FreeOneIso :
    SheafOfModules.free (R := (space ℤ 1).ringCatSheaf) (Fin 1) ≅ PNTwist ℤ 1 0 :=
  coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit (space ℤ 1).ringCatSheaf) ≪≫
    (PNTwist_zero_iso ℤ 1).symm

def p1FreeTwoMap :
    SheafOfModules.free (R := (space ℤ 1).ringCatSheaf) (Fin 1) ⟶
      SheafOfModules.free (R := (space ℤ 1).ringCatSheaf) (Fin 1) :=
  (2 : ℤ) • 𝟙 _

def p1FreeTwoCokernelIso : cokernel p1FreeTwoMap ≅ p1TwoCokernel :=
  cokernel.mapIso _ _ p1FreeOneIso p1FreeOneIso (by
    simp [p1FreeTwoMap, p1TwoTwistMap])

def p1FreeTwoPresentation : SheafOfModules.Presentation (cokernel p1FreeTwoMap) :=
  SheafOfModules.presentationOfIsCokernelFree p1FreeTwoMap (cokernel.π p1FreeTwoMap)
    (cokernel.condition p1FreeTwoMap) (cokernelIsCokernel p1FreeTwoMap)

instance : p1FreeTwoPresentation.IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite (Fin 1))⟩
  finite_relations := inferInstanceAs (Finite (Fin 1))

/-- One actual generator and one actual relation give the torsion sheaf's finite presentation. -/
def p1TwoCokernelPresentation : SheafOfModules.Presentation p1TwoCokernel :=
  SheafOfModules.Presentation.of_isIso p1FreeTwoCokernelIso.hom p1FreeTwoPresentation

instance p1TwoCokernelPresentation_isFinite : p1TwoCokernelPresentation.IsFinite := by
  dsimp [p1TwoCokernelPresentation]
  infer_instance

instance p1TwoCokernel_isFinitePresentation : p1TwoCokernel.IsFinitePresentation :=
  ArithCoh.ClosedImmersion.isFinitePresentation_of_presentation _ p1TwoCokernelPresentation

/-- Two annihilates the actual sheaf, by the cokernel universal property. -/
theorem p1TwoCokernel_two_id : (2 : ℤ) • 𝟙 p1TwoCokernel = 0 := by
  apply (cancel_epi p1TwoCokernelπ).mp
  change p1TwoCokernelπ ≫ ((2 : ℤ) • 𝟙 _) = p1TwoCokernelπ ≫ 0
  rw [Preadditive.comp_zsmul, Category.comp_id, comp_zero]
  have h := cokernel.condition p1TwoTwistMap
  change ((2 : ℤ) • 𝟙 _) ≫ p1TwoCokernelπ = 0 at h
  simpa only [Preadditive.zsmul_comp, Category.id_comp] using h

/-- The actual augmentation consumer accepts this cokernel sheaf. -/
theorem p1TwoCokernel_augmentation_quasiIso :
    QuasiIso (s3bAugmentation ℤ 1 p1TwoCokernel (by decide)) :=
  s3bAugmentation_quasiIso ℤ 1 p1TwoCokernel (by decide)

/-- The sealed all-column trace also accepts the same actual torsion sheaf. -/
theorem p1TwoCokernel_trace_quasiIso :
    QuasiIso (s3bTotalTraceMap ℤ 1 p1TwoCokernel (by decide)) :=
  s3bTotalTraceMap_quasiIso ℤ 1 p1TwoCokernel (by decide)

/-- Multiplication by two is injective on every structure-sheaf section module.
Affine-local torsion-freeness is obtained from the proved flatness of P1 over Z. -/
theorem p1Two_structure_sections_injective (W : (space ℤ 1).Opens) :
    Function.Injective (fun x : Γ(space ℤ 1, W) => (2 : ℤ) • x) := by
  intro x y h
  let I := {U : (space ℤ 1).Opens // IsAffineOpen U ∧ U ≤ W}
  have hcov : W ≤ ⨆ i : I, i.1 := by
    intro z hz
    obtain ⟨U, hU, hzU, hUW⟩ :=
      (Opens.isBasis_iff_nbhd.mp (space ℤ 1).isBasis_affineOpens) hz
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, hUW⟩, hzU⟩
  apply (space ℤ 1).sheaf.eq_of_locally_eq' (fun i : I => i.1) W
    (fun i => homOfLE i.2.2) hcov x y
  intro i
  haveI : Module.IsTorsionFree ℤ Γ(space ℤ 1, i.1) :=
    isTorsionFree_sections_of_flat (CommRingCat.of ℤ) (p1Struct ℤ) i.2.1
  have hr : Function.Injective (fun z : Γ(space ℤ 1, i.1) => (2 : ℤ) • z) :=
    (IsRegular.of_ne_zero (show (2 : ℤ) ≠ 0 by decide)).isSMulRegular
  apply hr
  simpa only [map_zsmul] using congrArg (ArithCoh.Geom.resO i.2.2) h

/-- The left map of the actual two-term presentation is a genuine sheaf monomorphism. -/
instance p1TwoTwistMap_mono : Mono p1TwoTwistMap := by
  haveI : Mono p1TwoTwistMap.val := PresheafOfModules.mono_of_injective (fun {U} => by
    intro x y h
    have h2 : (2 : ℤ) • x = (2 : ℤ) • y := by
      change p1TwoTwistMap.app U.unop x = p1TwoTwistMap.app U.unop y at h
      simpa only [p1TwoTwistMap_app, two_smul] using h
    have he : (PNTwist_zero_iso ℤ 1).hom.app U.unop x =
        (PNTwist_zero_iso ℤ 1).hom.app U.unop y := by
      apply p1Two_structure_sections_injective U.unop
      simpa only [map_zsmul] using
        congrArg ((PNTwist_zero_iso ℤ 1).hom.app U.unop) h2
    have hv := congrArg ((PNTwist_zero_iso ℤ 1).inv.app U.unop) he
    simpa only [← AddCommGrpCat.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id, Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply] using hv)
  exact (SheafOfModules.forget (space ℤ 1).ringCatSheaf).mono_of_mono_map
    (inferInstanceAs (Mono p1TwoTwistMap.val))

/-- The two-term presentation is short exact as actual sheaves of abelian groups. -/
def p1TwoCokernelAbSequence :=
  (ShortComplex.cokernelSequence p1TwoTwistMap).map (moduleSheafToAb (space ℤ 1))

theorem p1TwoCokernelAbSequence_shortExact : p1TwoCokernelAbSequence.ShortExact := by
  have h : (ShortComplex.cokernelSequence p1TwoTwistMap).ShortExact := {
    exact := ShortComplex.cokernelSequence_exact p1TwoTwistMap
    mono_f := inferInstanceAs (Mono p1TwoTwistMap) }
  exact h.map_of_exact (moduleSheafToAb (space ℤ 1))

/-- The one monomial in degree zero. -/
instance p1ZeroH0IndexUnique : Unique (H0Idx 1 0) where
  default := ⟨fun _ => 0, by simp⟩
  uniq a := by
    apply Subtype.ext
    funext i
    have h := a.2
    simp only [Finset.sum_eq_zero_iff] at h
    exact h i (Finset.mem_univ i)

/-- Actual global sections of the source/target O are Z. -/
def p1ZeroSectionsEquiv : Γ(PNTwist ℤ 1 0, ⊤) ≃+ ℤ := by
  letI : Module ℤ (HR (pnBase ℤ 1) (PNTwist ℤ 1 0) 0) :=
    (baseAction (pnBase ℤ 1) (PNTwist ℤ 1 0)).h'Module 0 ⊤
  letI : Module ℤ (H0Idx 1 0 →₀ ℤ) := Finsupp.module (H0Idx 1 0) ℤ
  let e :=
    pn_sheafH0_equiv_finsupp (R := ℤ) (N := 1) (by decide) 0 (by decide)
  exact (H0AddEquiv (modAb (PNTwist ℤ 1 0)) ⊤).symm.trans
    (e.toAddEquiv.trans (Finsupp.LinearEquiv.finsuppUnique ℤ ℤ (H0Idx 1 0)).toAddEquiv)

/-- The actual global quotient map, in the proved Z coordinates on O. -/
def p1TwoCokernelGlobalClass : ℤ →ₗ[ℤ] Γ(p1TwoCokernel, ⊤) :=
  (p1TwoCokernelπ.app ⊤).hom.toIntLinearMap.comp p1ZeroSectionsEquiv.symm.toIntLinearEquiv.toLinearMap

/-- Exactness computes the kernel of the actual global quotient map. -/
theorem p1TwoCokernelGlobalClass_ker :
    LinearMap.ker p1TwoCokernelGlobalClass = Ideal.span ({2} : Set ℤ) := by
  ext n
  constructor
  · intro hn
    obtain ⟨s, hs⟩ := sections_exact p1TwoCokernelAbSequence_shortExact ⊤
      (p1ZeroSectionsEquiv.symm n) (show p1TwoCokernelπ.app ⊤ _ = 0 from hn)
    change p1TwoTwistMap.app ⊤ s = p1ZeroSectionsEquiv.symm n at hs
    rw [p1TwoTwistMap_app, ← two_smul ℤ s] at hs
    have hn' : (2 : ℤ) * p1ZeroSectionsEquiv s = n := by
      simpa only [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul] using
        congrArg p1ZeroSectionsEquiv hs
    rw [Ideal.mem_span_singleton]
    exact ⟨p1ZeroSectionsEquiv s, hn'.symm⟩
  · intro hn
    rw [Ideal.mem_span_singleton] at hn
    obtain ⟨m, rfl⟩ := hn
    have h := congrArg (fun f => f.app ⊤ (p1ZeroSectionsEquiv.symm m))
      (cokernel.condition p1TwoTwistMap)
    change p1TwoCokernelπ.app ⊤ (p1TwoTwistMap.app ⊤ (p1ZeroSectionsEquiv.symm m)) = 0 at h
    rw [p1TwoTwistMap_app, ← two_smul ℤ _] at h
    change p1TwoCokernelπ.app ⊤ (p1ZeroSectionsEquiv.symm (2 * m)) = 0
    rw [two_mul, map_add]
    simpa only [two_smul] using h

/-- H1(O)=0 makes the actual global quotient map surjective. -/
theorem p1TwoCokernelGlobalClass_surjective : Function.Surjective p1TwoCokernelGlobalClass := by
  intro s
  haveI : Subsingleton ((modAb (PNTwist ℤ 1 0)).H' 1 ⊤) :=
    pn_sheafHN_subsingleton (R := ℤ) (N := 1) (by decide) 0 (by decide)
  let x := (H0AddEquiv (modAb p1TwoCokernel) ⊤).symm s
  obtain ⟨y, hy⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₃ _
    p1TwoCokernelAbSequence_shortExact x (show 0 + 1 = 1 by rfl)
    (by
      change (_ : (modAb (PNTwist ℤ 1 0)).H' 1 ⊤) = 0
      exact Subsingleton.elim _ _)
  refine ⟨p1ZeroSectionsEquiv (H0AddEquiv (modAb (PNTwist ℤ 1 0)) ⊤ y), ?_⟩
  have h := congrArg (H0AddEquiv (modAb p1TwoCokernel) ⊤) hy
  rw [H0AddEquiv_comp_mk₀, AddEquiv.apply_symm_apply] at h
  change p1TwoCokernelπ.app ⊤ (p1ZeroSectionsEquiv.symm
    (p1ZeroSectionsEquiv (H0AddEquiv (modAb (PNTwist ℤ 1 0)) ⊤ y))) = s
  simpa only [AddEquiv.symm_apply_apply] using h

/-- The actual sections of O/2O are the cokernel of Z --2--> Z. -/
def p1TwoCokernelGlobalQuotientEquiv :
    (ℤ ⧸ Ideal.span ({2} : Set ℤ)) ≃ₗ[ℤ] Γ(p1TwoCokernel, ⊤) :=
  (Submodule.quotEquivOfEq _ _ p1TwoCokernelGlobalClass_ker.symm).trans
    (p1TwoCokernelGlobalClass.quotKerEquivOfSurjective p1TwoCokernelGlobalClass_surjective)

/-- The actual degree-zero sheaf cohomology, with its Z-module structure, is Z/2. -/
def p1TwoCokernel_H0_equiv :
    HR (pnBase ℤ 1) p1TwoCokernel 0 ≃ₗ[ℤ] ZMod 2 :=
  (H0AddEquiv (modAb p1TwoCokernel) ⊤).toIntLinearEquiv.trans
    (p1TwoCokernelGlobalQuotientEquiv.symm.trans
      (Int.quotientSpanNatEquivZMod 2).toAddEquiv.toIntLinearEquiv)

/-- Nonzero two-torsion belongs to the cohomology of the actual cokernel sheaf. -/
theorem p1TwoCokernel_H0_torsion :
    ∃ x : HR (pnBase ℤ 1) p1TwoCokernel 0, x ≠ 0 ∧ (2 : ℤ) • x = 0 := by
  refine ⟨p1TwoCokernel_H0_equiv.symm 1, ?_, ?_⟩
  · intro h
    have h' := congrArg p1TwoCokernel_H0_equiv h
    exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using h')
  · apply p1TwoCokernel_H0_equiv.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, map_zero]
    decide

/-- The torsion is not excluded by a hidden flatness premise on H0. -/
theorem p1TwoCokernel_H0_not_flat :
    ¬ Module.Flat ℤ (HR (pnBase ℤ 1) p1TwoCokernel 0) := by
  intro hflat
  letI := hflat
  obtain ⟨x, hx, htwo⟩ := p1TwoCokernel_H0_torsion
  exact hx ((Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := HR (pnBase ℤ 1) p1TwoCokernel 0)
    (mem_nonZeroDivisors_of_ne_zero (show (2 : ℤ) ≠ 0 by decide))).right_eq_zero_of_smul htwo)

end ArithCoh.PNSerre
