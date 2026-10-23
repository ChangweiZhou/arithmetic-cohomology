module

public import RequestProject.PNSerreDuality.S3BDualCycles
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Sections of the actual S3B cycle sheaf are exactly the actual Hom-row
cocycles. The comparison retains the literal kernel inclusion and the original
term pairing. Its Ext kernel is the image of the original incoming differential,
lifted to that kernel; degree zero is treated separately. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

section EvaluatedKernel

variable {Y : Scheme.{0}} {M P : Y.Modules}

local instance (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Evaluation identifies the genuine sheaf kernel with the ordinary kernel
of the evaluated morphism. -/
def moduleSheafKernelSectionEquiv (f : M ⟶ P) (V : Y.Opens) :
    Γ(kernel f, V) ≃ₗ[Γ(Y, V)] LinearMap.ker (f.val.app (op V)).hom :=
  ((PreservesKernel.iso (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)) f) ≪≫
    ModuleCat.kernelIsoKer
      ((SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).map f)).toLinearEquiv

/-- This isomorphism uses the literal kernel inclusion on underlying sections. -/
theorem moduleSheafKernelSectionEquiv_val (f : M ⟶ P) (V : Y.Opens)
    (z : Γ(kernel f, V)) :
    (moduleSheafKernelSectionEquiv f V z).val =
      ((kernel.ι f).val.app (op V)).hom z := by
  let E := SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)
  change ((PreservesKernel.iso E f).hom ≫
    (ModuleCat.kernelIsoKer (E.map f)).hom ≫
    ModuleCat.ofHom (LinearMap.ker (E.map f).hom).subtype) z =
      E.map (kernel.ι f) z
  rw [ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

theorem moduleSheaf_kernelSection_injective (f : M ⟶ P) (V : Y.Opens) :
    Function.Injective ((kernel.ι f).val.app (op V)).hom := by
  intro x y h
  apply (moduleSheafKernelSectionEquiv f V).injective
  apply Subtype.ext
  simpa only [moduleSheafKernelSectionEquiv_val] using h

/-- Every closed section lifts through the evaluated original kernel inclusion. -/
theorem moduleSheaf_kernelSection_lift (f : M ⟶ P) (V : Y.Opens)
    (y : Γ(M, V)) (hy : (f.val.app (op V)).hom y = 0) :
    ∃ z : Γ(kernel f, V), ((kernel.ι f).val.app (op V)).hom z = y := by
  refine ⟨(moduleSheafKernelSectionEquiv f V).symm ⟨y, hy⟩, ?_⟩
  rw [← moduleSheafKernelSectionEquiv_val, LinearEquiv.apply_symm_apply]

end EvaluatedKernel

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The actual cycle inclusion is injective on every open. -/
theorem s3bDualCycleSection_injective (V : (space R N).Opens) (q : ℕ) :
    Function.Injective (s3bDualCycleSection R N F V q) :=
  moduleSheaf_kernelSection_injective (s3bDualSheafDifferential R N F q) V

/-- The original pairing sends actual cycle-sheaf sections bijectively onto
the actual cocycles of the omega-valued S3B Hom row. -/
theorem s3bDualCycleHomMap_bijective (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    Function.Bijective (s3bDualCycleHomMap R N F V hV a ha q) := by
  constructor
  · intro x y h
    apply s3bDualCycleSection_injective R N F V q
    apply (s3bAffineHomRowTermEquiv R N F V a ha q).injective
    exact congrArg Subtype.val h
  · intro f
    let y := (s3bAffineHomRowTermEquiv R N F V a ha q).symm f.val
    have hy : ((s3bDualSheafDifferential R N F q).val.app (op V)).hom y = 0 := by
      rw [s3bDualSheafDifferential_app_linear R N F V a ha q]
      apply (s3bAffineHomRowTermEquiv R N F V a ha (q + 1)).injective
      have hp : s3bAffineHomRowTermEquiv R N F V a ha q y = f.val :=
        LinearEquiv.apply_symm_apply _ _
      have hc : (s3bAffineHomRow R N F V).d q (q + 1) f.val = 0 :=
        (s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycle_condition f
      exact (s3bAffineHomRowTermEquiv_d R N F V a ha q y).symm.trans
        ((congrArg ((s3bAffineHomRow R N F V).d q (q + 1)) hp).trans
          (hc.trans (map_zero (s3bAffineHomRowTermEquiv R N F V a ha (q + 1))).symm))
    obtain ⟨z, hz⟩ := moduleSheaf_kernelSection_lift
      (s3bDualSheafDifferential R N F q) V y hy
    refine ⟨z, Subtype.ext ?_⟩
    change s3bAffineHomRowTermEquiv R N F V a ha q
      (s3bDualCycleSection R N F V q z) = f.val
    change s3bDualCycleSection R N F V q z = y at hz
    rw [hz]
    exact LinearEquiv.apply_symm_apply _ _

/-- The linear equivalence is the already prescribed cycle-to-Hom map. -/
def s3bDualCycleHomEquiv (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    Γ(s3bDualCycleSheaf R N F q, V) ≃ₗ[Γ(space R N, V)]
      (s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycles
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  LinearEquiv.ofBijective (s3bDualCycleHomMap R N F V hV a ha q)
    (s3bDualCycleHomMap_bijective R N F V hV a ha q)

@[simp]
theorem s3bDualCycleHomEquiv_apply (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F q, V)) :
    s3bDualCycleHomEquiv R N F V hV a ha q z =
      s3bDualCycleHomMap R N F V hV a ha q z := rfl

/-- Every modern Ext class is represented by an actual section of the actual
cycle sheaf, through the original representative map. -/
theorem s3bDualCycleExtMap_surjective (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    Function.Surjective (s3bDualCycleExtMap R N F V hV a ha q) :=
  ((s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycleToExt_surjective
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q).comp
      (s3bDualCycleHomMap_bijective R N F V hV a ha q).surjective

/-- The actual incoming differential lifted through the original sheaf kernel. -/
def s3bDualBoundarySheafMap (q : ℕ) :
    s3bAffineDualTerm R N F q ⟶ s3bDualCycleSheaf R N F (q + 1) :=
  kernel.lift (s3bDualSheafDifferential R N F (q + 1))
    (s3bDualSheafDifferential R N F q) (s3bDualSheafDifferential_comp R N F q)

/-- The literal incoming boundary map on sections. -/
def s3bDualBoundarySection (V : (space R N).Opens) (q : ℕ) :
    Γ(s3bAffineDualTerm R N F q, V) →ₗ[Γ(space R N, V)]
      Γ(s3bDualCycleSheaf R N F (q + 1), V) :=
  ((s3bDualBoundarySheafMap R N F q).val.app (op V)).hom

theorem s3bDualCycleSection_boundary (V : (space R N).Opens) (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, V)) :
    s3bDualCycleSection R N F V (q + 1) (s3bDualBoundarySection R N F V q y) =
      (s3bDualSheafDifferential R N F q).app V y := by
  exact congrArg (fun f : s3bAffineDualTerm R N F q ⟶
      s3bAffineDualTerm R N F (q + 1) => f.app V y)
    (kernel.lift_ι (s3bDualSheafDifferential R N F (q + 1))
      (s3bDualSheafDifferential R N F q) (s3bDualSheafDifferential_comp R N F q))

/-- The original kernel lift is carried to the actual Hom-row boundary. -/
theorem s3bDualBoundarySection_hom (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, V)) :
    (s3bDualCycleHomMap R N F V hV a ha (q + 1)
      (s3bDualBoundarySection R N F V q y)).val =
      (s3bAffineSectionComplex R N F V).d (q + 1) q ≫
        s3bAffineHomRowTermEquiv R N F V a ha q y := by
  change s3bAffineHomRowTermEquiv R N F V a ha (q + 1)
    (s3bDualCycleSection R N F V (q + 1) (s3bDualBoundarySection R N F V q y)) = _
  rw [s3bDualCycleSection_boundary, s3bDualSheafDifferential_app R N F V a ha]
  exact (s3bAffineHomRowTermEquiv_d R N F V a ha q y).symm

/-- A positive-degree actual cycle has zero Ext class exactly when it is an
actual incoming boundary section. -/
theorem s3bDualCycleExtMap_eq_zero_iff_succ
    (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F (q + 1), V)) :
    s3bDualCycleExtMap R N F V hV a ha (q + 1) z = 0 ↔
      ∃ y, s3bDualBoundarySection R N F V q y = z := by
  let P := s3bAffineSectionResolution R N F V hV a ha
  let W := ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)
  change P.linearYonedaCocycleToExt W (q + 1)
    (s3bDualCycleHomMap R N F V hV a ha (q + 1) z) = 0 ↔ _
  rw [← LinearMap.mem_ker, ← P.linearYonedaBoundaries_eq_ker,
    P.mem_linearYonedaBoundaries_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(s3bAffineHomRowTermEquiv R N F V a ha q).symm g, ?_⟩
    apply (s3bDualCycleHomMap_bijective R N F V hV a ha (q + 1)).injective
    apply Subtype.ext
    rw [s3bDualBoundarySection_hom, LinearEquiv.apply_symm_apply]
    exact hg
  · rintro ⟨y, rfl⟩
    exact ⟨s3bAffineHomRowTermEquiv R N F V a ha q y,
      (s3bDualBoundarySection_hom R N F V hV a ha q y).symm⟩

/-- The kernel is the image of the literal incoming boundary map on sections. -/
theorem s3bDualCycleExtMap_ker_succ (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    LinearMap.ker (s3bDualCycleExtMap R N F V hV a ha (q + 1)) =
      LinearMap.range (s3bDualBoundarySection R N F V q) := by
  ext z
  exact s3bDualCycleExtMap_eq_zero_iff_succ R N F V hV a ha q z

/-- Degree zero has no incoming boundaries. The original Ext class map is
therefore injective on actual cycle-sheaf sections. -/
theorem s3bDualCycleExtMap_ker_zero (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    LinearMap.ker (s3bDualCycleExtMap R N F V hV a ha 0) = ⊥ := by
  ext z
  change s3bDualCycleExtMap R N F V hV a ha 0 z = 0 ↔ z = 0
  rw [s3bDualCycleExtMap_apply,
    (s3bAffineSectionResolution R N F V hV a ha).extMk_zero_degree_eq_zero_iff]
  constructor
  · intro hz
    apply s3bDualCycleSection_injective R N F V 0
    apply (s3bAffineHomRowTermEquiv R N F V a ha 0).injective
    simpa only [map_zero] using hz
  · rintro rfl
    simp only [map_zero]

end ArithCoh.SerreLambda
