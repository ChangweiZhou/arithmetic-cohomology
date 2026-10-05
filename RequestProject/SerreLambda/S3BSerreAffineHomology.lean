module

public import RequestProject.SerreLambda.S3BSerreHomology
public import RequestProject.TwistGeneration.KernelClosure
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.Projective.QcohAffineVanishing

/-! Affine sections of the original all-column S3B dual complex have homology
only in the regular-immersion codimension. In that degree the actual global
cycle projection identifies homology with sections of the independently
defined geometric Serre target. Exactness is passed to sections only on
affine opens, using quasicoherence of the actual kernels. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
  ArithCoh.TwistGeneration ArithCoh.SheafCoh ArithCoh.ProjectiveFiniteness

namespace ArithCoh.SerreLambda

/-- Pin the nominal scheme-module category while retaining literal evaluation. -/
local instance {Y : Scheme.{0}} (V : Y.Opens) :
    Functor.PreservesZeroMorphisms (C := Y.Modules)
      (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)) where
  map_zero _ _ := rfl

section AffineEvaluation

variable {Y : Scheme.{0}}

local instance (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The actual sections of an epimorphism with quasicoherent kernel are
surjective on every affine open. -/
theorem serreAffineSections_surjective {M P : Y.Modules} (f : M ⟶ P)
    [Epi f] [(kernel f).IsQuasicoherent] (V : Y.Opens) (hV : IsAffineOpen V) :
    Function.Surjective (f.app V) :=
  sections_g_surjective_of_cechRefinable (abelianKernelSequence_shortExact f) V
    (cechRefinable_of_localizesOn hV
      (localizesOn_of_isQuasicoherent (kernel f) hV))

/-- Exactness of a genuine quasicoherent short complex survives evaluation
on an affine open, by lifting through its actual kernel. -/
theorem serreAffineEvaluation_exact (S : ShortComplex Y.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hS : S.Exact) (V : Y.Opens) (hV : IsAffineOpen V) :
    (S.map (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V))).Exact := by
  let E := SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)
  haveI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let b : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  haveI : (kernel S.g).IsQuasicoherent := kernel_isQuasicoherent S.g
  haveI : (kernel b).IsQuasicoherent := kernel_isQuasicoherent b
  haveI : Epi b := S.exact_iff_epi_kernel_lift.mp hS
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  obtain ⟨z, hz⟩ := moduleSheaf_kernelSection_lift S.g V x hx
  obtain ⟨y, hy⟩ := serreAffineSections_surjective b V hV z
  change E.map b y = z at hy
  change E.map (kernel.ι S.g) z = x at hz
  refine ⟨y, ?_⟩
  have hb : E.map b ≫ E.map (kernel.ι S.g) = E.map S.f := by
    rw [← E.map_comp]
    exact E.congr_map (kernel.lift_ι S.g S.f S.zero)
  calc
    E.map S.f y = E.map (kernel.ι S.g) (E.map b y) :=
      (congrArg (fun f => f y) hb).symm
    _ = x := by rw [hy]; exact hz

/-- Evaluate the actual chosen kernel and its quotient map. This only uses
the supplied evaluated exactness and epimorphy; it does not assert that
evaluation preserves arbitrary cokernels. -/
def serreEvaluatedCochainKernelData
    (K : CochainComplex (SheafOfModules.{0} Y.ringCatSheaf) ℕ) (q : ℕ)
    (d : K.X q ⟶ K.X (q + 1)) (hd : K.d q (q + 1) = d)
    (wd : K.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    (H : SheafOfModules.{0} Y.ringCatSheaf) (π : kernel d ⟶ H)
    (wπ : kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (V : Y.Opens)
    (hπ : ((ShortComplex.mk
      (kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd) π wπ).map
        (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V))).Exact)
    [hπepi : Epi ((SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).map π)] :
    ((((SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).mapHomologicalComplex
      (.up ℕ)).obj K).sc' ((ComplexShape.up ℕ).prev q) q (q + 1)).LeftHomologyData := by
  let E := SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)
  haveI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  haveI : PreservesFiniteLimits E := by
    dsimp only [E]
    infer_instance
  let S := (((E.mapHomologicalComplex (.up ℕ)).obj K).sc'
    ((ComplexShape.up ℕ).prev q) q (q + 1))
  have wi : E.map (kernel.ι d) ≫ S.g = 0 := by
    change E.map (kernel.ι d) ≫ E.map (K.d q (q + 1)) = 0
    rw [hd, ← E.map_comp, kernel.condition, E.map_zero]
  have hi : IsLimit (KernelFork.ofι (E.map (kernel.ι d)) wi) := by
    let e : parallelPair S.g 0 ≅ parallelPair (E.map d) 0 :=
      parallelPair.ext (Iso.refl _) (Iso.refl _)
        (by simpa using E.congr_map hd) (by simp)
    refine IsLimit.postcomposeHomEquiv e _
      (IsLimit.ofIsoLimit (KernelFork.mapIsLimit
        (KernelFork.ofι (kernel.ι d) (kernel.condition d)) (kernelIsKernel d) E) ?_)
    exact Fork.ext (Iso.refl _) (by
      simp [e]
      exact Category.comp_id _)
  let b := kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd
  have hb : hi.lift (KernelFork.ofι S.f S.zero) = E.map b := by
    apply Fork.IsLimit.hom_ext hi
    rw [Fork.IsLimit.lift_ι hi]
    change E.map (K.d ((ComplexShape.up ℕ).prev q) q) =
      E.map b ≫ E.map (kernel.ι d)
    rw [← E.map_comp]
    exact (E.congr_map (kernel.lift_ι d _ wd)).symm
  have hw : hi.lift (KernelFork.ofι S.f S.zero) ≫ E.map π = 0 := by
    rw [hb, ← E.map_comp, wπ, E.map_zero]
  let T := (ShortComplex.mk b π wπ).map E
  have hT : T.Exact := hπ
  haveI : Epi T.g := by
    change Epi (E.map π)
    exact hπepi
  exact {
    K := E.obj (kernel d)
    H := E.obj H
    i := E.map (kernel.ι d)
    π := E.map π
    wi := wi
    hi := hi
    wπ := hw
    hπ := by
      let e : parallelPair (hi.lift (KernelFork.ofι S.f S.zero)) 0 ≅
          parallelPair (E.map b) 0 :=
        parallelPair.ext (Iso.refl _) (Iso.refl _) (by simpa using hb) (by simp)
      refine IsColimit.precomposeInvEquiv e _
        (IsColimit.ofIsoColimit hT.gIsCokernel ?_)
      exact Cofork.ext (Iso.refl _) (by simp [e, T, ShortComplex.map]) }

end AffineEvaluation

section CochainProjection

variable {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℕ) (q : ℕ)
    (h : (K.sc' ((ComplexShape.up ℕ).prev q) q (q + 1)).LeftHomologyData)

/-- Homology is identified by the given actual cycle quotient data. -/
def serreCochainHomologyIsoOfData : K.homology q ≅ h.H :=
  K.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl
    (CochainComplex.next ℕ q) ≪≫ h.homologyIso

/-- The comparison retains the canonical homology projection of the
original complex, on the supplied literal cycles. -/
theorem serreCochainHomologyIsoOfData_projection :
    K.liftCycles h.i (q + 1) (CochainComplex.next ℕ q) h.wi ≫
      K.homologyπ q ≫ (serreCochainHomologyIsoOfData K q h).hom = h.π := by
  let e := K.cyclesIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl
    (CochainComplex.next ℕ q)
  have hc : K.liftCycles h.i (q + 1) (CochainComplex.next ℕ q) h.wi ≫
      e.hom ≫ h.cyclesIso.hom = 𝟙 h.K := by
    apply (cancel_mono h.i).mp
    simp only [Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      e, HomologicalComplex.cyclesIsoSc'_hom_iCycles,
      HomologicalComplex.liftCycles_i, Category.id_comp]
  change K.liftCycles h.i (q + 1) (CochainComplex.next ℕ q) h.wi ≫
    K.homologyπ q ≫
      (K.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl
        (CochainComplex.next ℕ q)).hom ≫ h.homologyIso.hom = h.π
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  simpa only [Category.assoc, Category.id_comp] using congrArg (fun f => f ≫ h.π) hc

end CochainProjection

section DualTerms

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
    (F : (space R N).Modules) [F.IsFinitePresentation]

/-- Every literal complementary finite twist sum is quasicoherent. -/
theorem s3bAffineDualTerm_isQuasicoherent (q : ℕ) :
    (s3bAffineDualTerm R N F q).IsQuasicoherent := by
  unfold s3bAffineDualTerm
  infer_instance

/-- The genuine cycle sheaf is quasicoherent as the actual outgoing kernel. -/
theorem s3bDualCycleSheaf_isQuasicoherent (q : ℕ) :
    (s3bDualCycleSheaf R N F q).IsQuasicoherent := by
  letI := s3bAffineDualTerm_isQuasicoherent R N F q
  letI := s3bAffineDualTerm_isQuasicoherent R N F (q + 1)
  exact kernel_isQuasicoherent (s3bDualSheafDifferential R N F q)

/-- The canonical homology class of a literal cycle section, defined on
every open directly from the original inclusion and homology projection. -/
def s3bDualCycleSectionHomologyMap (V : (space R N).Opens) (q : ℕ) :
    ModuleCat.of Γ(space R N, V) Γ(s3bDualCycleSheaf R N F q, V) ⟶
      (s3bDualSheafSectionComplex R N F V).homology q := by
  let E := SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)
  haveI : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let J := s3bDualSheafSectionComplex R N F V
  let i := E.map (kernel.ι (s3bDualSheafDifferential R N F q))
  have wi : i ≫ J.d q (q + 1) = 0 := by
    change E.map (kernel.ι (s3bDualSheafDifferential R N F q)) ≫
      E.map ((s3bDualSheafComplex R N F).d q (q + 1)) = 0
    rw [s3bDualSheafComplex_d, ← E.map_comp, kernel.condition, E.map_zero]
  exact J.liftCycles i (q + 1) (CochainComplex.next ℕ q) wi ≫ J.homologyπ q

end DualTerms

section AffineConcentration

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)

include A

/-- The original evaluated all-column complex is exact off codimension on
every affine ambient open, with no chart-containment hypothesis. -/
theorem s3bDualSheafSectionComplex_affine_exactAt_of_ne_codimension
    (hL : LocallyRankOne L) (V : (space R N).Opens) (hV : IsAffineOpen V)
    (q : ℕ) (hq : q ≠ c) :
    (s3bDualSheafSectionComplex R N ((Scheme.Modules.pushforward i).obj L) V).ExactAt q := by
  let S := (s3bDualSheafComplex R N ((Scheme.Modules.pushforward i).obj L)).sc q
  letI : S.X₁.IsQuasicoherent := s3bAffineDualTerm_isQuasicoherent R N
    ((Scheme.Modules.pushforward i).obj L) ((ComplexShape.up ℕ).prev q)
  letI : S.X₂.IsQuasicoherent := s3bAffineDualTerm_isQuasicoherent R N
    ((Scheme.Modules.pushforward i).obj L) q
  letI : S.X₃.IsQuasicoherent := s3bAffineDualTerm_isQuasicoherent R N
    ((Scheme.Modules.pushforward i).obj L) ((ComplexShape.up ℕ).next q)
  exact serreAffineEvaluation_exact S
    (s3bDualSheafComplex_exactAt_of_ne_codimension i L A hL q hq) V hV

/-- All actual affine section homology vanishes away from codimension,
including degree zero. -/
theorem s3bDualSheafSectionHomology_affine_isZero_of_ne_codimension
    (hL : LocallyRankOne L) (V : (space R N).Opens) (hV : IsAffineOpen V)
    (q : ℕ) (hq : q ≠ c) :
    IsZero ((s3bDualSheafSectionComplex R N
      ((Scheme.Modules.pushforward i).obj L) V).homology q) :=
  (s3bDualSheafSectionComplex_affine_exactAt_of_ne_codimension i L A hL V hV q hq).isZero_homology

end AffineConcentration

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

/-- Quasicoherence of the actual geometric target pushforward is derived
from its genuine line frames. -/
theorem s3bSerreTargetPushforward_isQuasicoherent :
    ((Scheme.Modules.pushforward C.embedding).obj
      (arithmeticSerreTarget C L hL)).IsQuasicoherent := by
  letI := s3bArithmeticSource_isFinitePresentation C (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL)
  infer_instance

section Presented

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The actual geometric cycle projection has a quasicoherent kernel. -/
theorem s3bSerreCycleMap_kernel_isQuasicoherent :
    (kernel (s3bSerreCycleMap C L hL)).IsQuasicoherent := by
  letI := s3bDualCycleSheaf_isQuasicoherent (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension
  letI := s3bSerreTargetPushforward_isQuasicoherent C L hL
  exact kernel_isQuasicoherent (s3bSerreCycleMap C L hL)

/-- The prescribed global projection is onto on every affine ambient open. -/
theorem s3bSerreCycleMap_affine_surjective
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    Function.Surjective ((s3bSerreCycleMap C L hL).app V) := by
  letI := s3bSerreCycleMap_epi C L hL
  letI := s3bSerreCycleMap_kernel_isQuasicoherent C L hL
  exact serreAffineSections_surjective (s3bSerreCycleMap C L hL) V hV

/-- Affine sections of the literal boundary-cycle-target sequence are exact. -/
theorem s3bSerreCycleShortComplex_affine_exact
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    ((s3bSerreCycleShortComplex C L hL).map
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))).Exact := by
  let S := s3bSerreCycleShortComplex C L hL
  letI : S.X₁.IsQuasicoherent := s3bAffineDualTerm_isQuasicoherent (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) ((ComplexShape.up ℕ).prev C.codimension)
  letI : S.X₂.IsQuasicoherent := s3bDualCycleSheaf_isQuasicoherent (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension
  letI : S.X₃.IsQuasicoherent := s3bSerreTargetPushforward_isQuasicoherent C L hL
  exact serreAffineEvaluation_exact S
    (s3bSerreCycleShortComplex_exact C L hL) V hV

/-- Homology data for the actual affine section complex, with its literal
cycle inclusion and the evaluated original geometric projection. -/
def s3bSerreAffineHomologyData
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    ((s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V).sc'
        ((ComplexShape.up ℕ).prev C.codimension) C.codimension (C.codimension + 1)).LeftHomologyData := by
  let E := SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  letI : Epi (E.map (s3bSerreCycleMap C L hL)) :=
    (ModuleCat.epi_iff_surjective _).mpr (s3bSerreCycleMap_affine_surjective C L hL V hV)
  exact serreEvaluatedCochainKernelData
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualIncomingBoundary_comp (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL) V
    (s3bSerreCycleShortComplex_affine_exact C L hL V hV)

/-- Top homology on every affine ambient open is the actual section module
of the independently constructed geometric Serre target. -/
def s3bSerreAffineHomologyIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    (s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V).homology C.codimension ≅
      ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) :=
  serreCochainHomologyIsoOfData _ C.codimension (s3bSerreAffineHomologyData C L hL V hV)

/-- The top comparison sends each original cycle's canonical homology
class to the prescribed geometric projection of that very section. -/
theorem s3bSerreAffineHomologyIso_projection
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension ≫
      (s3bSerreAffineHomologyIso C L hL V hV).hom =
        (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).map
          (s3bSerreCycleMap C L hL) := by
  simpa only [s3bDualCycleSectionHomologyMap, Category.assoc] using
    serreCochainHomologyIsoOfData_projection
      (s3bDualSheafSectionComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) V) C.codimension
      (s3bSerreAffineHomologyData C L hL V hV)

/-- Representative-level normalization by the exact original global map. -/
theorem s3bSerreAffineHomologyIso_apply_cycle
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    (s3bSerreAffineHomologyIso C L hL V hV).hom
      (s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension z) =
      (s3bSerreCycleMap C L hL).app V z :=
  congrArg (fun f => f z) (s3bSerreAffineHomologyIso_projection C L hL V hV)

end Presented

/-- The arithmetic affine endpoint derives finite presentation from the
given line frames and keeps codimension zero. -/
def arithmeticS3BSerreAffineHomologyIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    (s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V).homology C.codimension ≅
      ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreAffineHomologyIso C L hL V hV

/-- The arithmetic section homology vanishes off codimension on every
affine open; finite presentation is a conclusion of the line-frame input. -/
theorem arithmeticS3BSerreAffineHomology_isZero_of_ne_codimension
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
    (q : ℕ) (hq : q ≠ C.codimension) :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    IsZero ((s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V).homology q) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bDualSheafSectionHomology_affine_isZero_of_ne_codimension
    C.embedding L C.regularImmersion hL V hV q hq

end ArithCoh.SerreLambda
