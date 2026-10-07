module

public import RequestProject.SerreLambda.ArithmeticSerreExtTargetNaturality
public import RequestProject.SerreLambda.S3BSerreAffineHomology

/-! The actual affine top-homology identification is prescribed by the
original Ext cocycle map, and therefore by the independent target frame.
These equalities are the representative-level bridge used to detect the
common dual roof square on genuine sheaves. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
section General
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]
  (V : (space R N).Opens) (hV : IsAffineOpen V)
  (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)

/-- The genuine sheaf cycle's homology class is carried to precisely its
original omega-valued projective-resolution cocycle class. -/
theorem s3bDualCycleSectionHomologyMap_ext
    (z : Γ(s3bDualCycleSheaf R N F q, V)) :
    s3bDualSheafSectionExtEquiv R N F V hV a ha q
      (s3bDualCycleSectionHomologyMap R N F V q z) =
        s3bDualCycleExtMap R N F V hV a ha q z := by
  letI : (SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  let J := s3bDualSheafSectionComplex R N F V
  let P := s3bAffineSectionResolution R N F V hV a ha
  let W := ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)
  let H := P.complex.linearYonedaObj Γ(space R N, V) W
  let e := s3bDualSheafSectionHomRowIso R N F V a ha
  let i := (SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).map
    (CategoryTheory.Limits.kernel.ι (s3bDualSheafDifferential R N F q))
  have wi : i ≫ J.d q (q + 1) = 0 := by
    change _ ≫ (SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).map
      ((s3bDualSheafComplex R N F).d q (q + 1)) = 0
    rw [s3bDualSheafComplex_d, ← Functor.map_comp, CategoryTheory.Limits.kernel.condition,
      Functor.map_zero]
  let cy := J.liftCycles i (q + 1) (CochainComplex.next ℕ q) wi
  let y := s3bAffineHomRowTermEquiv R N F V a ha q (s3bDualCycleSection R N F V q z)
  let hy := s3bDualCycleHom_closed R N F V a ha q z
  have hc : HomologicalComplex.cyclesMap e.hom q (cy z) =
      (H.sc q).moduleCatCyclesIso.inv (P.linearYonedaCocycle y hy) := by
    apply (ModuleCat.mono_iff_injective (H.iCycles q)).mp inferInstance
    have hn := congrArg (fun u => u.hom (cy z)) (HomologicalComplex.cyclesMap_i e.hom q)
    change (H.iCycles q) (HomologicalComplex.cyclesMap e.hom q (cy z)) =
      (e.hom.f q) ((J.iCycles q) (cy z)) at hn
    rw [hn]
    have hi := congrArg (fun u => u.hom z)
      (HomologicalComplex.liftCycles_i J i (q + 1) (CochainComplex.next ℕ q) wi)
    change (J.iCycles q) (cy z) = i z at hi
    rw [hi]
    have hπ := congrArg (fun u => u.hom (P.linearYonedaCocycle y hy))
      (ShortComplex.moduleCatCyclesIso_inv_iCycles (H.sc q))
    change (H.iCycles q) ((H.sc q).moduleCatCyclesIso.inv (P.linearYonedaCocycle y hy)) = y at hπ
    rw [hπ]
    rfl
  have hclass : HomologicalComplex.homologyMap e.hom q
      (s3bDualCycleSectionHomologyMap R N F V q z) =
        P.linearYonedaHomologyClass y hy := by
    rw [P.linearYonedaHomologyClass_eq]
    change (cy ≫ J.homologyπ q ≫ HomologicalComplex.homologyMap e.hom q) z = _
    rw [HomologicalComplex.homologyπ_naturality]
    exact congrArg (fun v => (H.homologyπ q) v) hc
  change P.homologyLinearYonedaEquivExt W q
    (HomologicalComplex.homologyMap e.hom q
      (s3bDualCycleSectionHomologyMap R N F V q z)) = _
  rw [hclass, P.homologyLinearYonedaEquivExt_class]
  rfl
end General

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL

/-- Every original affine top-homology class is represented by a section of
the actual original cycle sheaf. -/
theorem s3bSerreAffineHomology_cycle_surjective
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V) :
    Function.Surjective (s3bDualCycleSectionHomologyMap (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension) := by
  intro z
  obtain ⟨s, hs⟩ := s3bSerreCycleMap_affine_surjective C L hL V hV
    ((s3bSerreAffineHomologyIso C L hL V hV).hom z)
  refine ⟨s, ?_⟩
  apply (ModuleCat.mono_iff_injective (s3bSerreAffineHomologyIso C L hL V hV).hom).mp inferInstance
  rw [s3bSerreAffineHomologyIso_apply_cycle, hs]

/-- The existing affine homology-to-target map equals the independently
normalized signed Ext reconstruction on every class, not merely on dimensions. -/
theorem s3bSerreAffineHomologyIso_ext_normalization
    {V : (space (𝓞 K) C.dimension).Opens} (d : SerreAffineFrameData C L hL V)
    (z : (s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V).homology C.codimension) :
    (s3bSerreAffineHomologyIso C L hL V d.affine).hom z =
      serreExtTargetSection C L hL d
        (s3bDualSheafSectionExtEquiv (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L) V d.affine
          d.index.2.1 d.omega C.codimension z) := by
  obtain ⟨s, rfl⟩ := s3bSerreAffineHomology_cycle_surjective C L hL V d.affine z
  rw [s3bSerreAffineHomologyIso_apply_cycle, s3bDualCycleSectionHomologyMap_ext,
    serreExtTargetSection_cycle, s3bSerreCycleMap_app C L hL d]

end Presented
end ArithCoh.SerreLambda
