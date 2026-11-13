import FaltingsRROriginalStandardConormalIdeal
import RequestProject.Archimedean.ComplexFibreConormalBasisTransition

/-! SOURCE ONLY / UNCOMPILED. The actual refined conormal presentation is
factored through the direct pullback of the original standard-open ideal.
Only the existing open refinement is a restriction; subsequent stalk maps
will use pullback. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreConormalChartComparison
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization
open ArithCoh.Archimedean.ComplexFibreConormalDifferentialSquare
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {T : CommRingCat.{0}}
  (h : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
  [IsOpenImmersion (Spec.map h)]
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "U" => standardOpen (𝓞 K) C.dimension i
local notation "hU" => standardOpen_isAffine (𝓞 K) C.dimension i
local notation "I" => immersionIdealSheaf C.embedding
local notation "J" => originalIdealModule C₀ i
local notation "gσ" => (complexFibreCurveChart_isAffineOpen C₀ σ i).fromSpec
local notation "c" => (complexFibreι C₀ σ).app ((C₀).curveStandardOpen i)
local notation "q" => C.embedding.app U
local notation "δ" => q ≫ c
local notation "u" => refinedChartMap C₀ σ i h
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (I).IsQuasicoherent := originalClosedImmersionIdeal_isQuasicoherent C.embedding

/-- Actual composite original ideal scalar, with every original stage retained. -/
abbrev originalRefinedIdealScalar : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,U) ⟶ T :=
  δ ≫ h

/-- The module suffix of the existing receiver, not a replacement conormal. -/
def originalRefinedIdealConormalMap :
    (ModuleCat.extendScalars (originalRefinedIdealScalar C σ i h).hom).obj J ⟶
      extendedConormalModule C₀ σ i h :=
  (ModuleCat.extendScalarsComp (δ).hom h.hom).hom.app J ≫
    (ModuleCat.extendScalars h.hom).map
      ((ModuleCat.extendScalarsComp (q).hom (c).hom).hom.app J ≫
        (originalConormalPolynomialIso C₀ σ i).hom)

/-- Actual original-chart factorization after the prescribed open refinement. -/
theorem originalRefinedConormalIdeal_square :
    (u ≫ complexFibreι C₀ σ) ≫ C.embedding =
      Spec.map (originalRefinedIdealScalar C σ i h) ≫ (hU).fromSpec := by
  change ((Spec.map h ≫ gσ) ≫ complexFibreι C₀ σ) ≫ C.embedding = _
  rw [Category.assoc, Category.assoc,
    ← Category.assoc gσ (complexFibreι C₀ σ),
    originalStandardConormalIdeal_square, Spec.map_comp, Category.assoc]

/-- The literal original pullback prefix of the refined sheaf receiver. -/
def originalRefinedConormalIdealPrefix :
    (complexLine C₀ σ (immersionConormalSheaf C.embedding)).restrict u ≅
      (Scheme.Modules.pullback
        (Spec.map (originalRefinedIdealScalar C σ i h) ≫ (hU).fromSpec)).obj I :=
  refinedOriginalPullbackIso C σ T u (immersionConormalSheaf C.embedding) ≪≫
    (Scheme.Modules.pullbackComp (u ≫ complexFibreι C₀ σ) C.embedding).app I ≪≫
    (Scheme.Modules.pullbackCongr (originalRefinedConormalIdeal_square C σ i h)).app I

/-- Complete original refined receiver, factored without changing any map. -/
theorem originalRefinedConormalIso_ideal :
    (refinedConormalIso C₀ σ i h).hom =
      (originalRefinedConormalIdealPrefix C σ i h).hom ≫
        (originalIdealAffinePullbackIso C.embedding U hU
          (originalRefinedIdealScalar C σ i h)).hom ≫
        (tilde.functor T).map (originalRefinedIdealConormalMap C σ i h) := by
  let e := originalStandardConormalIdealPrefix C₀ σ i
  let d := originalIdealAffinePullbackIso C.embedding U hU δ
  let m := (ModuleCat.extendScalarsComp (q).hom (c).hom).hom.app J ≫
    (originalConormalPolynomialIso C₀ σ i).hom
  have hp := originalIdealAffinePullbackIso_comp C.embedding U hU δ h
  have hm := (affineTildePullbackIso h).hom.naturality m
  have he := (Scheme.Modules.restrictFunctorIsoPullback (Spec.map h)).hom.naturality
    (e.hom ≫ d.hom)
  have ha := originalRestrictPullback_comp (Spec.map h) gσ
    (complexLine C₀ σ (immersionConormalSheaf C.embedding))
  have hb := originalPullbackComp_assoc (Spec.map h) gσ
    (complexFibreι C₀ σ) (immersionConormalSheaf C.embedding)
  have hc := originalPullbackComp_assoc (Spec.map h)
    (gσ ≫ complexFibreι C₀ σ) C.embedding I
  have hg := originalPullbackComp_congr (Spec.map h)
    (originalStandardConormalIdeal_square C₀ σ i) I
  rw [refinedConormalIso, standardConormalIso_factor]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [originalStandardConormalTensorIso_ideal]
  simp only [Functor.map_comp, Category.assoc]
  rw [← he, hm]
  simp only [Functor.comp_map, Category.assoc]
  rw [hp]
  dsimp only [originalRefinedIdealConormalMap, originalRefinedConormalIdealPrefix,
    refinedOriginalPullbackIso, originalStandardConormalIdealPrefix,
    Iso.trans_hom, Functor.mapIso_hom] at *
  simp only [Functor.map_comp, Category.assoc] at *
  rw [← ha, ← hb, ← hc, ← hg]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 1
  subst_vars
  simp only [Scheme.Modules.pullbackCongr, eqToIso_trans,
    Iso.trans_hom, Category.assoc]

end ArithCoh.Faltings.RiemannRochConstruction
