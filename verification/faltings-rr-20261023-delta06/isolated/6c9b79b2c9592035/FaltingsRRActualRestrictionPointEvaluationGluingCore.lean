import FaltingsRRActualRestrictionPointEvaluationInverseCore
import FaltingsRRActualRestrictionSectionsPointEvaluation
import FaltingsRRActualRestrictionPointEvaluationPrefix
import FaltingsRRActualRestrictionGreenFrame
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The inverse of the already fixed original support evaluation.
The gluing body is the existing original disjoint-support gluing construction,
now applied to the actual arbitrary coefficient N instead of the Serre target.
No new split, fibre coordinate, metric, or comparison map is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical
local macro "restrictionSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ) (N : C.X.Modules)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra;
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "Dσ" => arithmeticComplexSupport C σ E
local notation "iσ" => arithmeticComplexSupportInclusion C σ E
local notation "pσ" => primeHorizontalOriginalPoint C E σ
local notation "eσ" => primeHorizontalOriginalSupportSplit C E σ ≪≫
  primeHorizontalActualSupportIso C E σ
local notation "Wσ" => complexLine C σ N
local notation "Fσ" => (Scheme.Modules.pullback iσ).obj Wσ
local instance : Algebra ℂ Γ(Dσ, ⊤) := (arithmeticComplexSupportMap C σ E).sectionsAlgebra ⊤
local instance : Module ℂ Γ(Fσ, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Dσ, ⊤))

local macro "actualRRRestrictionSupportOpen" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportOpen)
local macro "actualRRRestrictionSupportPoint_base" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportPoint_base)
local macro "actualRRRestrictionSupportFibreIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportFibreIso)
local macro "actualRRRestrictionSupportLocalSection" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection)
local macro "actualRRRestrictionSupportLocalSection_injective" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection_injective)

local macro "actualRRRestrictionSectionsPointEvaluation" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionSectionsPointEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSectionsPointEvaluation)

local macro "actualRRRestrictionSupportLocalSection_evaluation" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationInverseCore
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRRestrictionSupportLocalSection_evaluation)


#eval do
  let err ← IO.getStderr
  err.putStrLn "RR_GLUING_CORE before cover"
  err.flush

private theorem actualRRRestrictionSupportOpen_cover :
    (⊤ : (Dσ).Opens) ≤ ⨆ j : J, actualRRRestrictionSupportOpen C E σ j := by
  intro z _
  obtain ⟨y, hy⟩ := (eσ).hom.homeomorph.surjective z
  simp only [Scheme.Hom.homeomorph_apply] at hy
  obtain ⟨⟨j, u⟩, hu⟩ := (AlgebraicGeometry.sigmaMk
    (fun _ : J => Spec (CommRingCat.of ℂ))).surjective y
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨j, u, trivial, ?_⟩
  change (eσ).hom (Sigma.ι (fun _ : J => Spec (CommRingCat.of ℂ)) j u) = z
  rw [← AlgebraicGeometry.sigmaMk_mk, hu, hy]


#eval do
  let err ← IO.getStderr
  err.putStrLn "RR_GLUING_CORE after cover; before inf"
  err.flush

private theorem actualRRRestrictionSupportOpen_inf (j k : J) (hjk : j ≠ k) :
    actualRRRestrictionSupportOpen C E σ j ⊓ actualRRRestrictionSupportOpen C E σ k = ⊥ := by
  apply le_antisymm _ bot_le
  rintro z ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
  have h := (eσ).hom.homeomorph.injective (hu.trans hv.symm)
  have h' := (AlgebraicGeometry.sigmaι_eq_iff
    (fun _ : J => Spec (CommRingCat.of ℂ)) j k u v).mp h
  exact (hjk (congrArg Sigma.fst h')).elim


#eval do
  let err ← IO.getStderr
  err.putStrLn "RR_GLUING_CORE after inf; before glue"
  err.flush

private theorem actualRRRestrictionSupportSections_glue
    (v : ∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) :
    ∃! s : Γ(Fσ, ⊤), ∀ j : J,
      (Fσ).presheaf.map
          (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤ from le_top)).op s =
        actualRRRestrictionSupportLocalSection C E σ N j (v j) := by
  let U := actualRRRestrictionSupportOpen C E σ
  let sf := fun j => actualRRRestrictionSupportLocalSection C E σ N j (v j)
  have hcompat : TopCat.Presheaf.IsCompatible (modAb Fσ).1 U sf := by
    intro j k
    by_cases hjk : j = k
    · subst k
      rfl
    · apply (Fσ).isSheaf.section_ext
      intro z hz
      have hbot : U j ⊓ U k = ⊥ := actualRRRestrictionSupportOpen_inf C E σ j k hjk
      rw [hbot] at hz
      exact hz.elim
  exact TopCat.Sheaf.existsUnique_gluing' (modAb Fσ) U ⊤ (fun _ => homOfLE le_top)
    (actualRRRestrictionSupportOpen_cover C E σ) sf hcompat


#eval do
  let err ← IO.getStderr
  err.putStrLn "RR_GLUING_CORE after glue"
  err.flush

end ArithCoh.Faltings.RiemannRochConstruction
