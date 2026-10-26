import FaltingsPrimeHorizontalSupportAttachment
import FaltingsRRCanonicalDualInsertionRow
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.RelativeCanonical.GeometricComplexPointFibre
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! SOURCE ONLY. A point-supported section of the ACTUAL complex dual quotient.
This uses the existing literal support split, its checked projection-normalized
comparison to arithmeticComplexSupport, and ordinary sheaf gluing only.
The output therefore has EXACTLY the supported quotient carrier of the checked
arithmeticOriginalQuotientH0, with no new quotient-comparison map.
The input is an actual fibre vector, not a scalar coordinate, trace, or duality
premise. The residue application must insert the original adjunction vector;
this file alone does NOT call an arbitrary vector the normalized residue unit. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K
  (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))
local notation "Dσ" => arithmeticComplexSupport C.toProjectiveFlatRelativeCurve σ E
local notation "iσ" => arithmeticComplexSupportInclusion C.toProjectiveFlatRelativeCurve σ E
local notation "pσ" => primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ
local notation "eσ" => primeHorizontalOriginalSupportSplit C.toProjectiveFlatRelativeCurve E σ ≪≫
  primeHorizontalActualSupportIso C.toProjectiveFlatRelativeCurve E σ
local notation "Wσ" => complexLine C.toProjectiveFlatRelativeCurve σ
  (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
local notation "Fσ" => (Scheme.Modules.pullback iσ).obj Wσ

private abbrev residueSupportComponent (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Spec (CommRingCat.of ℂ) ⟶ Dσ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Sigma.ι (fun _ : J => Spec (CommRingCat.of ℂ)) j ≫ (eσ).hom
private instance residueSupportComponent_open (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsOpenImmersion (residueSupportComponent C E σ j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  dsimp only [residueSupportComponent]
  infer_instance
private abbrev residueSupportOpen (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Dσ).Opens :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  residueSupportComponent C E σ j ''ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens)

/-- Both pullback comparisons retain the original component identity. -/
private def residueSupportFibreIso (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback (pσ j).val).obj Wσ ≅
      (Scheme.Modules.pullback (residueSupportComponent C E σ j)).obj Fσ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.pullbackCongr
    (primeHorizontalActualSupport_component C.toProjectiveFlatRelativeCurve E σ j).symm).app Wσ ≪≫
      (Scheme.Modules.pullbackComp (residueSupportComponent C E σ j) iσ).symm.app Wσ

private def residueSupportLocalSection (j : J)
    (v : GeometricComplexPointFibre Wσ (pσ j).val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(Fσ, residueSupportOpen C E σ j) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((Scheme.Modules.restrictFunctorIsoPullback
    (residueSupportComponent C E σ j)).inv.app Fσ).app ⊤
      ((residueSupportFibreIso C E σ j).hom.app ⊤ v)

private theorem residueSupportOpen_cover :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (⊤ : (Dσ).Opens) ≤ ⨆ j : J, residueSupportOpen C E σ j := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro z _
  obtain ⟨y, hy⟩ := (eσ).hom.homeomorph.surjective z
  obtain ⟨⟨j, u⟩, hu⟩ := (AlgebraicGeometry.sigmaMk
    (fun _ : J => Spec (CommRingCat.of ℂ))).surjective y
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨j, u, trivial, ?_⟩
  change (eσ).hom (Sigma.ι (fun _ : J => Spec (CommRingCat.of ℂ)) j u) = z
  rw [← AlgebraicGeometry.sigmaMk_mk, hu]
  exact hy

private theorem residueSupportOpen_inf (j k : J) (hjk : j ≠ k) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    residueSupportOpen C E σ j ⊓ residueSupportOpen C E σ k = ⊥ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply le_antisymm _ bot_le
  rintro z ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
  have h := (eσ).hom.homeomorph.injective (hu.trans hv.symm)
  have h' := (AlgebraicGeometry.sigmaι_eq_iff
    (fun _ : J => Spec (CommRingCat.of ℂ)) j k u v).mp h
  exact (hjk (congrArg Sigma.fst h')).elim

private theorem residueSupportSections_glue
    (v : ∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃! s : Γ(Fσ, ⊤), ∀ j : J,
      (Fσ).presheaf.map (homOfLE (show residueSupportOpen C E σ j ≤ ⊤ from le_top)).op s =
        residueSupportLocalSection C E σ j (v j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := residueSupportOpen C E σ
  let sf := fun j => residueSupportLocalSection C E σ j (v j)
  have hcompat : TopCat.Presheaf.IsCompatible (modAb Fσ).1 U sf := by
    intro j k
    by_cases hjk : j = k
    · subst k
      rfl
    · apply (Fσ).isSheaf.section_ext
      intro z hz
      have hbot : U j ⊓ U k = ⊥ := residueSupportOpen_inf C E σ j k hjk
      rw [hbot] at hz
      exact hz.elim
  exact TopCat.Sheaf.existsUnique_gluing' (modAb Fσ) U ⊤ (fun _ => homOfLE le_top)
    (residueSupportOpen_cover C E σ) sf hcompat

/-- Extend a specified ACTUAL fibre vector by zero on every other original
split component, and return it in the original supported quotient sheaf. -/
def primeHorizontalSupportedPointSection (j : J)
    (v : GeometricComplexPointFibre Wσ (pσ j).val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(restrictQuot iσ Wσ, ⊤) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ArithCoh.ClosedImmersion.globalSectionsEquiv iσ Fσ).symm
    (Classical.choose (residueSupportSections_glue C E σ (Pi.single j v)))

/-- Literal component readback, with no coordinate or trace normalization. -/
theorem primeHorizontalSupportedPointSection_component (j : J)
    (v : GeometricComplexPointFibre Wσ (pσ j).val) (k : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Fσ).presheaf.map (homOfLE (show residueSupportOpen C E σ k ≤ ⊤ from le_top)).op
      (ArithCoh.ClosedImmersion.globalSectionsEquiv iσ Fσ
        (primeHorizontalSupportedPointSection C E σ j v)) =
      residueSupportLocalSection C E σ k
        (Pi.single (M := fun k : J => GeometricComplexPointFibre Wσ (pσ k).val) j v k) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [primeHorizontalSupportedPointSection, AddEquiv.apply_symm_apply]
  exact (Classical.choose_spec (residueSupportSections_glue C E σ (Pi.single j v))).1 k

end ArithCoh.Faltings.RiemannRochConstruction
