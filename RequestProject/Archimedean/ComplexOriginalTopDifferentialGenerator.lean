import RequestProject.Archimedean.ComplexRefinedAmbientTopComparison
import RequestProject.Archimedean.TopExteriorBasisCoordinate
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Generation by the actual signed original top differential

The ordered coordinate differentials form a basis over the actual original
chart ring. Consequently their signed top wedge generates the original top
exterior module, and its scalar extension generates the actual refined
source. The final extensionality theorem tests arbitrary sheaf morphisms on
the image of this one literal generator under `tilde.toOpen`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Equiv
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison
open ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexOriginalTopDifferentialGenerator

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K)
variable (i : Fin (C.dimension + 1))

local instance originalSectionsAlgebra_ComplexOriginalTopDifferentialGenerator :
    Algebra (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

/-- The original ordered differentials themselves, with their actual scalar
action, are a basis. No replacement differential family is introduced. -/
theorem originalCoordinateDifferentials_exists_basis :
    ∃ b : Module.Basis (Fin C.dimension)
        (originalChartRing C.toProjectiveFlatRelativeCurve i)
        (originalDifferentialModule C i),
      (b : Fin C.dimension → originalDifferentialModule C i) =
        originalCoordinateDifferentials C i := by
  obtain ⟨b, hb⟩ := coordinateSection_exists_baseKaehlerBasis (𝓞 K) C.dimension i
  refine ⟨b.reindex (finSuccAboveEquiv i).symm, ?_⟩
  funext a
  exact (Module.Basis.reindex_apply b (finSuccAboveEquiv i).symm a).trans
    (hb (finSuccAboveEquiv i a))

/-- The signed wedge is formed before scalar extension, over the original
arithmetic chart ring. -/
def signedOriginalTopDifferentialGenerator : originalTopDifferentialModule C i :=
  (-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val •
    exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
      C.dimension (originalCoordinateDifferentials C i)

/-- Every original top differential is a multiple of the literal signed
ordered original differential wedge. -/
theorem originalTopDifferential_exists_smul
    (x : originalTopDifferentialModule C i) :
    ∃ r : originalChartRing C.toProjectiveFlatRelativeCurve i,
      r • signedOriginalTopDifferentialGenerator C i = x := by
  obtain ⟨b, hb⟩ := originalCoordinateDifferentials_exists_basis C i
  let e := topExteriorBasisCoordinate b
  have hx : e x • exteriorPower.ιMulti
      (originalChartRing C.toProjectiveFlatRelativeCurve i) C.dimension b = x := by
    calc
      e x • exteriorPower.ιMulti
          (originalChartRing C.toProjectiveFlatRelativeCurve i) C.dimension b =
          e.symm (e x • (1 : originalChartRing C.toProjectiveFlatRelativeCurve i)) := by
            rw [map_smul, topExteriorBasisCoordinate_symm_one]
      _ = x := by
        simpa only [smul_eq_mul, mul_one] using e.symm_apply_apply x
  have hs : (-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val *
      (-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val = 1 := by
    rw [← mul_pow]
    simp
  refine ⟨e x * (-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val, ?_⟩
  unfold signedOriginalTopDifferentialGenerator
  rw [smul_smul, mul_assoc, hs, mul_one, ← hb]
  exact hx

theorem originalTopDifferential_span_signed_generator :
    Submodule.span (originalChartRing C.toProjectiveFlatRelativeCurve i)
      {signedOriginalTopDifferentialGenerator C i} = ⊤ :=
  (Submodule.span_singleton_eq_top_iff _ _).2
    (originalTopDifferential_exists_smul C i)

/-- Scalar extension preserves an explicitly given cyclic generator. -/
theorem scalarExtension_exists_smul_generator
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (w : M) (hw : ∀ x : M, ∃ r : R, r • w = x)
    (x : (ModuleCat.extendScalars χ).obj M) :
    ∃ s : S, s • ((1 : S) ⊗ₜ[R,χ] w) = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | tmul s m =>
      obtain ⟨r, rfl⟩ := hw m
      refine ⟨χ r * (show S from s), ?_⟩
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
  | add x y hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, add_smul _ _ _⟩

variable (σ : K →+* ℂ) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

/-- The generator of the actual refined source is the scalar extension of
the signed original wedge, with the actual geometric scalar map. -/
def actualSignedOriginalTopDifferentialGenerator :
    actualOriginalTopDifferentialModule C σ i f :=
  (1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
    (actualOriginalChartScalarMap C σ i f).hom]
      signedOriginalTopDifferentialGenerator C i

theorem actualOriginalTopDifferential_exists_smul
    (x : actualOriginalTopDifferentialModule C σ i f) :
    ∃ t : T, t • actualSignedOriginalTopDifferentialGenerator C i σ f = x :=
  scalarExtension_exists_smul_generator
    (actualOriginalChartScalarMap C σ i f).hom
    (originalTopDifferentialModule C i)
    (signedOriginalTopDifferentialGenerator C i)
    (originalTopDifferential_exists_smul C i) x

theorem actualOriginalTopDifferential_span_signed_generator :
    Submodule.span T {actualSignedOriginalTopDifferentialGenerator C i σ f} = ⊤ :=
  (Submodule.span_singleton_eq_top_iff _ _).2
    (actualOriginalTopDifferential_exists_smul C i σ f)

/-- Maps from the actual scalar-extended original top differentials are
determined by the actual signed generator. -/
theorem actualOriginalTopDifferential_hom_ext
    {N : ModuleCat T}
    (u v : actualOriginalTopDifferentialModule C σ i f ⟶ N)
    (h : u (actualSignedOriginalTopDifferentialGenerator C i σ f) =
      v (actualSignedOriginalTopDifferentialGenerator C i σ f)) : u = v := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := actualOriginalTopDifferential_exists_smul C i σ f x
  simp only [map_smul, h]

/-- Arbitrary sheaf maps out of the actual source agree once they agree on
the top-open section of the signed original generator. -/
theorem actualOriginalTopDifferential_tilde_hom_ext
    {N : (Spec T).Modules}
    (u v : tilde (actualOriginalTopDifferentialModule C σ i f) ⟶ N)
    (h : u.app ⊤
        (tilde.toOpen (actualOriginalTopDifferentialModule C σ i f) ⊤
          (actualSignedOriginalTopDifferentialGenerator C i σ f)) =
      v.app ⊤
        (tilde.toOpen (actualOriginalTopDifferentialModule C σ i f) ⊤
          (actualSignedOriginalTopDifferentialGenerator C i σ f))) : u = v := by
  apply ((tilde.adjunction (R := T)).homEquiv _ N).injective
  apply actualOriginalTopDifferential_hom_ext C i σ f
  exact h

end ArithCoh.Archimedean.ComplexOriginalTopDifferentialGenerator
