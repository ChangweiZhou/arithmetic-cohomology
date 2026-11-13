module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry

/-! SOURCE ONLY: literal actual component-kernel identification. Uncompiled. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

/-- The kernel is the actual reduced prime-closure ideal on the original surface. -/
theorem originalVerticalComponentImmersion_kernel_vanishingIdeal :
    (originalVerticalComponentImmersion C x v hx).ker =
      Scheme.IdealSheafData.vanishingIdeal (.closure {x.1}) := by
  rw [originalVerticalComponentImmersion_kernel, originalVerticalComponentIdeal,
    Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  letI := originalVerticalFibre_isClosedImmersion C v
  let j := C.f.fiberι (originalFiniteBasePrime v)
  have hcl := j.isClosedEmbedding.closure_image_eq
    ({originalVerticalFibrePoint C x v hx} : Set (C.f.fiber (originalFiniteBasePrime v)))
  simp only [j, Set.image_singleton, originalVerticalFibrePoint_image] at hcl
  apply TopologicalSpace.Closeds.ext
  change closure (j '' closure {originalVerticalFibrePoint C x v hx}) = closure {x.1}
  rw [← hcl, closure_closure]

/-- On a genuine affine neighborhood this is precisely the original point's prime. -/
theorem originalVerticalComponentImmersion_kernel_idealOn
    (U : C.X.Opens) (hU : IsAffineOpen U) (hxU : x.1 ∈ U) :
    (originalVerticalComponentImmersion C x v hx).ker.ideal ⟨U,hU⟩ =
      (hU.primeIdealOf ⟨x.1,hxU⟩).asIdeal := by
  rw [originalVerticalComponentImmersion_kernel_vanishingIdeal]
  change PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' closure {x.1}) = _
  have heq : hU.fromSpec ⁻¹' ({x.1} : Set C.X) =
      {hU.primeIdealOf ⟨x.1,hxU⟩} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hq
      apply hU.fromSpec.isOpenEmbedding.injective
      exact hq.trans (hU.fromSpec_primeIdealOf ⟨x.1,hxU⟩).symm
    · intro hq
      exact (congrArg hU.fromSpec hq).trans (hU.fromSpec_primeIdealOf ⟨x.1,hxU⟩)
  rw [hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    hU.fromSpec.continuous, heq, PrimeSpectrum.vanishingIdeal_closure,
    PrimeSpectrum.vanishingIdeal_singleton]
end ArithCoh.Faltings.Calculus
