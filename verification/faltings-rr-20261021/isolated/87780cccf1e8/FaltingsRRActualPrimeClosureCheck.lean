import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry

/-! PRIVATE actual-prime closure/kernel binding check. SOURCE ONLY / UNCOMPILED.
This is an exact-carrier extraction from FaltingsRRActualPrimeGeometry.lean,
not a new geometric framework, supplied decomposition, or final RR claim.
It consumes only the accepted actual vertical geometry cut. No compiler has
been run for this file. The checked signed decomposition is unchanged. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev actualRRPrime :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

/-- The actual reduced closed prime closure, on the original surface. -/
private def actualRRPrimeClosureIdeal (p : actualRRPrime C) :
    C.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure ({p.1} : Set C.X))

private abbrev actualRRPrimeClosure (p : actualRRPrime C) : Scheme :=
  (actualRRPrimeClosureIdeal C p).subscheme

private def actualRRPrimeImmersion (p : actualRRPrime C) :
    actualRRPrimeClosure C p ⟶ C.X :=
  (actualRRPrimeClosureIdeal C p).subschemeι

private theorem actualRRPrimeImmersion_isClosedImmersion (p : actualRRPrime C) :
    IsClosedImmersion (actualRRPrimeImmersion C p) := by
  change IsClosedImmersion (actualRRPrimeClosureIdeal C p).subschemeι
  infer_instance

private theorem actualRRPrimeClosureToBase_isProper (p : actualRRPrime C) :
    IsProper (actualRRPrimeImmersion C p ≫ C.f) := by
  letI := actualRRPrimeImmersion_isClosedImmersion C p
  letI := C.proper
  infer_instance

private theorem actualRRPrimeImmersion_kernel (p : actualRRPrime C) :
    (actualRRPrimeImmersion C p).ker = actualRRPrimeClosureIdeal C p :=
  Scheme.IdealSheafData.ker_subschemeι _

private theorem actualRRPrimeImmersion_range (p : actualRRPrime C) :
    Set.range (actualRRPrimeImmersion C p) = closure ({p.1} : Set C.X) := by
  rw [actualRRPrimeImmersion, Scheme.IdealSheafData.range_subschemeι]
  rfl

/-- A vertical prime's finite base place is extracted from its actual image.
The caller does not supply a possibly unrelated place or image equation. -/
private def actualRRVerticalPlace (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨(C.f p.1).asIdeal, (C.f p.1).isPrime, hp⟩

private theorem actualRRVerticalPlace_image (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :
    C.f p.1 = originalFiniteBasePrime (actualRRVerticalPlace C p hp) := by
  apply PrimeSpectrum.ext
  rfl

/-- Exact scheme-theoretic vertical-prime identification, not merely equality
of ranges. Mathlib map_vanishingIdeal supplies the original radical ideal. -/
private theorem actualRRPrimeClosureIdeal_eq_verticalKernel
    (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    actualRRPrimeClosureIdeal C p =
      (originalVerticalComponentImmersion C p
        (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)).ker := by
  let v := actualRRVerticalPlace C p hp
  let hx := actualRRVerticalPlace_image C p hp
  let j := C.f.fiberι (originalFiniteBasePrime v)
  have himage : j '' (originalVerticalComponentSupport C p v hx :
      Set (C.f.fiber (originalFiniteBasePrime v))) = closure ({p.1} : Set C.X) := by
    calc
      _ = Set.range (originalVerticalComponentImmersion C p v hx) := by
        change j '' _ = Set.range
          (j ∘ (originalVerticalComponentIdeal C p v hx).subschemeι)
        rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι]
        rfl
      _ = _ := originalVerticalComponentImmersion_range C p v hx
  change actualRRPrimeClosureIdeal C p =
    (originalVerticalComponentImmersion C p v hx).ker
  rw [originalVerticalComponentImmersion_kernel, originalVerticalComponentIdeal,
    Scheme.IdealSheafData.map_vanishingIdeal]
  unfold actualRRPrimeClosureIdeal
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply TopologicalSpace.Closeds.ext
  change closure ({p.1} : Set C.X) = closure (j '' _)
  rw [himage, closure_closure]


/- The next horizontal finite-field application is the EXISTING theorem

   IsFinite.of_isProper_of_locallyQuasiFinite
     (actualRRPrimeImmersion C p ≫ C.f)

from Mathlib.AlgebraicGeometry.ZariskisMainTheorem. IsProper is constructed
above; the missing input is exactly

   LocallyQuasiFinite (actualRRPrimeImmersion C p ≫ C.f)

under hp : (C.f p.1).asIdeal = ⊥. A source-faithful sufficient leaf, using
LocallyQuasiFinite.of_finite_preimage_singleton and the existing finite-type
instance, is

   ∀ b : Spec (CommRingCat.of (𝓞 K)),
     ((actualRRPrimeImmersion C p ≫ C.f) ⁻¹' {b}).Finite.

No producer for this actual horizontal closure was found in the inspected
accepted owners; the vertical generalization lemma applies over a NONZERO
base prime and does not supply it. This is a visibly absent application,
not a new hypothesis, axiom, admitted theorem, or rebuilding of dimension
or proper/quasi-finite theory. Flat/Cartier fields remain after this leaf. -/

#print axioms actualRRPrimeImmersion_isClosedImmersion
#print axioms actualRRPrimeClosureToBase_isProper
#print axioms actualRRPrimeImmersion_kernel
#print axioms actualRRPrimeImmersion_range
#print axioms actualRRVerticalPlace_image
#print axioms actualRRPrimeClosureIdeal_eq_verticalKernel

end ArithCoh.Faltings.RiemannRochConstruction
