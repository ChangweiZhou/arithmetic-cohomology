module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentStalkPrime
public import RequestProject.Faltings.Calculus.RegularLocalHeightOneGenerator
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.FunctionField

/-! Genuine regular integral model attachment to the actual component stalk kernel.
Regularity is the defining local embedding-dimension equality, supplied explicitly
for the original surface. The weaker projective-flat curve record is unchanged. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace IsLocalRing
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- Noetherianity of the actual surface is derived from its geometric projectivity. -/
theorem originalProjectiveCurve_isLocallyNoetherian (C : ProjectiveFlatRelativeCurve K) :
    IsLocallyNoetherian C.X := by
  letI := C.proper
  exact LocallyOfFiniteType.isLocallyNoetherian C.f

/-- The original regular integral arithmetic surface supplies genuine
nonzerodivisor generators of the SAME native component stalk-map kernels. -/
theorem originalRegularModel_componentStalk_regularGenerator
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (z : originalVerticalComponentScheme C x v hx) :
    ∃ t : C.X.presheaf.stalk (originalVerticalComponentImmersion C x v hx z),
      RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom =
        Ideal.span {t} ∧ t ≠ 0 ∧
      IsSMulRegular (C.X.presheaf.stalk (originalVerticalComponentImmersion C x v hx z)) t := by
  letI := originalProjectiveCurve_isLocallyNoetherian C
  obtain ⟨hp, hh⟩ := originalVerticalComponent_stalkKernel_prime_height C x v hx z
  letI := hp
  exact local_heightOne_regularGenerator_of_regular_dim_le_two
    (hregular _) (hdim _) _ hh
end ArithCoh.Faltings.Calculus
