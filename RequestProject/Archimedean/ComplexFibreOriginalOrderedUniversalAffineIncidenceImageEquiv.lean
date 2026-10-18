import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceIdealAffinePullback
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceKernelLinearEquiv
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Maps

/-!
# Original affine incidence kernel = ACTUAL ideal sheaf on the doubled scheme

Previous sources:
(1) the original double is D=V(I_D) on T with I_D=I1*I2;
(2) the true closed immersion i:D→T gives on an actual affine U⊂T
    a SURJECTIVE ring map ρ:O_T(U)→O_D(i^-1 U)
    with RingHom.ker ρ = I_D(U);
(3) the actual incidence ideal on D satisfies
    (j1.ker)(i^-1 U) = Ideal.map ρ I1(U)
    and symmetrically for j2;
(4) the canonical affine quotient kernel is I1(U)/I_D(U).

We now construct the missing explicit R-LINEAR ISOMORPHISM

     I1(U)/I_D(U)
       ≅ (j1.ker)(i^-1 U),

where R=O_T(U) acts on the target through the ACTUAL original
surjective ρ. It is induced by x ↦ ρ(x), and neither chosen
Cartier equations nor an arbitrary free proxy is assumed.

The GENERIC mathematical lemma works for any surjective ring
homomorphism ρ:R→S, any A⊆B ideals with ker ρ=A:
   B/A ≅ ImageIdeal(ρ,B),
via the first isomorphism theorem. Both the kernel and
surjectivity of the map of ideals are PROVED.

The original specializations use the true global incidence
map-ideal identity and the actual closed immersion quotient
kernel. They hold on all original affine opens, including
the nonreduced diagonal. Sheafification/restriction naturality
and the B-pushforward remain the next edges.

Source only; no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

/-- The true ring map ρ induces an R-linear map of its
actual ideal I to the image ideal in S, where S and its
ideal carry the R-action via ρ. -/
def idealImageLinear
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I : Ideal R) :
    letI : Algebra R S := ρ.toAlgebra
    I →ₗ[R] (I.map ρ) := by
  letI : Algebra R S := ρ.toAlgebra
  refine {
    toFun := fun x => ⟨ρ (x : R), Ideal.mem_map_of_mem ρ x.property⟩
    map_add' := ?_
    map_smul' := ?_
  }
  · intro x y
    apply Subtype.ext
    exact map_add ρ (x : R) (y : R)
  · intro r x
    apply Subtype.ext
    exact map_mul ρ r (x : R)

/-- The ACTUAL kernel is exactly the original kernel ideal,
viewed inside I. No quotient is assumed beforehand. -/
theorem idealImageLinear_ker
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (A I : Ideal R)
    (hker : RingHom.ker ρ = A) :
    letI : Algebra R S := ρ.toAlgebra
    LinearMap.ker (idealImageLinear ρ I) =
      SubmoduleFiltration.inside A I := by
  letI : Algebra R S := ρ.toAlgebra
  ext x
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change ρ (x : R) = 0 ↔ (x : R) ∈ A
  rw [← RingHom.mem_ker, hker]

/-- SURJECTIVITY onto the image ideal really follows from
the true surjectivity of ρ, not from a selected basis. -/
theorem idealImageLinear_surjective
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I : Ideal R)
    (hρ : Function.Surjective ρ) :
    letI : Algebra R S := ρ.toAlgebra
    Function.Surjective (idealImageLinear ρ I) := by
  letI : Algebra R S := ρ.toAlgebra
  intro y
  obtain ⟨x, hx, hxy⟩ :=
    (Ideal.mem_map_iff_of_surjective ρ hρ).mp y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The original ideal quotient B/A is LINEARLY equivalent
to the image ideal B·S for an honest surjective ring map
R→S whose kernel is A. This is Mathlib's first isomorphism
theorem applied to the literal ideal multiplication map. -/
noncomputable def idealSubquotientImageLinearEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (A I : Ideal R)
    (hker : RingHom.ker ρ = A)
    (hρ : Function.Surjective ρ) :
    letI : Algebra R S := ρ.toAlgebra
    (I ⧸ SubmoduleFiltration.inside A I) ≃ₗ[R] (I.map ρ) := by
  letI : Algebra R S := ρ.toAlgebra
  exact
    (Submodule.quotEquivOfEq
      (SubmoduleFiltration.inside A I)
      (LinearMap.ker (idealImageLinear ρ I))
      (idealImageLinear_ker ρ A I hker).symm).trans
      ((idealImageLinear ρ I).quotKerEquivOfSurjective
        (idealImageLinear_surjective ρ I hρ))

/-- The equivalence is induced by restriction of the
ACTUAL original ideal section x to the ACTUAL quotient
closed subscheme, not an arbitrary module coordinate. -/
theorem idealSubquotientImageLinearEquiv_mk
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (A I : Ideal R)
    (hker : RingHom.ker ρ = A)
    (hρ : Function.Surjective ρ) (x : I) :
    (((idealSubquotientImageLinearEquiv ρ A I hker hρ)
      ((SubmoduleFiltration.inside A I).mkQ x)) : S) =
       ρ (x : R) := by
  simp [idealSubquotientImageLinearEquiv, idealImageLinear]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- On EVERY actual original affine open, the intermediate
first section ideal quotient I1/I_D is CANONICALLY the
FIRST incision ideal inside the TRUE original D, with the
source ring action induced from actual geometry. -/
noncomputable def complexFibreOriginalOrderedFirstIncidenceIdeal_affineLinearEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let i := complexFibreOriginalOrderedDoubleImmersion C σ
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) →+*
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
      (i.app U.1).hom
    letI : Algebra Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
      ρ.toAlgebra
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) ≃ₗ[
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
        ((complexFibreOriginalOrderedDoubleFirstSection C σ).ker).ideal
          ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ := by
  dsimp only
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let ρ := (i.app U.1).hom
  letI : Algebra Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
    ρ.toAlgebra
  have hker :
      RingHom.ker ρ = complexFibreOriginalOrderedAffineDoubleIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleIdeal C σ).ker_subschemeι_app U
  let e := idealSubquotientImageLinearEquiv ρ
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    hker
    (complexFibreOriginalOrderedImmersion_affine_surjective C σ U)
  exact e.trans
    (LinearEquiv.ofEq
      ((complexFibreOriginalOrderedAffineFirstIdeal C σ U).map ρ)
      (((complexFibreOriginalOrderedDoubleFirstSection C σ).ker).ideal
        ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩)
      (complexFibreOriginalOrderedFirstIncidenceIdeal_affine_image C σ U)
      |>.restrictScalars Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))

/-- The corresponding actual SECOND incidence ideal on D is
the genuine other-order ideal subquotient I2/(I1I2),
including repeated points and nonreduced diagonal fibres. -/
noncomputable def complexFibreOriginalOrderedSecondIncidenceIdeal_affineLinearEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let i := complexFibreOriginalOrderedDoubleImmersion C σ
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) →+*
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
      (i.app U.1).hom
    letI : Algebra Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
      ρ.toAlgebra
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) ≃ₗ[
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
        ((complexFibreOriginalOrderedDoubleSecondSection C σ).ker).ideal
          ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ := by
  dsimp only
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let ρ := (i.app U.1).hom
  letI : Algebra Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
      Γ(complexFibreOriginalOrderedDoubleScheme C σ, i ⁻¹ᵁ U.1) :=
    ρ.toAlgebra
  have hker :
      RingHom.ker ρ = complexFibreOriginalOrderedAffineDoubleIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleIdeal C σ).ker_subschemeι_app U
  let e := idealSubquotientImageLinearEquiv ρ
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    hker
    (complexFibreOriginalOrderedImmersion_affine_surjective C σ U)
  exact e.trans
    (LinearEquiv.ofEq
      ((complexFibreOriginalOrderedAffineSecondIdeal C σ U).map ρ)
      (((complexFibreOriginalOrderedDoubleSecondSection C σ).ker).ideal
        ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩)
      (complexFibreOriginalOrderedSecondIncidenceIdeal_affine_image C σ U)
      |>.restrictScalars Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))

end ArithCoh.Archimedean
