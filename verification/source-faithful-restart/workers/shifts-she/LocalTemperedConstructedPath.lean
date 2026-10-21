import LocalTemperedAnchoredCompactness
import LocalTemperedEndpointDomination
import LocalTemperedOrbifoldTransport

/-!
The endpoint path assembled from actual corrected-ball geometry and original W10
domination. The construction retains both geometric fields, both algebra maps, both
valuations, and the entire original scheme-level tempered-cover category.
No tempered path or compatible endpoint family is an input.
Draft pending the serialized compiler check of this file and its pending dependencies.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedConstructedPath

variable {K : Type u} [Field K] [CharZero K]
  {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁] [IsSepClosed Ω₀] [IsSepClosed Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁

/-- Construct an UNMARKED natural isomorphism of the actual full tempered fibre functors.
The displayed inputs are precisely the original curve and complete mixed-characteristic
DVR conditions used by the pinned W10 theorem. -/
theorem nonempty_endpointIso (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    Nonempty (Φ₀ ≅ Φ₁) := by
  letI : CharZero Ω₁ := Algebra.charZero_of_charZero K Ω₁
  haveI : IsAlgClosed Ω₁ := inferInstance
  let x : R := (exists_finite_aeval (K := K) hR).choose
  let W₀ := galClassW O R A Ω₀ (Level.IsW x)
  have hdom : IsDominating Φ₀ W₀ :=
    LocalTemperedEndpointDomination.target_isDominating (A := A) V₀ hV₀ p hp hpm hR
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨γ, hγ⟩ := LocalTemperedAnchoredCompactness.exists_compatible_endpoint_family (A := A)
    V₀ hV₀ V₁ hV₁ (x := x) hdom ϖ hϖ
  let η : Φ₀ ⟶ Φ₁ := LocalTemperedCompatibleExtension.transformation (A := A)
    V₀ hV₀ V₁ hV₁ hdom γ hγ
  have hgal : IsGaloisClass Φ₁ W₀ :=
    LocalTemperedEndpointClass.target_isGaloisClass (A := A) (Ω₀ := Ω₀)
      V₁ hV₁ (Level.IsW x)
  have htarget : LocalTemperedCompatibleExtension.TargetDominating (A := A)
      V₀ hV₀ V₁ hV₁ (x := x) :=
    LocalTemperedEndpointDomination.targetDominating (A := A) V₀ hV₀ V₁ hV₁ p hp hpm hR
  have hinj : ∀ X : TempObj O R A, Function.Injective (η.app X) := by
    intro X
    exact LocalTemperedCompatibleExtension.extend_injective (A := A)
      V₀ hV₀ V₁ hV₁ hdom γ hγ X
  have hsurj : ∀ X : TempObj O R A, Function.Surjective (η.app X) := by
    intro X
    exact LocalTemperedCompatibleExtension.extend_surjective_of_target_domination (A := A)
      V₀ hV₀ V₁ hV₁ hdom γ hγ hgal htarget X
  let e (X : TempObj O R A) : (Φ₀).obj X ≃ (Φ₁).obj X :=
    Equiv.ofBijective (η.app X) ⟨hinj X, hsurj X⟩
  refine ⟨NatIso.ofComponents (fun X => (e X).toIso) ?_⟩
  intro X Y f
  ext z
  exact congrArg (fun k => k z) (η.naturality f)

omit [Subsingleton A] in
/-- Construct endpoint transport on the ORIGINAL orbifold, including nontrivial A.
The scheme path is constructed by the preceding theorem, then restricted through
the existing atlas functor and its two original fibre comparisons. The original
ring, endpoint fields, algebra maps, valuations, and all orbifold covers are retained. -/
theorem nonempty_orbifoldEndpointIso (p : ℕ) (hp : p.Prime)
    (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    Nonempty (tempFibre O R A V₀ hV₀ ≅ tempFibre O R A V₁ hV₁) := by
  letI : MulSemiringAction PUnit.{u + 1} R :=
    MulSemiringAction.compHom R (1 : PUnit.{u + 1} →* RingAut R)
  obtain ⟨γ⟩ := nonempty_endpointIso (A := PUnit.{u + 1}) V₀ hV₀ V₁ hV₁ p hp hpm hR
  exact ⟨LocalTemperedOrbifoldTransport.transport (A := A) (A₁ := PUnit.{u + 1})
    V₀ hV₀ V₁ hV₁ γ⟩

end Iut.SourceFaithful.LocalTemperedConstructedPath

#print axioms Iut.SourceFaithful.LocalTemperedConstructedPath.nonempty_endpointIso
#print axioms Iut.SourceFaithful.LocalTemperedConstructedPath.nonempty_orbifoldEndpointIso
