import FaltingsRRActualHorizontalGlobalChartChoice
import FaltingsRRActualHorizontalIsolatingAffineOpen

/-! UNCOMPILED SOURCE-ONLY exact application of the preceding chart receivers.
No compiler has run on this source. The arithmetic ideal, tensor chart,
horizontal Cartier divisor, and original support points are unchanged. G is
an already supplied open (the frozen Green open at a support point, or top
away from support). This file constructs no metric or compatibility theorem. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualChartChoice%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGlobalChartChoice
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ)
local notation "E" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local instance : IsIntegral (E).D :=
  (actualLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_field C (E)
local instance : FiniteDimensional K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_finite C (E)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_separable C (E)

/-- The original arithmetic local frame and tensor chart admit the required
common affine refinement at any literal complex point. The finite exclusions
are the same original support points, not a new enumeration or replacement. -/
theorem actualRRHorizontal_originalChart_available
    (q : ComplexRationalPoint C σ) (G : (complexFibre C σ).Opens)
    (hqG : Set.range q.val ⊆ (G : Set (complexFibre C σ))) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∃ (U : C.X.Opens) (hU : IsAffineOpen U)
      (e : (immersionIdealSheaf (i)).restrict U.ι ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf),
      letI : IsAffine U.toScheme := hU
      letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
      letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
        (U.ι ≫ C.f).sectionsAlgebra ⊤
      let u := (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
      letI : IsOpenImmersion u :=
        (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
      ∃ W : (Spec (CommRingCat.of
        (ℂ ⊗[𝓞 K] (U.toScheme.presheaf.obj (Opposite.op ⊤))))).affineOpens,
        let WI : (complexFibre C σ).affineOpens :=
          ⟨u ''ᵁ W.1, W.2.image_of_isOpenImmersion u⟩
        Set.range q.val ⊆ (WI.1 : Set (complexFibre C σ)) ∧ WI.1 ≤ G ∧
        ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
          primeHorizontalOriginalPoint C (E) σ b ≠ q →
            (primeHorizontalOriginalPoint C (E) σ b).val default ∉ WI.1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  obtain ⟨U, hU, hxU, ⟨e₀⟩⟩ :=
    (actualChartChoice% actualRRPrimeNegative_exists_affineFrame)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p)
      (x := complexFibreι C σ (q.val default))
  let e : (immersionIdealSheaf (i)).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf := e₀
  refine ⟨U, hU, e, ?_⟩
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  let u := (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
  letI : IsOpenImmersion u :=
    (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
  have hu : u.opensRange = complexFibreι C σ ⁻¹ᵁ U :=
    (actualChartChoice% actualRRHorizontalAffine_originalTensorChart_opensRange)
      (C := C) (U := U) (hU := hU) (σ := σ)
  have hqu : Set.range q.val ⊆ Set.range u := by
    rintro y ⟨z, rfl⟩
    change q.val z ∈ u.opensRange
    rw [hu]
    change complexFibreι C σ (q.val z) ∈ U
    simpa only [Subsingleton.elim z default] using hxU
  have hAvailable := actualRRHorizontalOriginalPoints_exists_isolatingAffineOpen
    C (E) σ u q G hqG hqu
  obtain ⟨W, hqW, hWG, hAway⟩ := hAvailable
  exact ⟨W, hqW, hWG, hAway⟩

#print axioms actualRRHorizontal_originalChart_available
end ArithCoh.Faltings.RiemannRochConstruction
