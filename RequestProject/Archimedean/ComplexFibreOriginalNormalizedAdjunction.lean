import RequestProject.Archimedean.ComplexFibreOmegaAdjunctionAssembly
import RequestProject.Archimedean.ComplexFibreNormalizedNestedAdjunction

/-!
# The normalized original adjunction map on a refined complex chart

This is the actual original `omegaAdj` sheaf, followed by the constructed
nested tensor receiver and the named normalized geometric adjunction. The
local quotient basis is auxiliary; no adjunction isomorphism, scalar, or
compatibility is supplied. Passage from the twice-extended Kähler quotient
to Kähler differentials of the refinement ring is a separate localization
comparison.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction

/-- Sheafification preserves a specified module equality through an actual
source isomorphism. The calculation is checked before geometric carriers enter. -/
private theorem tildeIsoComposite_lift
    {R : CommRingCat} {L : (Spec R).Modules} {M N : ModuleCat R}
    (a : L ≅ tilde M) (e : M ≃ₗ[R] N) (W : (Spec R).Opens)
    (x : M) (y : N) (he : e x = y) :
    (a ≪≫ (tilde.functor R).mapIso e.toModuleIso).hom.app W
      (a.inv.app W (tilde.toOpen M W x)) = tilde.toOpen N W y := by
  have hs : a.inv ≫ (a ≪≫ (tilde.functor R).mapIso e.toModuleIso).hom =
      (tilde.functor R).map e.toModuleIso.hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.inv_hom_id_assoc]
  have h₁ := congrArg (fun t => t.app W (tilde.toOpen M W x)) hs
  have h₂ := congrArg (fun t => t x)
    (tilde.toOpen_map_app (R := R) (M := M) (N := N)
      (ModuleCat.ofHom (X := M) (Y := N) e.toLinearMap) W)
  exact h₁.trans (h₂.trans (congrArg (tilde.toOpen N W) he))

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {S T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
variable [IsOpenImmersion (Spec.map (f ≫ g))]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1
  (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g))

/-- The original local adjunction line mapped by actual normalized
conormal adjunction to the literal twice-extended differential quotient. -/
def originalNormalizedAdjunctionIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).restrict
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
    tilde (nestedKaehlerModule C σ i f g) :=
  omegaAdjNestedIso C σ i f g k a h ≪≫
    (tilde.functor T).mapIso
      (normalizedNestedAdjunction C σ i f g k a h hSmooth q).toModuleIso

/-- Changing the auxiliary quotient basis leaves the actual original-source
map unchanged. Its coefficient normalization is fixed by the cotangent maps. -/
theorem originalNormalizedAdjunction_quotient_basis_independent
    (q' : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g)) :
    originalNormalizedAdjunctionIso C σ i f g k a h hSmooth q =
      originalNormalizedAdjunctionIso C σ i f g k a h hSmooth q' := by
  unfold originalNormalizedAdjunctionIso
  rw [normalizedNestedAdjunction_quotient_basis_independent C σ i f g k a h hSmooth q q']

/-- The original-source comparison is exactly the constructed receiver
followed by the named normalized geometric map. -/
theorem originalNormalizedAdjunction_factor_square :
    (omegaAdjNestedIso C σ i f g k a h).inv ≫
      (originalNormalizedAdjunctionIso C σ i f g k a h hSmooth q).hom =
    (tilde.functor T).map
      (normalizedNestedAdjunction C σ i f g k a h hSmooth q).toModuleIso.hom := by
  simp only [originalNormalizedAdjunctionIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.inv_hom_id_assoc]

/-- The actual geometric lift formula survives sheafification on every open. -/
theorem originalNormalizedAdjunction_lift (W : (Spec T).Opens)
    (φ : Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))
    (x : nestedAmbientModule C σ i f g) :
    (originalNormalizedAdjunctionIso C σ i f g k a h hSmooth q).hom.app W
      ((omegaAdjNestedIso C σ i f g k a h).inv.app W
        (tilde.toOpen (nestedAdjunctionModule C σ i f g) W
          (φ ⊗ₜ[T] nestedAmbientDegreeEquiv C σ i f g
            (exteriorPower.ιMulti T (C.codimension + 1)
              (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
                (nestedEquationBasis C σ i f g k a h j)) x))))) =
    tilde.toOpen (nestedKaehlerModule C σ i f g) W
      (φ (exteriorPower.ιMulti T C.codimension
        (nestedEquationBasis C σ i f g k a h)) •
          nestedKaehlerProjection C σ i f g x) := by
  simpa only [originalNormalizedAdjunctionIso] using
    (tildeIsoComposite_lift (R := T)
      (M := nestedAdjunctionModule C σ i f g) (N := nestedKaehlerModule C σ i f g)
      (omegaAdjNestedIso C σ i f g k a h)
      (normalizedNestedAdjunction C σ i f g k a h hSmooth q) W
      (φ ⊗ₜ[T] nestedAmbientDegreeEquiv C σ i f g
        (exteriorPower.ιMulti T (C.codimension + 1)
          (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
            (nestedEquationBasis C σ i f g k a h j)) x)))
      (φ (exteriorPower.ιMulti T C.codimension
        (nestedEquationBasis C σ i f g k a h)) • nestedKaehlerProjection C σ i f g x)
      (normalizedNestedAdjunction_lift C σ i f g k a h hSmooth q φ x))

end ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction
