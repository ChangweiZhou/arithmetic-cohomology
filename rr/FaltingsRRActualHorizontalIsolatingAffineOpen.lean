import Mathlib.AlgebraicGeometry.AffineScheme
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.ComplexFibreAffinePoints
import RequestProject.Archimedean.GlobalPointHausdorff
import RequestProject.Archimedean.ComplexFibrePointTopology

/-! UNCOMPILED SOURCE-ONLY typed receiver for an existing affine-neighborhood
lemma. Excludes finitely many closed points without altering the given points
or the given open immersion. No atlas or Cartier/Green theory is constructed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- A literal common affine refinement inside the given open immersion. -/
theorem actualIsolatingAffineOpen_receiver
    {X Y : Scheme.{0}} (u : Y ⟶ X) [IsOpenImmersion u]
    (q : X) {I : Type} [Finite I] (P : I → X)
    (hclosed : ∀ i, IsClosed {P i}) (G : X.Opens)
    (hqG : q ∈ G) (hqu : q ∈ Set.range u) :
    ∃ W : Y.affineOpens,
      q ∈ u ''ᵁ W.1 ∧ u ''ᵁ W.1 ≤ G ∧
        ∀ i, P i ≠ q → P i ∉ u ''ᵁ W.1 := by
  let J := {i : I // P i ≠ q}
  let Z : Set X := ⋃ i : J, {P i.val}
  have hZ : IsClosed Z := isClosed_iUnion_of_finite (fun i => hclosed i.val)
  let V : X.Opens := G ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hqV : q ∈ V := by
    refine ⟨hqG, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact i.property (Set.mem_singleton_iff.mp hi).symm
  obtain ⟨s, hs⟩ := hqu
  have hsV : s ∈ u ⁻¹ᵁ V := by
    change u s ∈ V
    exact hs.symm ▸ hqV
  obtain ⟨W, hW, hsW, hWV⟩ := exists_isAffineOpen_mem_and_subset hsV
  have hWV' : u ''ᵁ W ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact hWV hz
  refine ⟨⟨W, hW⟩, ⟨s, hsW, hs⟩, le_trans hWV' inf_le_left, ?_⟩
  intro i hi hmem
  exact (hWV' hmem).2 (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, rfl⟩)

#print axioms actualIsolatingAffineOpen_receiver
end ArithCoh.Faltings.RiemannRochConstruction

/-! UNCOMPILED SOURCE-ONLY literal application of finite closed-point isolation
to the original prime-horizontal points. Point injectivity is the accepted
GlobalSchemePoint.underlyingPoint_injective composed with the original rigid
point equivalence. Closedness is the existing section closed immersion's
closed range. The original Q b objects remain unchanged, and G is supplied as the already frozen Green open
at a support point or top off the support. No Green producer is re-run. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E
local instance : LocallyOfFiniteType (complexFibreMap C σ) :=
  complexFibreMap_locallyOfFiniteType C σ

/-- The exact original support is isolated in the supplied original chart. -/
theorem actualRRHorizontalOriginalPoints_exists_isolatingAffineOpen
    {Y : Scheme.{0}} (u : Y ⟶ complexFibre C σ) [IsOpenImmersion u]
    (q : ComplexRationalPoint C σ) (G : (complexFibre C σ).Opens)
    (hqG : Set.range q.val ⊆ (G : Set (complexFibre C σ)))
    (hqu : Set.range q.val ⊆ Set.range u) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∃ W : Y.affineOpens,
      Set.range q.val ⊆ (u ''ᵁ W.1 : Set (complexFibre C σ)) ∧
      u ''ᵁ W.1 ≤ G ∧
      ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
        primeHorizontalOriginalPoint C E σ b ≠ q →
          (primeHorizontalOriginalPoint C E σ b).val default ∉ u ''ᵁ W.1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C E)
  let Q : I → ComplexRationalPoint C σ := primeHorizontalOriginalPoint C E σ
  have hinj : Function.Injective
      (fun r : ComplexRationalPoint C σ => r.val default) := by
    intro r s hrs
    have hUnderlying :
        GlobalSchemePoint.underlyingPoint (complexFibreMap C σ)
          ((complexRationalPointEquivGlobal C σ) r) =
        GlobalSchemePoint.underlyingPoint (complexFibreMap C σ)
          ((complexRationalPointEquivGlobal C σ) s) := hrs
    exact (complexRationalPointEquivGlobal C σ).injective
      ((GlobalSchemePoint.underlyingPoint_injective (complexFibreMap C σ)) hUnderlying)
  have hclosed (r : ComplexRationalPoint C σ) : IsClosed {r.val default} := by
    letI : IsClosedImmersion r.val :=
      isClosedImmersion_of_comp_eq_id (complexFibreMap C σ) r.val r.property
    have hRange : Set.range r.val = {r.val default} :=
      Set.range_eq_singleton (fun z => congrArg r.val (Subsingleton.elim z default))
    rw [← hRange]
    exact r.val.isClosedEmbedding.isClosed_range
  obtain ⟨W, hqW, hWG, hAway⟩ := actualIsolatingAffineOpen_receiver u
    (q.val default) (fun b : I => (Q b).val default)
    (fun b => hclosed (Q b)) G (hqG ⟨default, rfl⟩) (hqu ⟨default, rfl⟩)
  refine ⟨W, ?_, hWG, ?_⟩
  · rintro y ⟨z, rfl⟩
    simpa only [Subsingleton.elim z default] using hqW
  · intro b hb
    exact hAway b (fun h => hb (hinj h))

#print axioms actualRRHorizontalOriginalPoints_exists_isolatingAffineOpen
end ArithCoh.Faltings.RiemannRochConstruction
