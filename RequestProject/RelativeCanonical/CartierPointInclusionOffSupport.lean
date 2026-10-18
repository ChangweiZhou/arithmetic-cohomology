import RequestProject.RelativeCanonical.CartierPointInclusionCoordinates

/-! The original ideal inclusion is an isomorphism on an actual geometric
point fibre outside the support of that ideal. The nonzero coefficient is
derived from the original scheme basic-open formula. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))
  (haway : p default ∉ I.support)

include I hI haway in
/-- Nonvanishing is forced by the original ideal's geometric support. -/
theorem cartierPointEquationEvaluation_ne_zero_off_support :
    cartierPointEquationEvaluation U p hp t ≠ 0 := by
  have hmem : p default ∈ X.basicOpen t := by
    have hh := Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) (hp ⟨default, rfl⟩)
    rw [hI, X.zeroLocus_span, X.zeroLocus_singleton] at hh
    exact not_not.mp (hh.not.mp haway)
  intro he
  rw [cartierPointEquationEvaluation_eq_appLE] at he
  have hz : p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t = 0 := by
    apply (ConcreteCategory.bijective_of_isIso
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv).1
    simpa only [map_zero] using he
  have hm : (default : Spec (CommRingCat.of ℂ)) ∈
      (Spec (CommRingCat.of ℂ)).basicOpen
        (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨Set.mem_univ _, hmem⟩
  rw [hz, Scheme.basicOpen_zero] at hm
  exact hm

include U t ht hI hp haway in
/-- The actual inclusion, rather than a substituted frame isomorphism, is
bijective on every point outside the ideal support. -/
theorem cartierGeometricPointInclusion_bijective_off_support :
    Function.Bijective (cartierGeometricPointInclusion I p) := by
  let c := cartierGeometricPointCoordinates I U t ht hI p hp
  let e := cartierPointEquationEvaluation U p hp t
  have he : e ≠ 0 := cartierPointEquationEvaluation_ne_zero_off_support I U t hI p hp haway
  have hf (v : GeometricComplexPointFibre I.toModules p) :
      cartierGeometricPointInclusion I p v = e * c v :=
    cartierGeometricPointInclusion_eq_evaluation U p hp I t ht hI v
  constructor
  · intro v w hvw
    apply c.injective
    rw [hf, hf] at hvw
    exact mul_left_cancel₀ he hvw
  · intro z
    refine ⟨c.symm (z / e), ?_⟩
    rw [hf, LinearEquiv.apply_symm_apply]
    exact mul_div_cancel₀ z he

/-- The canonical scalar trivialization outside the support is the original
inclusion on the original fibre, with bijectivity proved geometrically. -/
def cartierGeometricPointInclusionOffSupportEquiv :
    GeometricComplexPointFibre I.toModules p ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (cartierGeometricPointInclusion I p)
    (cartierGeometricPointInclusion_bijective_off_support I U t ht hI p hp haway)

end ArithCoh.RelativeCanonical
