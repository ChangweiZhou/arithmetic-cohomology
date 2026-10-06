module

public import RequestProject.Archimedean.PrincipalAffinePointEquiv
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Actual principal-open point homeomorphisms

For an affine open, the geometric principal-open point equivalence is a
homeomorphism for the established complex section-evaluation topologies.
Continuity of the inverse is derived from literal localization fractions
and nonvanishing of their denominators. The actual scheme-point inclusion
is therefore an open embedding into the affine point space.

No nonemptiness is required, including when the principal point space is
empty. No total off-locus point lift, global point topology, manifold,
atlas gluing, analytic compactness, or Dolbeault/current construction is
asserted here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U : X.Opens} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- The genuine nonvanishing locus is open in the complex evaluation topology. -/
theorem isOpen_sectionEvaluation_ne_zero (s : Γ(X, U)) :
    IsOpen {p : AffineSchemePoint f U | sectionEvaluation f p s ≠ 0} :=
  isOpen_ne_fun (continuous_sectionEvaluation f s) continuous_const

/-- The actual principal-open points are homeomorphic to the actual
nonvanishing locus, with inverse continuity proved using localization. -/
def principalOpenPointHomeomorph (hU : IsAffineOpen U) (s : Γ(X, U)) :
    AffineSchemePoint f (X.basicOpen s) ≃ₜ
      {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0} where
  toEquiv := basicOpenPointEquiv f s
  continuous_toFun :=
    (continuous_mapOfLE f (X.basicOpen_le s)).subtype_mk
      (sectionEvaluation_mapOfLE_basicOpen_ne_zero f s)
  continuous_invFun := by
    apply (continuous_iff f _).mpr
    intro b
    change Continuous (fun p => sectionEvaluation f ((basicOpenPointEquiv f s).symm p) b)
    obtain ⟨n, a, hfrac⟩ := exists_section_fraction hU s b
    have he :
        (fun p : {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0} =>
          sectionEvaluation f ((basicOpenPointEquiv f s).symm p) b) =
        (fun p => sectionEvaluation f p.val a / sectionEvaluation f p.val s ^ n) := by
      funext p
      rw [sectionEvaluation_eq_div_of_fraction f s _ b n a hfrac,
        mapOfLE_basicOpenPointEquiv_symm]
    rw [he]
    exact ((continuous_sectionEvaluation f a).comp continuous_subtype_val).div
      (((continuous_sectionEvaluation f s).comp continuous_subtype_val).pow n)
      (fun p => pow_ne_zero n p.property)

/-- The homeomorphism is the actual scheme-morphism inclusion on points. -/
@[simp]
theorem principalOpenPointHomeomorph_apply_coe (hU : IsAffineOpen U)
    (s : Γ(X, U)) (q : AffineSchemePoint f (X.basicOpen s)) :
    (principalOpenPointHomeomorph f hU s q).val = mapOfLE f (X.basicOpen_le s) q := rfl

/-- The actual principal-open inclusion is open for the complex evaluation
topologies, not merely for the underlying scheme Zariski topologies. -/
theorem isOpenEmbedding_mapOfLE_basicOpen (hU : IsAffineOpen U) (s : Γ(X, U)) :
    IsOpenEmbedding (mapOfLE f (X.basicOpen_le s)) := by
  exact (isOpen_sectionEvaluation_ne_zero f s).isOpenEmbedding_subtypeVal.comp
    (principalOpenPointHomeomorph f hU s).isOpenEmbedding

end ArithCoh.Archimedean.AffineSchemePoint
