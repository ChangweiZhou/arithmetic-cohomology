import SourceThetaDataCarrier
import ActualOriginalThetaConstantRestriction
import ActualOriginalThetaConstantCoverComparison

/-!
# Tempered arithmetic surjectivity from the decomposition group of the pinned valuation

The remaining Gate A obligation is tempered arithmetic surjectivity,

  `Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w))`,

for the ACTUAL tempered group `canonicalTemperedPi1` of the characteristic-zero Galois
presentation `Genuine.orbifold`, whose valuation ring on `Genuine.Ω` is the pinned extension
`pinnedValuation = (Genuine.orbifold ..).V (canonicalValuationSubring k)` of the canonical
valuation.

This file proves, with no tempered or arithmetic premise beyond the stated one:

* `temperedToEtale_galoisToTempered_eq` : for an automorphism `s` of `Ω` over `L_X`
  (`s ∈ Hgp E n M false`) preserving the pinned valuation ring, the ACTUAL tempered element
  `galoisToTempered s` is sent by the ACTUAL comparison to the quotient class of `s` in the
  genuine étale group;
* `mk_mem_range_tempToEtale` : the same, through the exact dependent characteristic-zero
  presentation `Orbicurve.temperedPresentation` used by `Orbicurve.tempToEtale`;
* `arithmetic_surjective_of_decompositionLift` : tempered arithmetic surjectivity, assuming
  `DecompositionLift`: every element of `G_K` is the constant restriction (`galRestriction`)
  of an automorphism of `Ω` over `L_X` preserving the pinned valuation ring;
* `arithmeticProjection_of_decompositionLift` : under the same single premise, the FULL source
  bundle `ArithmeticProjection` exists, with the constructed constant embedding
  `nativeConstants` and the constructed restriction `restriction` (étale surjectivity is
  derived from tempered surjectivity).

So Gate A's tempered part is reduced to the purely Galois/valuation-theoretic statement
`DecompositionLift` about the decomposition group of the pinned valuation in `Aut(Ω / L_X)`.
`DecompositionLift` is NOT proved here.  It depends on the pinned valuation (an arbitrary
Chevalley extension): it holds when the restriction of that valuation to `L_X` has a unique
extension to `L_X · K̄`, and can fail otherwise; removing it needs a change-of-base-point
isomorphism for the tempered fibre functor, which is not available in the pinned sources.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option maxHeartbeats 1000000
attribute [local instance low] Classical.propDecidable
universe u

namespace Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold TemperedFundamentalGroups AffOrbicurve
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaConstantCoverComparison ActualOriginalThetaConstantRestriction
open ActualOriginalThetaNativeConstants

/-! ### The genuine Galois presentation -/
section GenuineChart
variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic]
variable (n : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

/-- The pinned valuation ring of the actual tempered group on `Ω`: the chosen extension of the
canonical valuation of `k` used by `canonicalTemperedPi1` of the Galois presentation. -/
abbrev pinnedValuation : ValuationSubring (Genuine.orbifold E n M pm).Ω :=
  (Genuine.orbifold E n M pm).V (canonicalValuationSubring k)

/-- An automorphism over `L_X` lies in `H_L` in the `k(x)`-chart. -/
theorem galoisLift_mem_HL (s : Genuine.Gal E) (hs : s ∈ Genuine.Hgp E n M false) :
    ((galoisLift E n M pm ⟨s, Genuine.Hgp_false_le E n M pm hs⟩ :
      (Genuine.galoisData E n M pm).H) : Genuine.Ω E ≃ₐ[K₀ k (Genuine.xG E)] Genuine.Ω E) ∈
      (Genuine.galoisData E n M pm).HL := by
  change Genuine.galHom E (Genuine.galEquiv E s) ∈ Genuine.Hgp E n M false
  rw [Genuine.galHom_galEquiv]
  exact hs

/-- An automorphism over `L_X` fixes the coordinate ring `R` of the presentation. -/
theorem fix_R (s : Genuine.Gal E) (hs : s ∈ Genuine.Hgp E n M false)
    (r : (Genuine.galoisData E n M pm).R) :
    s (algebraMap (Genuine.galoisData E n M pm).R (Genuine.Ω E) r) =
      algebraMap (Genuine.galoisData E n M pm).R (Genuine.Ω E) r := by
  have h := (IntermediateField.mem_fixedField_iff _ _).1 (CoordRing.algebraMap_mem r) _
    (galoisLift_mem_HL E n M pm s hs)
  rw [galoisLift_value] at h
  exact h

/-- The same automorphism, as an `R`-algebra automorphism of `Ω`. -/
def toR (s : Genuine.Gal E) (hs : s ∈ Genuine.Hgp E n M false) :
    Genuine.Ω E ≃ₐ[(Genuine.galoisData E n M pm).R] Genuine.Ω E :=
  { s.toRingEquiv with commutes' := fix_R E n M pm s hs }

theorem toR_apply (s : Genuine.Gal E) (hs : s ∈ Genuine.Hgp E n M false) (x : Genuine.Ω E) :
    toR E n M pm s hs x = s x := rfl

/-- An automorphism over `L_X` preserving the pinned valuation ring lies in the actual
decomposition group. -/
theorem toR_mem (s : Genuine.Gal E) (hs : s ∈ Genuine.Hgp E n M false)
    (hV : ∀ x, s x ∈ pinnedValuation E n M pm ↔ x ∈ pinnedValuation E n M pm) :
    (show (Genuine.orbifold E n M pm).Ω ≃ₐ[(Genuine.orbifold E n M pm).R]
        (Genuine.orbifold E n M pm).Ω from toR E n M pm s hs) ∈
      decompositionGroup (Genuine.orbifold E n M pm).R (pinnedValuation E n M pm) :=
  hV

/-- **The actual comparison of the Galois element.** For `s` over `L_X` preserving the pinned
valuation ring, the tempered element `galoisToTempered s` maps to the étale element whose image
under the genuine comparison is the quotient class of `s`. -/
theorem temperedToEtale_galoisToTempered_eq (s : Genuine.Gal E)
    (hs : s ∈ Genuine.Hgp E n M false)
    (hV : ∀ x, s x ∈ pinnedValuation E n M pm ↔ x ∈ pinnedValuation E n M pm) :
    (Genuine.orbifold E n M pm).temperedToEtale (canonicalValuationSubring k)
        (galoisToTempered (canonicalValuationSubring k) (Genuine.orbifold E n M pm).R
          (Genuine.orbifold E n M pm).A
          ((Genuine.orbifold E n M pm).V_comap (canonicalValuationSubring k))
          ⟨toR E n M pm s hs, toR_mem E n M pm s hs hV⟩) =
      (Genuine.etaleEquiv E n M pm).symm
        (QuotientGroup.mk ⟨s, Genuine.Hgp_false_le E n M pm hs⟩) := by
  change TemperedFundamentalGroups.temperedToEtale _ _ _ _ _ _ = _
  rw [temperedToEtale_galoisToTempered]
  apply FibreAut.ext
  intro X t
  rw [etaleEquiv_inverse_mk_app]
  apply AlgHom.ext
  intro b
  erw [(Genuine.galoisData E n M pm).fibreSmul_of_mem (galoisLift_mem_HL E n M pm s hs),
    galoisLift_value]
  rfl

/-- Image of the Galois element in the genuine étale group `pi1C`. -/
theorem genuine_galoisToTempered_eq (s : Genuine.Gal E)
    (hs : s ∈ Genuine.Hgp E n M false)
    (hV : ∀ x, s x ∈ pinnedValuation E n M pm ↔ x ∈ pinnedValuation E n M pm) :
    ((Genuine.etaleEquiv E n M pm).trans (Genuine.pi1EquivC E n M pm))
      ((Genuine.orbifold E n M pm).temperedToEtale (canonicalValuationSubring k)
        (galoisToTempered (canonicalValuationSubring k) (Genuine.orbifold E n M pm).R
          (Genuine.orbifold E n M pm).A
          ((Genuine.orbifold E n M pm).V_comap (canonicalValuationSubring k))
          ⟨toR E n M pm s hs, toR_mem E n M pm s hs hV⟩)) =
      QuotientGroup.mk ⟨s, Genuine.Hgp_false_le E n M pm hs⟩ := by
  rw [temperedToEtale_galoisToTempered_eq E n M pm s hs hV, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, pi1EquivC_mk]

end GenuineChart

/-! ### The exact dependent presentation -/
section Presentation
variable {k : Type u} [Field k] [CharZero k] (C : Orbicurve k)

/-- Range membership in the comparison of a presentation, packaged to eliminate the dependent
characteristic-zero presentation in one rewrite. -/
def InRange (g : Genuine.Hgp C.E C.level C.M C.pm)
    (P : Σ Y : TemperedFundamentalGroups.AffineOrbifold k,
      {phi : Y.etalePi1 →* C.genuinePi1 // Continuous phi}) : Prop :=
  ∃ x : P.1.canonicalTemperedPi1,
    P.2.1 (P.1.temperedToEtale (canonicalValuationSubring k) x) = QuotientGroup.mk g

/-- **The quotient class of every decomposition element is in the image of the actual
`Orbicurve.tempToEtale`.** -/
theorem mk_mem_range_tempToEtale (s : Genuine.Gal C.E)
    (hs : s ∈ Genuine.Hgp C.E C.level C.M false)
    (hV : ∀ x, s x ∈ pinnedValuation C.E C.level C.M C.pm ↔
      x ∈ pinnedValuation C.E C.level C.M C.pm) :
    ∃ x : C.temperedPi1, C.tempToEtale x =
      QuotientGroup.mk ⟨s, Genuine.Hgp_false_le C.E C.level C.M C.pm hs⟩ := by
  change InRange C ⟨s, Genuine.Hgp_false_le C.E C.level C.M C.pm hs⟩ C.temperedPresentation
  rw [Orbicurve.temperedPresentation_of_charZero]
  exact ⟨_, genuine_galoisToTempered_eq C.E C.level C.M C.pm s hs hV⟩

end Presentation

/-! ### The original local instance -/
section NativeChart
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- **Decomposition lift** for the pinned valuation: every element of `G_K` is the constant
restriction of an automorphism of `Ω` over `L_X` preserving the pinned valuation ring of the
actual tempered group.  (Purely Galois/valuation-theoretic; NOT proved here.) -/
def DecompositionLift : Prop :=
  ∀ g : GK h27 D w, ∃ s : Genuine.Gal (localCurve h27 D w).E,
    s ∈ Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M false ∧
      (∀ x, s x ∈ pinnedValuation (localCurve h27 D w).E (localCurve h27 D w).level
          (localCurve h27 D w).M (localCurve h27 D w).pm ↔
        x ∈ pinnedValuation (localCurve h27 D w).E (localCurve h27 D w).level
          (localCurve h27 D w).M (localCurve h27 D w).pm) ∧
      galRestriction h27 D w s = g

/-- **Tempered arithmetic surjectivity from the decomposition lift.** -/
theorem arithmetic_surjective_of_decompositionLift (hlift : DecompositionLift h27 D w) :
    Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w)) := by
  intro g
  obtain ⟨s, hs, hV, rfl⟩ := hlift g
  obtain ⟨x, hx⟩ := mk_mem_range_tempToEtale (localCurve h27 D w) s hs hV
  refine ⟨x, ?_⟩
  change restriction h27 D w ((localCurve h27 D w).tempToEtale x) = _
  rw [hx]
  exact restriction_mk h27 D w _

/-- Étale arithmetic surjectivity follows. -/
theorem restriction_surjective_of_decompositionLift (hlift : DecompositionLift h27 D w) :
    Function.Surjective (restriction h27 D w) :=
  Function.Surjective.of_comp (arithmetic_surjective_of_decompositionLift h27 D w hlift)

/-- **The full source bundle from the decomposition lift**, with the constructed constant
embedding and the constructed restriction. -/
def arithmeticProjection_of_decompositionLift (hlift : DecompositionLift h27 D w) :
    ArithmeticProjection h27 D w :=
  ⟨nativeConstants h27 D w, restriction h27 D w,
    restriction_constants h27 D w, restriction_continuous h27 D w,
    restriction_surjective_of_decompositionLift h27 D w hlift,
    arithmetic_surjective_of_decompositionLift h27 D w hlift,
    restriction_isConstantRestriction h27 D w⟩

theorem arithmeticProjection_of_decompositionLift_constants (hlift : DecompositionLift h27 D w) :
    (arithmeticProjection_of_decompositionLift h27 D w hlift).constants h27 D w =
      nativeConstants h27 D w := rfl

theorem arithmeticProjection_of_decompositionLift_etale (hlift : DecompositionLift h27 D w) :
    (arithmeticProjection_of_decompositionLift h27 D w hlift).etaleProjection h27 D w =
      restriction h27 D w := rfl

end NativeChart

end Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition

#print axioms Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition.temperedToEtale_galoisToTempered_eq
#print axioms Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition.mk_mem_range_tempToEtale
#print axioms Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition.arithmetic_surjective_of_decompositionLift
#print axioms Iut.SourceFaithful.ActualOriginalThetaTemperedDecomposition.arithmeticProjection_of_decompositionLift
