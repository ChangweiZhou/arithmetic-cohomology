import ActualSemilinearNativeLogAction
import ActualOrbitTransport
import SourceCategoryIsomorphismClasses

/-!
# Exact upstream reconstruction input on ACTUAL arithmetic category automorphisms

The two inputs are genuine earlier reconstruction results, explicitly scoped:
(1) IUT I §0p35/SemiAnbd Proposition3.2: actual connected Galois-category
    equivalence classes are represented by outer topological group isomorphisms;
(2) AbsTopIII Proposition5.8(i),(ii), III Proposition1.2(vi): the actual native
    unit-perfection log module and every H-fixed PREQUOTIENT image lattice
    transport functorially over each topological Galois isomorphism.

These are types on actual GK, native log/unit modules and full actual
OrbitObj functors, not an anonymous region interface. Existence is an
EXPLICIT ACCEPTED UPSTREAM INPUT, not kernel-proved here. No Theta family
bound, wholeU identification, SHE, q interpretation or target comparison
occurs in the input. The full realization fiber is kept, and its fixed-sigma
ambiguity is PROVED to be the entire already-constructed actual Ism orbit.
-/
noncomputable section
namespace Iut.SourceFaithful.ActualNativeCategoryReconstruction

open CategoryTheory Iut.Frobenioid
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualMonoanalyticIsometries
open ActualSemilinearNativeLogAction

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

abbrev CoverCategory := OrbitObj (GK p K)
abbrev CategoryAutomorphism := SourceCategoryIsomorphismClasses.IsoClass (CoverCategory p K) (CoverCategory p K)

/-- Does this FULL category-isomorphism class have this ACTUAL covering transport?
Using a representative here changes nothing because comparison is by natural isomorphism. -/
def Represents (a : CategoryAutomorphism p K) (σ : GK p K ≃ₜ* GK p K) : Prop :=
  Nonempty ((Quotient.out a).functor ≅ ActualOrbitTransport.functor σ)

/-- EXACT genuine upstream reconstruction hypotheses; no target arithmetic bound. -/
structure Reconstruction where
  category : ∀ a : CategoryAutomorphism p K,
    ∃ σ : GK p K ≃ₜ* GK p K, Represents p K a σ
  nativeUnits : ∀ σ : GK p K ≃ₜ* GK p K, Nonempty (Map p L K σ)

/-- The WHOLE actual realization fiber, retaining all outer representatives and unit lifts. -/
structure Realization (a : CategoryAutomorphism p K) where
  galois : GK p K ≃ₜ* GK p K
  represents : Represents p K a galois
  native : Map p L K galois

/-- Accepted upstream reconstruction supplies actual marked lifts without choosing/cancelling an orbit. -/
theorem realization_nonempty (R : Reconstruction p L K) (a : CategoryAutomorphism p K) :
    Nonempty (Realization p L K a) := by
  obtain ⟨σ,hσ⟩ := R.category a
  obtain ⟨e⟩ := R.nativeUnits σ
  exact ⟨⟨σ,hσ,e⟩⟩

variable {p L K} {σ : GK p K ≃ₜ* GK p K}

/-- Two actual lifts of the SAME Galois isomorphism differ by a genuine full Ism. -/
def differenceIsm (e f : Map p L K σ) : Ism p L K :=
  ⟨e.linear.symm * f.linear, by
    constructor
    · intro g x
      apply e.linear.injective
      change e.linear (e.linear.symm (f.linear (g x))) =
        e.linear (g (e.linear.symm (f.linear x)))
      rw [e.linear.apply_symm_apply, e.galois, e.linear.apply_symm_apply, f.galois]
    · intro H hH x
      change e.linear.symm (f.linear x) ∈ logUnitLattice p L K H ↔ _
      exact (e.lattice H hH (e.linear.symm (f.linear x))).symm.trans
        (by rw [e.linear.apply_symm_apply]; exact f.lattice H hH x)⟩

/-- Every actual source Ism gives another lift in the SAME full reconstruction fiber. -/
def withIsm (e : Map p L K σ) (r : Ism p L K) : Map p L K σ where
  linear := e.linear * r.val
  galois g x := (congrArg e.linear (r.property.1 g x)).trans (e.galois g (r.val x))
  lattice H hH x := (e.lattice H hH (r.val x)).trans (r.property.2 H hH x)

/-- The ambiguity is EXACTLY the entire actual Ism orbit, not a singleton inverse cancellation. -/
theorem full_Ism_orbit (e f : Map p L K σ) :
    ∃ r : Ism p L K, f.linear = (withIsm e r).linear := by
  refine ⟨differenceIsm e f, ?_⟩
  apply LinearEquiv.ext
  intro x
  exact (e.linear.apply_symm_apply (f.linear x)).symm

/-- The same class admits EVERY native unit lift constructed above; none is discarded. -/
def realization_withIsm {a : CategoryAutomorphism p K} (e : Realization p L K a)
    (r : Ism p L K) : Realization p L K a :=
  ⟨e.galois,e.represents,withIsm e.native r⟩

end Iut.SourceFaithful.ActualNativeCategoryReconstruction

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.CoverCategory
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.CategoryAutomorphism
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.Represents
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.Reconstruction
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.Realization
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.realization_nonempty
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.differenceIsm
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.withIsm
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.full_Ism_orbit
#print axioms Iut.SourceFaithful.ActualNativeCategoryReconstruction.realization_withIsm
