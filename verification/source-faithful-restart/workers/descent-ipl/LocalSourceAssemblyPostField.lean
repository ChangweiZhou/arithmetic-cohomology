import LocalAllLogNormedInterpretation
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.DenseEmbedding

/-!
# Joint field/Galois output of one field-bearing source post-arrow

The input here is a morphism of the actual FIELD-BEARING pair in
AbsTopIII Definition 3.1(iv), not an arbitrary equivalence of Frobenioids.
Its underlying ring map, continuity on the actual Qp stage and map of the
finite ground pair are retained. Qp linearity, full norm continuity, full
Krull-topological Galois map and equivariance are constructed; none of those
conclusions is an input.

The original TF/MLF source functor must still supply this arrow on the
chosen geometric source. No inhabitant for an arbitrary capsule is claimed.
In particular this file does not assert that every GFrob equivalence is
additive, and contains no whole-all-log, SHE, q-membership or E1/E2 premise.
UNVERIFIED draft: compiler slots are owned by the other two workers.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyPostField

open NumberField Topology Filter
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesLogImages

variable (p : Nat.Primes) (L : NativeLogarithm p)

/-- The native analytic defining map has its already-defined norm topology. -/
def definingHomeomorph : LogField L ≃ₜ PadicAlgCl p where
  toEquiv := (logFieldEquiv L).toEquiv
  continuous_toFun :=
    (AddMonoidHomClass.isometry_of_norm (logFieldEquiv L) (fun _ => rfl)).continuous
  continuous_invFun := by
    apply (AddMonoidHomClass.isometry_of_norm (logFieldEquiv L).symm ?_).continuous
    intro x
    change ‖L.log (L.log.symm x)‖ = ‖x‖
    rw [L.log.apply_symm_apply]

variable (post : LogField L ≃+* PadicAlgCl p) (hpost : Continuous post)

/-- The same post-arrow, written on the actual predecessor closure. -/
def closureRingMap : PadicAlgCl p ≃+* PadicAlgCl p :=
  (logFieldEquiv L).symm.trans post

/-- Only continuity on the original Qp stage is needed for scalar rigidity.
This avoids assuming equality of a whole ind-topology with the norm topology. -/
theorem closureRingMap_commutes_of_base_continuous
    (hbase : Continuous (fun q : ℚ_[p] => post (algebraMap ℚ_[p] (LogField L) q)))
    (x : ℚ_[p]) :
    closureRingMap p L post (algebraMap ℚ_[p] (PadicAlgCl p) x) =
      algebraMap ℚ_[p] (PadicAlgCl p) x := by
  have hc : Continuous (fun q : ℚ_[p] =>
      closureRingMap p L post (algebraMap ℚ_[p] (PadicAlgCl p) q)) := hbase
  have he : (fun q : ℚ_[p] =>
      closureRingMap p L post (algebraMap ℚ_[p] (PadicAlgCl p) q)) =
      algebraMap ℚ_[p] (PadicAlgCl p) :=
    (Padic.denseRange_ratCast (p : ℕ)).equalizer hc
    (continuous_algebraMap ℚ_[p] (PadicAlgCl p))
    (by funext q; simp only [Function.comp_apply, map_ratCast])
  exact congrFun he x

/-- The same post-map is Qp linear from continuity on the actual base stage. -/
def postAlgMapOfBaseContinuous
    (hbase : Continuous (fun q : ℚ_[p] => post (algebraMap ℚ_[p] (LogField L) q))) :
    LogField L ≃ₐ[ℚ_[p]] PadicAlgCl p where
  __ := post
  commutes' := closureRingMap_commutes_of_base_continuous p L post hbase

/-- Full norm-topology continuity is an OUTPUT of scalar rigidity and the
unique actual spectral norm, not an assumption on an entire ind-topology. -/
theorem post_continuous_of_base_continuous
    (hbase : Continuous (fun q : ℚ_[p] => post (algebraMap ℚ_[p] (LogField L) q))) :
    Continuous post :=
  (LocalAllLogNormedInterpretation.interpretationHomeomorph p L
    (postAlgMapOfBaseContinuous p L post hbase).symm).symm.continuous

include hpost in
theorem closureRingMap_continuous : Continuous (closureRingMap p L post) :=
  hpost.comp (definingHomeomorph p L).symm.continuous

include hpost in
/-- A continuous characteristic-zero field post-map fixes Qp by density of Q.
This is derived, rather than included in the field-bearing input. -/
theorem closureRingMap_commutes (x : ℚ_[p]) :
    closureRingMap p L post (algebraMap ℚ_[p] (PadicAlgCl p) x) =
      algebraMap ℚ_[p] (PadicAlgCl p) x := by
  exact closureRingMap_commutes_of_base_continuous p L post
    ((closureRingMap_continuous p L post hpost).comp
      (continuous_algebraMap ℚ_[p] (PadicAlgCl p))) x

/-- The actual closure automorphism attached to that same source arrow. -/
def closureAlgMap : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p where
  __ := closureRingMap p L post
  commutes' := closureRingMap_commutes p L post hpost

/-- The finite field-output component of the source post-map. -/
def postAlgMap : LogField L ≃ₐ[ℚ_[p]] PadicAlgCl p where
  __ := post
  commutes' x := closureRingMap_commutes p L post hpost x

section Krull

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- Generic finite-base change for the original Krull topology. The proof is
the exact local argument of Iut.Reconstruction.Local.Inertia, without its
unrelated reconstruction/CFT imports. -/
theorem continuous_fixingSubgroupEquiv :
    Continuous (IntermediateField.fixingSubgroupEquiv K) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff K (PadicAlgCl p) U).1 hU
  haveI : FiniteDimensional K E := hE
  let E' : IntermediateField ℚ_[p] (PadicAlgCl p) := E.restrictScalars ℚ_[p]
  haveI : FiniteDimensional ℚ_[p] E' := by
    haveI : FiniteDimensional ℚ_[p] E := Module.Finite.trans K E
    exact this
  have hopen : IsOpen
      ((E'.fixingSubgroup : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
        Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :=
    E'.fixingSubgroup_isOpen
  rw [Filter.mem_map]
  refine Filter.mem_of_superset
    ((hopen.preimage continuous_subtype_val).mem_nhds (by simp [one_mem])) ?_
  intro sigma hsigma
  apply hEU
  intro x
  exact hsigma ⟨x, x.2⟩

/-- The original actual GK, including its Krull topology. -/
def fixingSubgroupContEquiv : K.fixingSubgroup ≃ₜ* GK p K := by
  haveI : CompactSpace K.fixingSubgroup :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  exact
    { toMulEquiv := IntermediateField.fixingSubgroupEquiv K
      continuous_toFun := continuous_fixingSubgroupEquiv p K
      continuous_invFun :=
        ((continuous_fixingSubgroupEquiv p K).homeoOfEquivCompactToT2
          (f := (IntermediateField.fixingSubgroupEquiv K).toEquiv)).symm.continuous }

end Krull

section GroundPair

variable (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (c : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  (ground : ∀ x : PadicAlgCl p, x ∈ Kpre ↔ c x ∈ Ksucc)

/-- Conjugation on the actual fixing subgroups of the two original fields.
The source pair map supplies ground-field transport, not a Galois square. -/
def fixedConjugationMul : Kpre.fixingSubgroup ≃* Ksucc.fixingSubgroup where
  toFun sigma := ⟨c * sigma.val * c⁻¹, by
    apply (IntermediateField.mem_fixingSubgroup_iff Ksucc _).mpr
    intro x hx
    have hxpre : c.symm x ∈ Kpre := by
      apply (ground _).mpr
      simpa only [c.apply_symm_apply] using hx
    have hfix := (IntermediateField.mem_fixingSubgroup_iff Kpre sigma.val).mp
      sigma.property (c.symm x) hxpre
    change c (sigma.val (c.symm x)) = x
    rw [hfix, c.apply_symm_apply]⟩
  invFun tau := ⟨c⁻¹ * tau.val * c, by
    apply (IntermediateField.mem_fixingSubgroup_iff Kpre _).mpr
    intro x hx
    have hxsucc : c x ∈ Ksucc := (ground _).mp hx
    have hfix := (IntermediateField.mem_fixingSubgroup_iff Ksucc tau.val).mp
      tau.property (c x) hxsucc
    change c.symm (tau.val (c x)) = x
    rw [hfix, c.symm_apply_apply]⟩
  left_inv sigma := by
    apply Subtype.ext
    simp [mul_assoc]
  right_inv tau := by
    apply Subtype.ext
    simp [mul_assoc]
  map_mul' sigma tau := by
    apply Subtype.ext
    simp [mul_assoc]

/-- Topological packaging is separate from the subgroup restriction, so the
original Krull-space continuity is checked on its actual underlying map. -/
def fixedConjugation : Kpre.fixingSubgroup ≃ₜ* Ksucc.fixingSubgroup where
  toMulEquiv := fixedConjugationMul p Kpre Ksucc c ground
  continuous_toFun := by
    change Continuous (fun sigma : Kpre.fixingSubgroup =>
      (⟨c * sigma.val * c⁻¹, _⟩ : Ksucc.fixingSubgroup))
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  continuous_invFun := by
    change Continuous (fun tau : Ksucc.fixingSubgroup =>
      (⟨c⁻¹ * tau.val * c, _⟩ : Kpre.fixingSubgroup))
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)

/-- The FULL actual Galois map is constructed from the same ground-pair arrow. -/
def galoisMap : GK p Kpre ≃ₜ* GK p Ksucc :=
  ((fixingSubgroupContEquiv p Kpre).symm.trans
    (fixedConjugation p Kpre Ksucc c ground)).trans
      (fixingSubgroupContEquiv p Ksucc)

theorem galoisMap_apply (sigma : GK p Kpre) (x : PadicAlgCl p) :
    galoisMap p Kpre Ksucc c ground sigma x = c (sigma (c.symm x)) := rfl

/-- SAME-choice field/Galois equivariance is proved by conjugation. -/
theorem galoisMap_equivariant (sigma : GK p Kpre) (x : PadicAlgCl p) :
    c (sigma x) = galoisMap p Kpre Ksucc c ground sigma (c x) := by
  rw [galoisMap_apply, c.symm_apply_apply]

end GroundPair

section LogPost

variable (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (ground : ∀ x : PadicAlgCl p,
    x ∈ Kpre ↔ closureAlgMap p L post hpost x ∈ Ksucc)

/-- Forward naturality of that same post-arrow. This is the source-cover
pullback square's target action; no independently chosen Galois map occurs. -/
theorem post_equivariant (sigma : GK p Kpre) (x : LogField L) :
    postAlgMap p L post hpost (logarithmicGalois L sigma x) =
      galoisMap p Kpre Ksucc (closureAlgMap p L post hpost) ground sigma
        (postAlgMap p L post hpost x) := by
  let c := closureAlgMap p L post hpost
  rw [galoisMap_apply]
  change c (sigma (logFieldEquiv L x)) =
    c (sigma (c.symm (post x)))
  have hx : post x = c (logFieldEquiv L x) := by
    change post x = post ((logFieldEquiv L).symm (logFieldEquiv L x))
    rw [(logFieldEquiv L).symm_apply_apply]
  rw [hx, c.symm_apply_apply]

/-- Orientation required by the original FieldInterpretation consumer. -/
def inverseGalois : GK p Ksucc ≃ₜ* GK p Kpre :=
  (galoisMap p Kpre Ksucc (closureAlgMap p L post hpost) ground).symm

/-- The original log-field action and the independently constructed inverse
Galois map commute with the inverse of this SAME field-bearing source arrow. -/
theorem inverse_equivariant (sigma : GK p Ksucc) (x : PadicAlgCl p) :
    (postAlgMap p L post hpost).symm (sigma x) =
      logarithmicGalois L (inverseGalois p L post hpost Kpre Ksucc ground sigma)
        ((postAlgMap p L post hpost).symm x) := by
  let c := closureAlgMap p L post hpost
  let g := galoisMap p Kpre Ksucc c ground
  apply (logFieldEquiv L).injective
  change c.symm (sigma x) =
    logFieldEquiv L ((logFieldEquiv L).symm (g.symm sigma (c.symm x)))
  rw [(logFieldEquiv L).apply_symm_apply]
  have he : c (g.symm sigma (c.symm x)) =
      g (g.symm sigma) (c (c.symm x)) :=
    galoisMap_equivariant p Kpre Ksucc c ground (g.symm sigma) (c.symm x)
  rw [g.apply_symm_apply, c.apply_symm_apply] at he
  have h := congrArg c.symm he
  simpa only [c.symm_apply_apply] using h.symm

end LogPost

end Iut.SourceFaithful.LocalSourceAssemblyPostField

#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.closureRingMap_commutes
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.post_continuous_of_base_continuous
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.postAlgMap
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.fixingSubgroupContEquiv
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.galoisMap
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.post_equivariant
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPostField.inverse_equivariant
