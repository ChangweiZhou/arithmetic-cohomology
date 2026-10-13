module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorOpenCore
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# Original central fixed exteriors OPENLY embed into the old two-curve marked Quot

In the CORRECTED five-source unpunctured Wentworth family topology,
arbitrary full-disk original positive/negative core open images must
pass a CENTRAL-QUOTIENT preimage test. It is invalid to assume a
quotient map is open on an arbitrary subset of a curve.

This file resolves precisely that ORIGINAL central-curve test:
the fixed initial open exteriors are complements of the true
ORIGINAL marked CLOSED disks, so they avoid the only cross-curve
identification at the two old marked points.

An arbitrary open U in the original positive fixed exterior is
OPEN in the unchanged original plus complex curve. Its image
under the true central marked Quot has preimage U on the positive
original curve and EMPTY preimage on the negative original curve.
Thus its central quotient image is OPEN by the ACTUAL final
central Quot topology; no abstract open-map hypothesis is used.

The same holds with the signs reversed. No original full-curve
point other than the true two marked centers is cross-identified.

This is a genuine reusable old-curve topological producer, but
does not alone establish the full-disk core map OPEN on the
five-piece total family: old t!=0 and node-Ω tests remain.

SOURCE ONLY; no Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance centralFixedExteriorPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance centralFixedExteriorMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The SAME original positive marked center lies in the
real original initial closed disk and therefore NOT in
its actual fixed exterior. Its image in the old central
Quot is the ONLY possible positive-to-negative overlap. -/
theorem OriginalFixedTwoCurvePlumbing.plus_marked_not_fixedExterior :
    P.plus.j.center ∉ P.plus.originalExteriorOpen := by
  have hDisk : P.plus.j.center ∈ P.plus.originalClosedDisk := by
    refine ⟨0,?_,P.originalPlusMarked_symm_zero.symm⟩
    change ‖(0 : ℂ)‖ ≤ Real.exp a0
    simpa using (Real.exp_pos a0).le
  change ¬ ¬ (_ ∈ _)
  exact not_not_intro hDisk

/-- Identical original negative marked-center exclusion
from the unchanged negative old curve's initial fixed exterior. -/
theorem OriginalFixedTwoCurvePlumbing.minus_marked_not_fixedExterior :
    P.minus.j.center ∉ P.minus.originalExteriorOpen := by
  have hDisk : P.minus.j.center ∈ P.minus.originalClosedDisk := by
    refine ⟨0,?_,P.originalMinusMarked_symm_zero.symm⟩
    change ‖(0 : ℂ)‖ ≤ Real.exp a0
    simpa using (Real.exp_pos a0).le
  change ¬ ¬ (_ ∈ _)
  exact not_not_intro hDisk

/-- A positive ORIGINAL central fixed exterior point is
not equal in the true old marked Quot to ANY old negative
original curve point: only the two marked centers can be
identified, but those centers have been removed. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_fixedExterior_not_minus
    (p : ComplexRationalPoint P.plus.C σ)
    (hp : p ∈ P.plus.originalExteriorOpen)
    (q : ComplexRationalPoint P.minus.C σ) :
    P.centralPlus p ≠ P.centralMinus q := by
  intro heq
  have h := (P.central_cross_iff p q).mp heq
  exact P.plus_marked_not_fixedExterior (h.1 ▸ hp)

/-- Original negative fixed-exterior points likewise
cannot be cross-identified with ANY positive original
curve point in the true central Quot. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_fixedExterior_not_plus
    (q : ComplexRationalPoint P.minus.C σ)
    (hq : q ∈ P.minus.originalExteriorOpen)
    (p : ComplexRationalPoint P.plus.C σ) :
    P.centralMinus q ≠ P.centralPlus p := by
  intro heq
  have h := (P.central_cross_iff p q).mp heq.symm
  exact P.minus_marked_not_fixedExterior (h.2 ▸ hq)

/-- Any chosen open U in the genuine ORIGINAL positive
fixed exterior becomes an open subset of the entire
original positive compact projective complex curve. -/
theorem OriginalFixedTwoCurvePlumbing.plus_fixedExteriorOpen_image
    (U : Set {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen})
    (hU : IsOpen U) :
    IsOpen ((Subtype.val : {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen} →
        ComplexRationalPoint P.plus.C σ) '' U) :=
  (P.plus.originalExteriorOpen_isOpen.isOpenEmbedding_subtypeVal).isOpenMap U hU

theorem OriginalFixedTwoCurvePlumbing.minus_fixedExteriorOpen_image
    (U : Set {q : ComplexRationalPoint P.minus.C σ //
      q ∈ P.minus.originalExteriorOpen})
    (hU : IsOpen U) :
    IsOpen ((Subtype.val : {q : ComplexRationalPoint P.minus.C σ //
      q ∈ P.minus.originalExteriorOpen} →
        ComplexRationalPoint P.minus.C σ) '' U) :=
  (P.minus.originalExteriorOpen_isOpen.isOpenEmbedding_subtypeVal).isOpenMap U hU

/-- Every arbitrary open subset of the old positive
fixed exterior has an OPEN IMAGE in the actual central
two-original-curve marked Quot topology, by full
preimage tests on both old projective curves. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_fixedExterior_openImage
    (U : Set {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen})
    (hU : IsOpen U) :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    IsOpen (P.centralPlus '' (Subtype.val '' U)) := by
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  let V : Set (ComplexRationalPoint P.plus.C σ) :=
    Subtype.val '' U
  have hV : IsOpen V := P.plus_fixedExteriorOpen_image U hU
  have hVsub : V ⊆ P.plus.originalExteriorOpen := by
    rintro p ⟨x,hx,rfl⟩
    exact x.property
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · have hEq : P.centralPlus ⁻¹' (P.centralPlus '' V) = V := by
      ext p
      constructor
      · rintro ⟨q,hq,hValue⟩
        have hqp : q = p := P.centralPlus_injective hValue
        simpa only [hqp] using hq
      · intro hp
        exact ⟨p,hp,rfl⟩
    change IsOpen (P.centralPlus ⁻¹' (P.centralPlus '' V))
    rw [hEq]
    exact hV
  · have hEmpty : P.centralMinus ⁻¹'
        (P.centralPlus '' V) = ∅ := by
      ext q
      constructor
      · rintro ⟨p,hp,hEq⟩
        exact False.elim
          (P.centralPlus_fixedExterior_not_minus p (hVsub hp) q hEq)
      · intro h
        exact (Set.not_mem_empty q h).elim
    change IsOpen (P.centralMinus ⁻¹' (P.centralPlus '' V))
    rw [hEmpty]
    exact isOpen_empty

/-- Same exact original central Quot openness on the
negative OLD projective fixed exterior, with the two
original marked centers excluded for the same reason. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_fixedExterior_openImage
    (U : Set {q : ComplexRationalPoint P.minus.C σ //
      q ∈ P.minus.originalExteriorOpen})
    (hU : IsOpen U) :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    IsOpen (P.centralMinus '' (Subtype.val '' U)) := by
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  let V : Set (ComplexRationalPoint P.minus.C σ) :=
    Subtype.val '' U
  have hV : IsOpen V := P.minus_fixedExteriorOpen_image U hU
  have hVsub : V ⊆ P.minus.originalExteriorOpen := by
    rintro q ⟨x,hx,rfl⟩
    exact x.property
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · have hEmpty : P.centralPlus ⁻¹'
        (P.centralMinus '' V) = ∅ := by
      ext p
      constructor
      · rintro ⟨q,hq,hEq⟩
        have hNo := P.centralMinus_fixedExterior_not_plus q (hVsub hq) p
        exact False.elim (hNo hEq.symm)
      · intro h
        exact (Set.not_mem_empty p h).elim
    change IsOpen (P.centralPlus ⁻¹' (P.centralMinus '' V))
    rw [hEmpty]
    exact isOpen_empty
  · have hEq : P.centralMinus ⁻¹' (P.centralMinus '' V) = V := by
      ext q
      constructor
      · rintro ⟨r,hr,hValue⟩
        have hrq : r = q := P.centralMinus_injective hValue
        simpa only [hrq] using hr
      · intro hq
        exact ⟨q,hq,rfl⟩
    change IsOpen (P.centralMinus ⁻¹' (P.centralMinus '' V))
    rw [hEq]
    exact hV

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
