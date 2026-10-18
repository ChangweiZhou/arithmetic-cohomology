import MochizukiFinalStep

/-!
# Abstract diagram skeleton for the final implication

Uncompiled draft. Verification and completion status are recorded in `RESULT.txt`.

This file separates composition from semantic calibration in the four triangles
on pp. 10-11 of Mochizuki's April 2026 report. It is a sufficient abstract diagram
contract, not a formalization or verification of the report's actual algorithms.

`HDD = hullDet ∘ dsc` is a definition. Restricting `HDD` to a rich input through
its weak input gives a commuting triangle once descent compatibility is assumed.
That formal fact alone does not identify the output with the independently
specified native pilot. `NativeTriangle` and `NativeReadoutCorrect` expose that
additional calibration. They are substantial unproved hypotheses here, not
consequences of the implemented Theorem 3.11 package, abstract IPL linkage, or the
definition of a composite. Likewise the SHE endpoint's native-q identification
is explicit, rather than inferred from a common codomain.

All input maps and output families are fixed before these hypotheses are given.
The q-pilot degree class remains the class of the upstream constructed
`qRegion D`. No instance of the diagram contracts is supplied, so the ABC theorem
below is conditional. No unconditional proof of the pilot comparison is claimed.
-/

namespace Iut.MochizukiFinalStep

open Iut.Wall

universe u v w z

/-- Fixed maps underlying the diagram. `rich` is a computation in rich data;
`dsc` is a proposed computation from weak data; `nativeOutput` is an independent
native-pilot reading. Their compatibility is not part of the data definition. -/
structure TriangleData {D : InitialThetaData.{0}} (U : UpstreamData.{u, v, w} D) where
  Raw : Type z
  rich : U.Rich → Raw
  dsc : U.Weak → Raw
  hullDet : Raw → U.Output
  nativeOutput : U.Rich → U.Output

namespace TriangleData

variable {D : InitialThetaData.{0}} {U : UpstreamData.{u, v, w} D}
  (T : TriangleData.{u, v, w, z} U)

/-- The report's third triangle is the definition of this composite. -/
def HDD (b : U.Weak) : U.Output := T.hullDet (T.dsc b)

theorem hdd_eq_comp : T.HDD = T.hullDet ∘ T.dsc := rfl

/-- Abstract descent compatibility. This is a hypothesis about the actual
computations, not a consequence of their types or of the definition of `HDD`. -/
def DescentCommutes : Prop :=
  ∀ r : U.Rich, T.rich r = T.dsc (U.weak r)

/-- The rich computation followed by hull/determinant agrees with the
independently fixed native output object. This semantic calibration remains an
unproved upstream hypothesis. Object equality is a sufficient, possibly stronger
condition than the degree-class comparison intended in the report. -/
def NativeTriangle : Prop :=
  ∀ r : U.Rich, T.hullDet (T.rich r) = T.nativeOutput r

/-- The native output object's degree class agrees with the independent native
reading. This normalization correctness is also explicit and unproved here. -/
def NativeReadoutCorrect : Prop :=
  ∀ r : U.Rich, U.outputClass (T.nativeOutput r) = U.native r

/-- The actual composite belongs to the independently fixed output family. -/
def HDDPossible : Prop :=
  ∀ b : U.Weak, T.HDD b ∈ U.possible b

/-- Descent makes the computation triangle commute, without supplying any
native-pilot calibration. -/
theorem hdd_at_rich (hdescent : T.DescentCommutes) (r : U.Rich) :
    T.HDD (U.weak r) = T.hullDet (T.rich r) := by
  unfold HDD
  rw [← hdescent r]

/-- The diagram hypotheses yield the realization contract. The two native
compatibility hypotheses are the extra mathematical input, not deductions from
composition or from a theorem of the current multiradial model. -/
theorem realizationSoundness_of_triangles (hdescent : T.DescentCommutes)
    (hnative : T.NativeTriangle) (hread : T.NativeReadoutCorrect)
    (hpossible : T.HDDPossible) : U.RealizationSoundness := by
  intro r
  refine ⟨T.HDD (U.weak r), hpossible _, ?_⟩
  rw [T.hdd_at_rich hdescent r, hnative r]
  exact hread r

/-- A typed SHE endpoint supplies the earlier endpoint contract, provided its
weak-input match and native q-degree identification are both justified. Neither
identification is inferred merely by naming an arrow `SHE`. -/
theorem sheCorrect_of_endpoint (hread : T.NativeReadoutCorrect)
    (hweak : U.weak U.qRealization = U.thetaInput)
    (hq : U.outputClass (T.nativeOutput U.qRealization) = nativeQClass D) :
    U.SHECorrect := by
  exact ⟨hweak, (hread U.qRealization).symm.trans hq⟩

/-- Conditional final implication from the abstract diagram, output bound and
SHE endpoint. All native calibration assumptions remain visible. -/
theorem variant_of_triangles (hdescent : T.DescentCommutes)
    (hnative : T.NativeTriangle) (hread : T.NativeReadoutCorrect)
    (hpossible : T.HDDPossible) (hbound : U.ThetaOutputBound)
    (hweak : U.weak U.qRealization = U.thetaInput)
    (hq : U.outputClass (T.nativeOutput U.qRealization) = nativeQClass D) :
    Corollary312Variant (concreteVariantData D) :=
  U.variant_of_upstream
    (T.realizationSoundness_of_triangles hdescent hnative hread hpossible)
    hbound (T.sheCorrect_of_endpoint hread hweak hq)

end TriangleData

/-- Classical ABC follows conditionally from a family of such diagrams. The
semantic calibration and SHE endpoint are hypotheses, not established instances
of Mochizuki's published construction. -/
theorem classicalABC_of_triangles
    (U : ∀ D : InitialThetaData.{0}, UpstreamData.{u, v, w} D)
    (T : ∀ D, TriangleData.{u, v, w, z} (U D))
    (hdescent : ∀ D, (T D).DescentCommutes)
    (hnative : ∀ D, (T D).NativeTriangle)
    (hread : ∀ D, (T D).NativeReadoutCorrect)
    (hpossible : ∀ D, (T D).HDDPossible)
    (hbound : ∀ D, (U D).ThetaOutputBound)
    (hweak : ∀ D, (U D).weak (U D).qRealization = (U D).thetaInput)
    (hq : ∀ D, (U D).outputClass ((T D).nativeOutput (U D).qRealization) =
      nativeQClass D) : ClassicalABC :=
  Iut.classicalABC_of_variant fun D =>
    (T D).variant_of_triangles (hdescent D) (hnative D) (hread D)
      (hpossible D) (hbound D) (hweak D) (hq D)

end Iut.MochizukiFinalStep
