import Iut.Wall.EtaAlg
import Iut.Wall.Rss
import Iut.Wall.QPilotRegion
import Iut.MainTheorem

/-!
# A sufficient upstream realization contract for the final implication

Uncompiled draft. Verification and completion status are recorded in `RESULT.txt`.

This experiment targets the interfaces at upstream commit
`0fdaadca72db4e95854ad3daa4fc9fb6a42d7726`.

The input data below fix rich realizations, weak inputs, possible algorithm
outputs, and their readings before any correctness hypotheses are supplied. The
native q-pilot class is the class of the independently constructed
`Iut.Wall.qRegion D`; it is not chosen from the algorithm's outputs.

Three explicit hypotheses suffice for the final implication:

* realization soundness: a rich realization is represented by an actual possible
  output, with its native degree class;
* the theta-output bound: the relevant outputs lie in a single theta-image hull;
* a q-realization supplied by SHE: its weak input matches the theta input and its
  native reading is the independently defined q-pilot class.

Realization soundness is substantial additional upstream mathematical content.
It is not proved here, and it is not a consequence of the currently implemented
`Thm311Package` or of merely defining the composites `HDD` and `HDD ∘ SHE`.
Its compatibility with the q-realization is precisely what must be justified in
an application. Equality in `Rss D` means equality of normalized log-volumes;
using the actual quotient does not make this calibration hypothesis automatic.

This is a sufficient conditional formulation inspired by the triangles on
pp. 10-11 of Mochizuki's April 2026 report. It is not claimed to be an exact
formalization, or a proof, of the published Theorem 3.11 or Corollary 3.12.
No instance of the upstream hypotheses and no unconditional proof of ABC is
provided. Existing definitions and proofs are unchanged.
-/

namespace Iut.MochizukiFinalStep

open Iut.Wall

universe u v w

/-- The native q-pilot class uses the region constructed independently in the
upstream repository, including its proved normalized log-volume formula. -/
noncomputable def nativeQClass (D : InitialThetaData.{0}) : Rss D :=
  Rss.mk D (qRegion D) (isAdelic_qRegion D)

/-- Data for the proposed upstream construction. `readout` includes ordinary
adelic admissibility; the substantial correctness assertions are separate
explicit hypotheses below. The family of possible outputs is fixed data. -/
structure UpstreamData (D : InitialThetaData.{0}) where
  Rich : Type u
  Weak : Type v
  Output : Type w
  weak : Rich → Weak
  native : Rich → Rss D
  possible : Weak → Set Output
  readout : Output → {U : Region D // IsAdelic D U}
  thetaInput : Weak
  qRealization : Rich

namespace UpstreamData

variable {D : InitialThetaData.{0}} (U : UpstreamData.{u, v, w} D)

/-- The degree class of an independently fixed algorithm output. -/
noncomputable def outputClass (o : U.Output) : Rss D :=
  Rss.mk D (U.readout o).1 (U.readout o).2

/-- Substantial upstream realization correctness: every rich realization has an
actual algorithm output with the same native degree class. This is an explicit
hypothesis, not an implemented theorem of multiradial reconstruction. -/
def RealizationSoundness : Prop :=
  ∀ r : U.Rich, ∃ o : U.Output,
    o ∈ U.possible (U.weak r) ∧ U.outputClass o = U.native r

/-- The output regions for the theta input satisfy the existing geometric hull
bound. No lower comparison with the q-pilot occurs in this condition. -/
def ThetaOutputBound : Prop :=
  ∀ o : U.Output, o ∈ U.possible U.thetaInput →
    InHullOfImage D (U.readout o).1

/-- A native q-realization with the same weak input. Its class is pinned to the
independently constructed q-region, rather than defined by an algorithm output.
This compatibility must be justified by an actual SHE construction in an
application; it is not inferred from well-definedness or abstract BPS linkage. -/
def SHECorrect : Prop :=
  U.weak U.qRealization = U.thetaInput ∧
    U.native U.qRealization = nativeQClass D

/-- Realization correctness and the q-realization identify an actual possible
output's degree class. No separate inequality premise is used; native
degree-class calibration remains an explicit assumption. -/
theorem exists_q_output (hreal : U.RealizationSoundness) (hshe : U.SHECorrect) :
    ∃ o : U.Output, o ∈ U.possible U.thetaInput ∧
      U.outputClass o = nativeQClass D := by
  obtain ⟨o, ho, hclass⟩ := hreal U.qRealization
  refine ⟨o, ?_, hclass.trans hshe.2⟩
  rwa [hshe.1] at ho

/-- The explicit upstream realization hypotheses imply the concrete Corollary
3.12 variant. The hypothesis about realizing native degree classes remains
unproved; the conclusion is therefore conditional. -/
theorem variant_of_upstream (hreal : U.RealizationSoundness)
    (hbound : U.ThetaOutputBound) (hshe : U.SHECorrect) :
    Corollary312Variant (concreteVariantData D) := by
  obtain ⟨o, ho, hclass⟩ := U.exists_q_output hreal hshe
  change Rss.mk D (U.readout o).1 (U.readout o).2 =
    Rss.mk D (qRegion D) (isAdelic_qRegion D) at hclass
  have hvol : logVol D (U.readout o).1 = logVol D (qRegion D) :=
    (Rss.mk_eq_mk_iff D (U.readout o).1 (qRegion D)
      (U.readout o).2 (isAdelic_qRegion D)).mp hclass
  have hupper := logVol_le_rhs D (U.readout o).2 (hbound o ho)
  rw [hvol, logVol_qRegion D] at hupper
  exact (corollary312Variant_iff _).mpr hupper

end UpstreamData

/-- A family of the sufficient upstream contracts supplies the hypothesis of
the existing main theorem. No such family is constructed here. -/
theorem cor312VariantHolds_of_upstream
    (U : ∀ D : InitialThetaData.{0}, UpstreamData.{u, v, w} D)
    (hreal : ∀ D, (U D).RealizationSoundness)
    (hbound : ∀ D, (U D).ThetaOutputBound)
    (hshe : ∀ D, (U D).SHECorrect) : Cor312VariantHolds :=
  fun D => (U D).variant_of_upstream (hreal D) (hbound D) (hshe D)

/-- Conditional classical ABC from the explicit upstream realization contracts.
This proves the final deduction while leaving their mathematical construction
and verification as hypotheses. It is not an unconditional proof of ABC. -/
theorem classicalABC_of_upstream
    (U : ∀ D : InitialThetaData.{0}, UpstreamData.{u, v, w} D)
    (hreal : ∀ D, (U D).RealizationSoundness)
    (hbound : ∀ D, (U D).ThetaOutputBound)
    (hshe : ∀ D, (U D).SHECorrect) : ClassicalABC :=
  Iut.classicalABC_of_variant (cor312VariantHolds_of_upstream U hreal hbound hshe)

end Iut.MochizukiFinalStep
