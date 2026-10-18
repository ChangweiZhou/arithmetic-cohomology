import MochizukiFinalStep

/-!
# Honesty check for existential upstream realization contracts

Uncompiled draft. Verification and completion status are recorded in `RESULT.txt`.

For independently fixed data, the three contracts in `MochizukiFinalStep` give
a conditional implication. If the data themselves are existentially quantified,
however, satisfying those contracts is equivalent to the concrete Corollary
3.12 variant. The reverse implication below chooses a region of the native
q-pilot log-volume and uses singleton rich inputs, weak inputs and outputs.

The native q-class remains the independently defined `nativeQClass D`; it is
not redefined to be an output. This checks the scope of the contract formulation:
an application must fix an actual algorithm independently and prove its
contracts. An arbitrary existential instance is not unconditional progress on
the comparison, nor is this audit a refutation of a genuine reconstruction.
-/

namespace Iut.MochizukiFinalStep

open Iut.Wall

/-- Existentially choosing all upstream data and their three contracts is
equivalent to the concrete variant. Algorithmic provenance must therefore come
from an independently fixed construction in any substantive application. -/
theorem exists_upstreamData_iff_variant (D : InitialThetaData.{0}) :
    (∃ U : UpstreamData.{0, 0, 0} D,
      U.RealizationSoundness ∧ U.ThetaOutputBound ∧ U.SHECorrect) ↔
      Corollary312Variant (concreteVariantData D) := by
  constructor
  · rintro ⟨U, hreal, hbound, hshe⟩
    exact U.variant_of_upstream hreal hbound hshe
  · intro hvariant
    obtain ⟨V, hV, hI, hvol⟩ :=
      (exists_adelic_iff D (concreteVariantData D).qPilot.lhs).mpr
        ((corollary312Variant_iff _).mp hvariant)
    let U : UpstreamData.{0, 0, 0} D := {
      Rich := Unit
      Weak := Unit
      Output := Unit
      weak := fun _ => ()
      native := fun _ => nativeQClass D
      possible := fun _ => Set.univ
      readout := fun _ => ⟨V, hV⟩
      thetaInput := ()
      qRealization := () }
    have hclass : U.outputClass () = nativeQClass D := by
      change Rss.mk D V hV = Rss.mk D (qRegion D) (isAdelic_qRegion D)
      apply (Rss.mk_eq_mk_iff D V (qRegion D) hV (isAdelic_qRegion D)).mpr
      exact hvol.trans (logVol_qRegion D).symm
    refine ⟨U, ?_, ?_, ?_⟩
    · intro r
      exact ⟨(), Set.mem_univ _, hclass⟩
    · intro o ho
      exact hI
    · exact ⟨rfl, rfl⟩

end Iut.MochizukiFinalStep
