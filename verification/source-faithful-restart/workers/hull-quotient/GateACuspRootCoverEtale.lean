import GateACuspRootCover
import GateACuspRootEtale
import Mathlib.RingTheory.RingHom.Etale

/-!
# Gate A3: the glued cusp root cover is étale over the complement of the cusp divisor (abstract)

Continues `GateACuspRootCover` (the glued root cover `rootCover W` of a `CuspSectionData`, i.e.
local algebras `Γ(W ∩ V_i)[t_i]/(t_i^N - θ_i)` glued along the line cocycle, with no unit
assumption on `θ`) and `GateACuspRootEtale` (étaleness / torsor property of a single local root
algebra where the cusp coefficient is a unit).

* `ρ_bijective_of_le`: restriction `Γ(W) → Γ(W ∩ V_k)` is bijective when `W ≤ V_k`.
* `structureMap_eq_localIso`: on `W ≤ V_k` the structure map `Γ(W) → rootCover W` is the local
  root-algebra inclusion `Γ(W ∩ V_k) → Γ(W ∩ V_k)[t]/(t^N - θ_k)` transported by `localIso`.
* **`structureMap_etale`**: if `W ≤ V_k`, `N` is a unit on `W` and the cusp coefficient
  `θ_k|_{W ∩ V_k}` is a unit (i.e. `W` misses the cusp divisor), then the structure map
  `Γ(W) → rootCover W` of the glued root cover is an étale ring homomorphism.

SCOPE: abstract gluing on a locally ringed space. No identification with EtTh's canonical `R_N`
on `Y_N`, its theta action, all-`N` coherence, `H`-monodromy or `JointNativeAt` is claimed.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial

universe u

namespace Iut.SourceFaithful.GateACuspRootCover

open GateACuspRootAlgebra GateACuspRootSymmetry

variable {Y : LocallyRingedSpace.{u}} {ι : Type} {V : ι → Opens Y.toPresheafedSpace} {N : ℕ}

/-- Restriction along `W ⊓ V ≤ W` is bijective when `W ≤ V`. -/
theorem ρ_bijective_of_le {W U : Opens Y.toPresheafedSpace} (hk : W ≤ U) :
    Function.Bijective (ρ (inf_le_left : W ⊓ U ≤ W)) := by
  have h' : W ≤ W ⊓ U := le_inf le_rfl hk
  refine Function.bijective_iff_has_inverse.mpr ⟨ρ h', fun x => ?_, fun x => ?_⟩
  · rw [ρ_comp_apply, ρ_self]; rfl
  · rw [ρ_comp_apply, ρ_self]; rfl

namespace CuspSectionData

variable (S : CuspSectionData V N)

/-- On `W ≤ V_k` the structure map is the local root-algebra inclusion transported by
`localIso`. -/
theorem structureMap_eq_localIso {W : Opens Y.toPresheafedSpace} {k : ι} (hk : W ≤ V k) :
    S.structureMap W = (S.localIso hk).symm.toRingHom.comp
      ((AdjoinRoot.of _).comp (ρ (inf_le_left : W ⊓ V k ≤ W))) := by
  refine RingHom.ext fun a => (S.localIso hk).injective ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rw [localIso_apply, structureMap_apply]

/-- **Off the cusp divisor the glued root cover is étale**: if `W ≤ V_k`, `N` is a unit on `W`
and `θ_k` restricted to `W ∩ V_k` is a unit, then `Γ(W) → rootCover W` is étale. -/
theorem structureMap_etale {W : Opens Y.toPresheafedSpace} {k : ι} (hk : W ≤ V k) (hN : 0 < N)
    (hNu : IsUnit (N : Γy Y W))
    (hθ : IsUnit (S.θr k (inf_le_right : W ⊓ V k ≤ V k))) :
    (S.structureMap W).Etale := by
  rw [S.structureMap_eq_localIso hk]
  have hρ : (ρ (inf_le_left : W ⊓ V k ≤ W)).Etale := RingHom.Etale.of_bijective
    (ρ_bijective_of_le hk)
  have hNu' : IsUnit (N : Γy Y (W ⊓ V k)) := by
    simpa using hNu.map (ρ (inf_le_left : W ⊓ V k ≤ W))
  have hof : (AdjoinRoot.of (X ^ N - C (S.θr k (inf_le_right : W ⊓ V k ≤ V k)))).Etale := by
    have := GateACuspRootEtale.rootAlg_etale hθ.unit N hN hNu'
    exact RingHom.etale_algebraMap.mpr this
  have hiso : ((S.localIso hk).symm.toRingHom).Etale :=
    RingHom.Etale.of_bijective (S.localIso hk).symm.bijective
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.stableUnderComposition _ _ hρ hof) hiso

end CuspSectionData

end Iut.SourceFaithful.GateACuspRootCover

#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.structureMap_etale
