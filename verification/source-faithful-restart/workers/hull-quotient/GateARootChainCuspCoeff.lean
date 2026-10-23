import GateARootChainActualTransition
import GateANodeCuspCoeff
import GateAFormalDivisorChartMaps

/-!
# Gate A3(b): the actual signed cusp coefficients over the actual inversion transition

`GateARootChainActualTransition` fixes the overlap transition of the formal root chain to be the
chain's own inversion transition `chainτ : A{1/y} ≃+* A{1/x}`, but its only instance used
constant coefficients. Here the coefficients are the actual signed cusp theta coefficients
`GateANodeCuspRoot.nodeCoeff` (`θ_i = (-1)^i · nodeCuspTheta`), whose transition law
`overlapQuotHom θ_i = T^N · backwardMap θ_{i+1}` (`nodeCoeff_transition`) is stated in the
restricted-Laurent-series presentation of the overlap.

The law is transported through the existing chart identification
`Φ = annulusOverlapChartRingEquiv : A{1/x} ≃+* R{T, T⁻¹}`:

* `chartEquiv_jx`: `Φ ∘ jx = overlapQuotHom` (the forward identification, from
  `GateAFormalDivisorChartMaps.chartEquiv_structural`);
* `chartEquiv_chainτ_jy`: `Φ ∘ chainτ ∘ jy = backwardMap` (the backward identification: the
  actual chain transition, read in the Laurent chart, is exactly the ORIGINAL inversion pullback
  used to define `backwardMap`);
* `cuspCoeff_law`: hence `chainτ(jy θ_{i+1}) = Φ⁻¹(T⁻¹)^N · jx θ_i`. The orientation is forced:
  the multiplier is `v = Φ⁻¹(T)⁻¹`, i.e. the cusp-section law `θ_i = T^N θ_{i+1}` read as
  `τ(θ_{i+1}) = (T⁻¹)^N θ_i`;
* `cuspRootChainData`: the `ActualRootChainData` with `θ := nodeCoeff`, `v := Φ⁻¹(T⁻¹)` and the
  law `cuspCoeff_law` — no field is assumed;
* `cuspRootChainCover`: the glued formal root cover of the actual cusp section along the actual
  inversion chain.

SCOPE: this is the glued formal root cover of the actual cusp coefficients. It does NOT identify
the cover with EtTh's `R_N`/`Y_N`/`s1`, does not construct the second (theta/Kummer) action,
all-`N` coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateARootChainCuspCoeff

open GateACuspRootAlgebra GateACuspRootFormalChart GateARootChainGlue GateARootChainActual GateANodeCuspRoot
  GateANodeCuspTheta GateANodePolynomialBackward

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- The chart identification `Φ : A{1/x} ≃+* R{T, T⁻¹}`. -/
abbrev Φ : Ax R I q ≃+* RestrictedLaurentSeries R I := annulusOverlapChartRingEquiv R I q hI

/-- **Forward identification**: `Φ ∘ jx = overlapQuotHom`. -/
theorem chartEquiv_jx (a : annulusAlgebra R I q) :
    Φ R I q hI (jx R I q a) = overlapQuotHom R I q hI a :=
  GateAFormalDivisorChartMaps.chartEquiv_structural R I q hI a

/-- Completion transport on the `y`-side carries the structural map `A → A{1/y}` to the structural
map `A → A[y⁻¹]^∧` (black-box form; the transport is never unfolded at concrete types). -/
theorem congrIdealY_comp_jy :
    (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)).toRingHom.comp (jy R I q) =
      algebraMap (annulusAlgebra R I q) (annulusOverlapY R I q) := by
  have hCY : jy R I q = (algebraMap (annulusLocY R I q)
        (awayCompletion (annulusIdealOfDefinition R I q) (overlapY R I q))).comp
        (algebraMap (annulusAlgebra R I q) (annulusLocY R I q)) := rfl
  rw [hCY, ← RingHom.comp_assoc,
    AdicCompletion.congrIdeal_toRingHom_comp_algebraMap (annulusChartY_locIdeal_eq R I q),
    ← IsScalarTower.algebraMap_eq (annulusAlgebra R I q) (annulusLocY R I q)
      (annulusOverlapY R I q)]

/-- The actual chain transition restricted along `A → A{1/y}`: inverse inversion, then the
`x`-side completion transport. -/
theorem chainτ_comp_jy : (chainτ R I q hI).comp (jy R I q) =
    (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm.toRingHom.comp
      ((annulusOverlapInversion R I q hI).symm.toRingHom.comp
        (algebraMap (annulusAlgebra R I q) (annulusOverlapY R I q))) := by
  rw [chainTransitionEquiv_toRingHom, RingHom.comp_assoc, RingHom.comp_assoc, congrIdealY_comp_jy]

theorem chartEquiv_comp_congrIdeal_symm : (Φ R I q hI).toRingHom.comp
    (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm.toRingHom =
      (overlapEquiv R I q hI).toRingHom := by
  rw [Φ, GateAFormalDivisorChartMaps.chartEquiv_eq,
    GateAFormalDivisorChartMaps.awayCompletionEquiv_eq, RingEquiv.toRingHom_trans,
    RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id]

/-- **Backward identification** (ring-hom form): `Φ ∘ chainτ ∘ jy = backwardMap`. -/
theorem chartEquiv_comp_chainτ_comp_jy :
    (Φ R I q hI).toRingHom.comp ((chainτ R I q hI).comp (jy R I q)) = backwardMap R I q hI := by
  rw [chainτ_comp_jy, ← RingHom.comp_assoc, chartEquiv_comp_congrIdeal_symm]
  rfl

/-- **Backward identification**: the actual chain transition, read in the Laurent chart, is the
ORIGINAL inversion pullback `backwardMap`. -/
theorem chartEquiv_chainτ_jy (a : annulusAlgebra R I q) :
    Φ R I q hI (chainτ R I q hI (jy R I q a)) = backwardMap R I q hI a :=
  RingHom.congr_fun (chartEquiv_comp_chainτ_comp_jy R I q hI) a

/-- The root multiplier: `v = Φ⁻¹(T⁻¹)`, a unit of `A{1/x}`. -/
def cuspMult : (Ax R I q)ˣ :=
  Units.map (Φ R I q hI).symm.toMonoidHom (overlapUnitT R I)⁻¹

/-- The (constant) family of root multipliers, as a named function so that the gluing datum carries
no `β`-redex in its coefficient law. -/
def cuspMultFun (_ : ℤ) : (Ax R I q)ˣ := cuspMult R I q hI

theorem cuspMultFun_apply (i : ℤ) : cuspMultFun R I q hI i = cuspMult R I q hI := rfl

theorem chartEquiv_cuspMult :
    Φ R I q hI (cuspMult R I q hI : Ax R I q) =
      ((overlapUnitT R I)⁻¹ : (RestrictedLaurentSeries R I)ˣ) := by
  simp [cuspMult]

variable [IsNoetherianRing R] (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- **The coefficient law of the actual signed cusp coefficients over the actual chain
transition**: `chainτ(jy θ_{i+1}) = v^N · jx θ_i` with `v = Φ⁻¹(T⁻¹)` for every `i`. -/
theorem cuspCoeff_law (i : ℤ) :
    chainτ R I q hI (jy R I q (nodeCoeff R I q hq hN (i + 1))) =
      (cuspMultFun R I q hI i : Ax R I q) ^ N * jx R I q (nodeCoeff R I q hq hN i) := by
  rw [cuspMultFun_apply]
  apply (Φ R I q hI).injective
  rw [map_mul, map_pow, chartEquiv_chainτ_jy, chartEquiv_jx, chartEquiv_cuspMult,
    show overlapQuotHom R I q hI = overlapQuotHom R I q (IsNoetherian.noetherian I) from rfl,
    show backwardMap R I q hI = backwardMap R I q (IsNoetherian.noetherian I) from rfl,
    nodeCoeff_transition R I q hq hN i, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_pow, one_mul]

/-- **The gluing data of the actual cusp root cover over the actual inversion chain**:
coefficients `nodeCoeff`, multipliers `Φ⁻¹(T⁻¹)`, law `cuspCoeff_law` (proved, not assumed). -/
def cuspRootChainData : ActualRootChainData R I q hI N where
  θ := nodeCoeff R I q hq hN
  v := cuspMultFun R I q hI
  coeff := cuspCoeff_law R I q hI hq hN

/-- **The glued formal root cover of the actual cusp section along the actual inversion chain.** -/
def cuspRootChainCover : FormalScheme.{u} :=
  (cuspRootChainData R I q hI hq hN).actualRootChainCover R I q hI hq hN

/-- Every root transition of the cusp root cover lies over the actual chain transition. -/
theorem cusp_tFwd_over (i : ℤ) :
    ((cuspRootChainData R I q hI hq hN).toRootChainData.tFwd i).hom ≫
        structMap (Jy R I q) (jy R I q (nodeCoeff R I q hq hN (i + 1))) N =
      structMap (Jx R I q) (jx R I q (nodeCoeff R I q hq hN i)) N ≫
        (annulusChartTransitionInvSpf R I q hI).hom :=
  (cuspRootChainData R I q hI hq hN).tFwd_over R I q hI i

end Iut.SourceFaithful.GateARootChainCuspCoeff

#print axioms Iut.SourceFaithful.GateARootChainCuspCoeff.chartEquiv_chainτ_jy
#print axioms Iut.SourceFaithful.GateARootChainCuspCoeff.cuspCoeff_law
#print axioms Iut.SourceFaithful.GateARootChainCuspCoeff.cuspRootChainCover
