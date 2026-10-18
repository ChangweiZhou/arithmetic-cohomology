module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexQuotient
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The genuine complex-period quotient carries precisely the unit-torus
topology. Openness of the coordinate map descends through the actual quotient
map; no topological identification is introduced as a premise. -/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Jorgenson.ForwardFlatTorus

theorem flatComplexQuotientEquiv_mk (a b : ℝ) (hb : b ≠ 0) (z : ℂ) :
    flatComplexQuotientEquiv a b hb (QuotientAddGroup.mk z) =
      flatComplexCoordinatesHom a b hb z := rfl

/-- The actual inverse-period coordinate map is open. -/
theorem flatComplexCoordinatesHom_isOpenMap (a b : ℝ) (hb : b ≠ 0) :
    IsOpenMap (flatComplexCoordinatesHom a b hb) := by
  let q : ℝ → UnitAddCircle := QuotientAddGroup.mk
  have hq : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  have h := ((Homeomorph.finTwoArrow (X := UnitAddCircle)).symm.isOpenMap.comp
    (hq.prodMap hq)).comp (flatPeriodCoordinateEquiv a b hb).symm.toHomeomorph.isOpenMap
  convert h using 1

theorem flatComplexQuotientEquiv_continuous (a b : ℝ) (hb : b ≠ 0) :
    Continuous (flatComplexQuotientEquiv a b hb) := by
  apply (QuotientAddGroup.isQuotientMap_mk (flatComplexPeriodLattice a b hb)).continuous_iff.mpr
  exact flatComplexCoordinatesHom_continuous a b hb

theorem flatComplexQuotientEquiv_isOpenMap (a b : ℝ) (hb : b ≠ 0) :
    IsOpenMap (flatComplexQuotientEquiv a b hb) := by
  let e := flatComplexQuotientEquiv a b hb
  let q : ℂ → ℂ ⧸ flatComplexPeriodLattice a b hb := QuotientAddGroup.mk
  intro s hs
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  have h := flatComplexCoordinatesHom_isOpenMap a b hb (q ⁻¹' s)
    (hq.isOpen_preimage s hs)
  have heq : flatComplexCoordinatesHom a b hb '' (q ⁻¹' s) = e '' s := by
    change (e ∘ q) '' (q ⁻¹' s) = e '' s
    rw [Set.image_comp, Set.image_preimage_eq s QuotientAddGroup.mk_surjective]
  exact heq ▸ h

/-- A constructed homeomorphism from the literal complex-period quotient. -/
def flatComplexQuotientHomeomorph (a b : ℝ) (hb : b ≠ 0) :
    (ℂ ⧸ flatComplexPeriodLattice a b hb) ≃ₜ (Fin 2 → UnitAddCircle) :=
  (flatComplexQuotientEquiv a b hb).toEquiv.toHomeomorphOfContinuousOpen
    (flatComplexQuotientEquiv_continuous a b hb)
    (flatComplexQuotientEquiv_isOpenMap a b hb)

end ArithCoh.Jorgenson.ForwardFlatTorus
