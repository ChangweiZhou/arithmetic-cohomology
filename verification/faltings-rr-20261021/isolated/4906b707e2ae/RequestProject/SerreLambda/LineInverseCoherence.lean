/- Private accepted-source import compatibility cut; declaration bodies unchanged. Source-only pending a source-bound receipt. -/
module

public import RequestProject.SerreLambda.LineInverseNaturality

/-! The original inverse-line evaluation characterizes the inverse-line
morphism uniquely. Identity and composition are consequently equalities of
the actual independent geometric sheaf maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

/-- Contraction into the inverse line preserves the supplied actual pairing
on every open, not only on its chosen frame generators. -/
theorem pairingToInverseHom_evaluation {L Q : X.Modules} (b : LineSectionPairing L Q)
    {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn L (U i))
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens) (x : Γ(L, W)) (q : Γ(Q, W)) :
    (inverseLineSectionPairing U A hU).app W x ((pairingToInverseHom b U A).app W q) =
      b.app W x q := by
  apply X.sheaf.eq_of_locally_eq' (fun i => W ⊓ U i) W
    (fun i => homOfLE inf_le_left) (chartMap_cover U hU W)
  intro i
  change resO (inf_le_left : W ⊓ U i ≤ W)
      ((inverseLineSectionPairing U A hU).app W x ((pairingToInverseHom b U A).app W q)) =
    resO (inf_le_left : W ⊓ U i ≤ W) (b.app W x q)
  rw [(inverseLineSectionPairing U A hU).res, b.res,
    inverseLineHom_restrict (pairingToInverseHom b U A),
    inverseLineSectionPairing_coordinates U A hU i (W ⊓ U i) inf_le_right,
    pairingToInverseHom_coordinates b U A i (W ⊓ U i) inf_le_right]
  let s := moduleRes L (inf_le_left : W ⊓ U i ≤ W) x
  let z := moduleRes Q (inf_le_left : W ⊓ U i ≤ W) q
  have hs : s = (A i).e (W ⊓ U i) inf_le_right s •
      inversePairingGenerator U A i (W ⊓ U i) inf_le_right := by
    apply ((A i).e (W ⊓ U i) inf_le_right).injective
    simp only [inversePairingGenerator, map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  change (A i).e (W ⊓ U i) inf_le_right s *
      b.app (W ⊓ U i) (inversePairingGenerator U A i (W ⊓ U i) inf_le_right) z =
    b.app (W ⊓ U i) s z
  calc
    _ = b.app (W ⊓ U i) ((A i).e (W ⊓ U i) inf_le_right s •
        inversePairingGenerator U A i (W ⊓ U i) inf_le_right) z := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := by rw [← hs]

/-- Original evaluation detects equality of actual inverse-line morphisms. -/
theorem lineInversePairing_hom_ext {L Q : X.Modules} (hL : LocallyRankOne L)
    (g h : Q ⟶ lineInverse L hL)
    (H : ∀ (W : X.Opens) (x : Γ(L, W)) (q : Γ(Q, W)),
      (lineInverseSectionPairing L hL).app W x (g.app W q) =
        (lineInverseSectionPairing L hL).app W x (h.app W q)) : g = h := by
  apply (SheafOfModules.forget X.ringCatSheaf).map_injective
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply ChartSec.ext'
  intro i
  let U := lineInverseCover L hL
  let A := lineInverseOriginalCoordinates L hL
  have hc := H (W.unop ⊓ U i)
    (inversePairingGenerator U A i (W.unop ⊓ U i) inf_le_right)
    (moduleRes Q inf_le_left q)
  rw [lineInverseSectionPairing_coordinates L hL i _ inf_le_right,
    lineInverseSectionPairing_coordinates L hL i _ inf_le_right] at hc
  simp only [inversePairingGenerator, A, U, LinearEquiv.apply_symm_apply, one_mul] at hc
  rw [← inverseLineHom_restrict g, ← inverseLineHom_restrict h] at hc
  change chartSections (inverseLineFrameCocycle U A) i inf_le_right
      (chartRes inf_le_left (g.app W.unop q)) =
    chartSections (inverseLineFrameCocycle U A) i inf_le_right
      (chartRes inf_le_left (h.app W.unop q)) at hc
  simpa only [chartSections_apply, chartRes_apply, resO_resO, resO_refl] using hc

/-- The inverse-line map is the actual adjoint of the original source map
under the independently constructed evaluation pairings. -/
theorem lineInverseMap_evaluation {L L' : X.Modules}
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
    (W : X.Opens) (x : Γ(L, W)) (y : Γ(lineInverse L' hL', W)) :
    (lineInverseSectionPairing L hL).app W x ((lineInverseMap hL hL' f).app W y) =
      (lineInverseSectionPairing L' hL').app W (f.app W x) y :=
  pairingToInverseHom_evaluation (sourceInverseSectionPairing hL' f)
    (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL)
    (lineInverseCover_covers L hL) W x y

/-- Identity normalization of the actual inverse-line functor. -/
theorem lineInverseMap_id {L : X.Modules} (hL : LocallyRankOne L) :
    lineInverseMap hL hL (𝟙 L) = 𝟙 (lineInverse L hL) := by
  apply lineInversePairing_hom_ext hL
  intro W x y
  rw [lineInverseMap_evaluation]
  rfl

/-- Contravariant composition of the actual inverse-line maps. -/
theorem lineInverseMap_comp {L L' L'' : X.Modules}
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (hL'' : LocallyRankOne L'')
    (f : L ⟶ L') (g : L' ⟶ L'') :
    lineInverseMap hL hL'' (f ≫ g) =
      lineInverseMap hL' hL'' g ≫ lineInverseMap hL hL' f := by
  apply lineInversePairing_hom_ext hL
  intro W x y
  change (lineInverseSectionPairing L hL).app W x
      ((lineInverseMap hL hL'' (f ≫ g)).app W y) =
    (lineInverseSectionPairing L hL).app W x
      ((lineInverseMap hL hL' f).app W ((lineInverseMap hL' hL'' g).app W y))
  rw [lineInverseMap_evaluation, lineInverseMap_evaluation, lineInverseMap_evaluation]
  rfl

/-- The actual contravariant inverse-line isomorphism associated with an
original line-sheaf isomorphism. -/
def lineInverseIso {L L' : X.Modules}
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (e : L ≅ L') :
    lineInverse L' hL' ≅ lineInverse L hL where
  hom := lineInverseMap hL hL' e.hom
  inv := lineInverseMap hL' hL e.inv
  hom_inv_id := by
    rw [← lineInverseMap_comp, e.inv_hom_id, lineInverseMap_id]
  inv_hom_id := by
    rw [← lineInverseMap_comp, e.hom_inv_id, lineInverseMap_id]

end ArithCoh.SerreLambda
