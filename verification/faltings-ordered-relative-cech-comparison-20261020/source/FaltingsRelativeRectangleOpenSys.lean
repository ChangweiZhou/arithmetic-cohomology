import FaltingsOrderedRelativeCechComparison

/-! The actual rectangle opens form the finite intersection system and cover
used by the relative Čech complex. No cohomology comparison is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.SheafCech
namespace ArithCoh.Archimedean.H1BaseChange.RelativeCech
variable {R : Type} [CommRing R] {X Y : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
  {ι : Type} [LinearOrder ι] (O : OpenSys X.toTopCat ι)

/-- The original rectangle opens, as an actual intersection system. -/
def rectangleOpenSys (V : Y.Opens) : OpenSys (RelativeRectangle.total f g).toTopCat ι where
  O I := RelativeRectangle.rectangle f g (O.O I) V
  union I J := by
    change RelativeRectangle.first f g ⁻¹ᵁ O.O (I ∪ J) ⊓ _ = _
    rw [O.union, Scheme.Hom.preimage_inf]
    exact inf_inf_distrib_right _ _ _

/-- Covering on the original curve transfers to the actual rectangle opens. -/
theorem rectangleOpenSys_cov (hcov : O.O ∅ ≤ ⨆ i, O.O {i}) (V : Y.Opens) :
    (rectangleOpenSys f g O V).O ∅ ≤ ⨆ i, (rectangleOpenSys f g O V).O {i} := by
  change RelativeRectangle.first f g ⁻¹ᵁ O.O ∅ ⊓ RelativeRectangle.projection f g ⁻¹ᵁ V ≤
    ⨆ i, RelativeRectangle.first f g ⁻¹ᵁ O.O {i} ⊓ RelativeRectangle.projection f g ⁻¹ᵁ V
  rw [← iSup_inf_eq, ← Scheme.Hom.preimage_iSup]
  exact inf_le_inf ((RelativeRectangle.first f g).preimage_mono hcov) le_rfl

/-- The augmentation open is the full inverse image of the base open when
the curve intersection system has the whole curve as augmentation. -/
theorem rectangleOpenSys_empty (hO : O.O ∅ = ⊤) (V : Y.Opens) :
    (rectangleOpenSys f g O V).O ∅ = RelativeRectangle.projection f g ⁻¹ᵁ V := by
  change RelativeRectangle.first f g ⁻¹ᵁ O.O ∅ ⊓ RelativeRectangle.projection f g ⁻¹ᵁ V = _
  rw [hO, Scheme.Hom.preimage_top, top_inf_eq]

/-- Actual nonempty rectangle intersections are affine on an affine base open. -/
theorem rectangleOpenSys_isAffine
    (hO : ∀ I : Finset ι, I.Nonempty → IsAffineOpen (O.O I))
    (V : Y.Opens) (hV : IsAffineOpen V) {I : Finset ι} (hI : I.Nonempty) :
    IsAffineOpen ((rectangleOpenSys f g O V).O I) :=
  RelativeRectangle.rectangle_isAffineOpen f g (O.O I) (hO I hI) V hV

end ArithCoh.Archimedean.H1BaseChange.RelativeCech
