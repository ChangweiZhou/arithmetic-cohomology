module

public import RequestProject.Archimedean.GlobalSchemePoint

/-!
# A genuine common point on a common principal refinement

Two affine-open lifts of the same scheme-valued point admit a common
principal-open lift. This is independent of charts, analytic evaluation
hypotheses, smoothness, and any choice of global topology.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U V : X.Opens} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- A common actual point lifts to an open principal in each affine open. -/
theorem exists_commonPrincipal_pointLift
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (pU : AffineSchemePoint f U) (pV : AffineSchemePoint f V)
    (hp : pU.1 ≫ U.ι = pV.1 ≫ V.ι) :
    ∃ (W : X.Opens) (iU : W ≤ U) (iV : W ≤ V)
      (a : Γ(X, U)) (b : Γ(X, V)),
      W = X.basicOpen a ∧ W = X.basicOpen b ∧
      ∃ q : AffineSchemePoint f W,
        mapOfLE f iU q = pU ∧ mapOfLE f iV q = pV := by
  let x : X := (pU.1 ≫ U.ι) default
  have hxU : x ∈ U := (pU.1 default).property
  have hxV : x ∈ V := by
    change (pU.1 ≫ U.ι) default ∈ V
    rw [hp]
    exact (pV.1 default).property
  obtain ⟨a, b, hab, hx⟩ := exists_basicOpen_le_affine_inter hU hV x ⟨hxU, hxV⟩
  let W : X.Opens := X.basicOpen a
  have iU : W ≤ U := X.basicOpen_le a
  have iV : W ≤ V := by
    change X.basicOpen a ≤ V
    rw [hab]
    exact X.basicOpen_le b
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f W (pU.1 ≫ U.ι)
    (by simpa only [Category.assoc] using pU.2) hx
  have hqU : mapOfLE f iU q = pU := by
    apply Subtype.ext
    apply (cancel_mono U.ι).1
    change (mapOfLE f iU q).1 ≫ U.ι = pU.1 ≫ U.ι
    rw [mapOfLE_comp_ι]
    exact hq
  have hqV : mapOfLE f iV q = pV := by
    apply Subtype.ext
    apply (cancel_mono V.ι).1
    change (mapOfLE f iV q).1 ≫ V.ι = pV.1 ≫ V.ι
    rw [mapOfLE_comp_ι]
    exact hq.trans hp
  exact ⟨W, iU, iV, a, b, rfl, hab, q, hqU, hqV⟩

end ArithCoh.Archimedean.AffineSchemePoint
