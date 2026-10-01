module

public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.Geometry.P1TwistSections
public import RequestProject.Round4E.ProjectiveCurve

/-! Regressions transporting actual section equivalences in degrees
0,-1,-2,1,2,-4 and preserving the base action of the actual structure morphism.
No cohomology theorem is constructed or transported. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Geom ArithCoh.P1Geom
namespace ArithCoh.Projective
variable (R : Type) [CommRing R]

/-- The canonical base-ring map obtained from the actual scheme structure morphism. -/
def structureScalar (N : ℕ) : R →+* Γ(space R N, ⊤) :=
  (structureMap R N).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The N=1 comparison preserves the canonical action from the actual structure morphism. -/
theorem PNTwist_p1_iso_structureScalar (n : ℤ) (W : (P1Proj R).Opens) (r : R)
    (s : Γ(PNTwist R 1 n, W)) :
    (PNTwist_p1_iso R n).hom.app W (resO (le_top : W ≤ ⊤) (structureScalar R 1 r) • s) =
      resO (le_top : W ≤ ⊤) (structureScalar R 1 r) • (PNTwist_p1_iso R n).hom.app W s :=
  Scheme.Modules.Hom.app_smul _ _ _

/-- New sheaf chart-zero section equivalence in the established polynomial coordinates. -/
def PNTwistP1SecZero (n : ℤ) : Γ(PNTwist R 1 n, U₀ R) ≃+ Polynomial R :=
  (twistChartSections R 1 n 0 le_rfl).toAddEquiv.trans (secEquiv₀ R).toAddEquiv

/-- New sheaf chart-one section equivalence in the established polynomial coordinates. -/
def PNTwistP1SecOne (n : ℤ) : Γ(PNTwist R 1 n, U₁ R) ≃+ Polynomial R :=
  (twistChartSections R 1 n 1 le_rfl).toAddEquiv.trans (secEquiv₁ R).toAddEquiv

/-- New sheaf overlap equivalence in the established Laurent coordinate. -/
def PNTwistP1SecOverlap (n : ℤ) :
    Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R :=
  (twistChartSections R 1 n 0 inf_le_left).toAddEquiv.trans (secEquiv₀₁ R).toAddEquiv

/-- Exact transport of the existing P1TwistSections equivalence on chart zero. -/
theorem PNTwist_p1_twistSecZero (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R)) :
    twistSec₀ R n ((PNTwist_p1_iso R n).hom.app (U₀ R) s) = PNTwistP1SecZero R n s := rfl

/-- Exact transport on chart one. -/
theorem PNTwist_p1_twistSecOne (n : ℤ) (s : Γ(PNTwist R 1 n, U₁ R)) :
    twistSec₁ R n ((PNTwist_p1_iso R n).hom.app (U₁ R) s) = PNTwistP1SecOne R n s := rfl

/-- Exact transport on the actual overlap. -/
theorem PNTwist_p1_twistSecOverlap (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R ⊓ U₁ R)) :
    twistSec₀₁ R n ((PNTwist_p1_iso R n).hom.app (U₀ R ⊓ U₁ R) s) =
      PNTwistP1SecOverlap R n s := rfl

/-- Transport of the actual left restriction in the original polynomial/Laurent coordinates. -/
theorem PNTwist_p1_res_zero (n : ℤ) (s : Γ(PNTwist R 1 n, U₀ R)) :
    PNTwistP1SecOverlap R n
      ((PNTwist R 1 n).presheaf.map (homOfLE (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R)).op s) =
      Polynomial.toLaurent (PNTwistP1SecZero R n s) := by
  change secEquiv₀₁ R (twistChartSections R 1 n 0 inf_le_left
      ((PNTwist R 1 n).presheaf.map (homOfLE inf_le_left).op s)) = _
  rw [twistChartSections_res R 1 n 0 le_rfl inf_le_left]
  exact P1Geom.secEquiv₀₁_res₀ (twistChartSections R 1 n 0 le_rfl s)

/-- Transport of the actual right restriction, including the correct n-dependent twist. -/
theorem PNTwist_p1_res_one (n : ℤ) (s : Γ(PNTwist R 1 n, U₁ R)) :
    PNTwistP1SecOverlap R n
      ((PNTwist R 1 n).presheaf.map (homOfLE (inf_le_right : U₀ R ⊓ U₁ R ≤ U₁ R)).op s) =
      LaurentPolynomial.T n * LaurentPolynomial.invert
        (Polynomial.toLaurent (PNTwistP1SecOne R n s)) := by
  have h := P1Geom.twist_res₁ R n ((PNTwist_p1_iso R n).hom.app (U₁ R) s)
  rw [← PNTwist_p1_twistSecOverlap]
  change twistSec₀₁ R n ((PNTwist_p1_iso R n).hom.app (U₀ R ⊓ U₁ R)
      ((PNTwist R 1 n).presheaf.map (homOfLE inf_le_right).op s)) = _
  rw [PNTwist_p1_iso_res]
  exact h

/-- Explicit degree-0 actual P1 section transport regression. -/
theorem PNTwist_p1_transport_zero :
    (∀ s : Γ(PNTwist R 1 0, U₀ R),
      twistSec₀ R 0 ((PNTwist_p1_iso R 0).hom.app (U₀ R) s) = PNTwistP1SecZero R 0 s) ∧
    (∀ s : Γ(PNTwist R 1 0, U₁ R),
      twistSec₁ R 0 ((PNTwist_p1_iso R 0).hom.app (U₁ R) s) = PNTwistP1SecOne R 0 s) ∧
    (∀ s : Γ(PNTwist R 1 0, U₀ R ⊓ U₁ R),
      twistSec₀₁ R 0 ((PNTwist_p1_iso R 0).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R 0 s) :=
  ⟨PNTwist_p1_twistSecZero R 0, PNTwist_p1_twistSecOne R 0, PNTwist_p1_twistSecOverlap R 0⟩

/-- Explicit degree-(-1) actual P1 section transport regression. -/
theorem PNTwist_p1_transport_neg_one :
    (∀ s : Γ(PNTwist R 1 (-1), U₀ R),
      twistSec₀ R (-1) ((PNTwist_p1_iso R (-1)).hom.app (U₀ R) s) = PNTwistP1SecZero R (-1) s) ∧
    (∀ s : Γ(PNTwist R 1 (-1), U₁ R),
      twistSec₁ R (-1) ((PNTwist_p1_iso R (-1)).hom.app (U₁ R) s) = PNTwistP1SecOne R (-1) s) ∧
    (∀ s : Γ(PNTwist R 1 (-1), U₀ R ⊓ U₁ R),
      twistSec₀₁ R (-1) ((PNTwist_p1_iso R (-1)).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R (-1) s) :=
  ⟨PNTwist_p1_twistSecZero R (-1), PNTwist_p1_twistSecOne R (-1), PNTwist_p1_twistSecOverlap R (-1)⟩

/-- Explicit degree-(-2) actual P1 section transport regression. -/
theorem PNTwist_p1_transport_neg_two :
    (∀ s : Γ(PNTwist R 1 (-2), U₀ R),
      twistSec₀ R (-2) ((PNTwist_p1_iso R (-2)).hom.app (U₀ R) s) = PNTwistP1SecZero R (-2) s) ∧
    (∀ s : Γ(PNTwist R 1 (-2), U₁ R),
      twistSec₁ R (-2) ((PNTwist_p1_iso R (-2)).hom.app (U₁ R) s) = PNTwistP1SecOne R (-2) s) ∧
    (∀ s : Γ(PNTwist R 1 (-2), U₀ R ⊓ U₁ R),
      twistSec₀₁ R (-2) ((PNTwist_p1_iso R (-2)).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R (-2) s) :=
  ⟨PNTwist_p1_twistSecZero R (-2), PNTwist_p1_twistSecOne R (-2), PNTwist_p1_twistSecOverlap R (-2)⟩

/-- Explicit degree-1 actual P1 section transport regression. -/
theorem PNTwist_p1_transport_one :
    (∀ s : Γ(PNTwist R 1 1, U₀ R),
      twistSec₀ R 1 ((PNTwist_p1_iso R 1).hom.app (U₀ R) s) = PNTwistP1SecZero R 1 s) ∧
    (∀ s : Γ(PNTwist R 1 1, U₁ R),
      twistSec₁ R 1 ((PNTwist_p1_iso R 1).hom.app (U₁ R) s) = PNTwistP1SecOne R 1 s) ∧
    (∀ s : Γ(PNTwist R 1 1, U₀ R ⊓ U₁ R),
      twistSec₀₁ R 1 ((PNTwist_p1_iso R 1).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R 1 s) :=
  ⟨PNTwist_p1_twistSecZero R 1, PNTwist_p1_twistSecOne R 1, PNTwist_p1_twistSecOverlap R 1⟩

/-- Explicit degree-2 actual P1 section transport regression. -/
theorem PNTwist_p1_transport_two :
    (∀ s : Γ(PNTwist R 1 2, U₀ R),
      twistSec₀ R 2 ((PNTwist_p1_iso R 2).hom.app (U₀ R) s) = PNTwistP1SecZero R 2 s) ∧
    (∀ s : Γ(PNTwist R 1 2, U₁ R),
      twistSec₁ R 2 ((PNTwist_p1_iso R 2).hom.app (U₁ R) s) = PNTwistP1SecOne R 2 s) ∧
    (∀ s : Γ(PNTwist R 1 2, U₀ R ⊓ U₁ R),
      twistSec₀₁ R 2 ((PNTwist_p1_iso R 2).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R 2 s) :=
  ⟨PNTwist_p1_twistSecZero R 2, PNTwist_p1_twistSecOne R 2, PNTwist_p1_twistSecOverlap R 2⟩

/-- Explicit degree-(-4) actual P1 section transport regression. -/
theorem PNTwist_p1_transport_neg_four :
    (∀ s : Γ(PNTwist R 1 (-4), U₀ R),
      twistSec₀ R (-4) ((PNTwist_p1_iso R (-4)).hom.app (U₀ R) s) = PNTwistP1SecZero R (-4) s) ∧
    (∀ s : Γ(PNTwist R 1 (-4), U₁ R),
      twistSec₁ R (-4) ((PNTwist_p1_iso R (-4)).hom.app (U₁ R) s) = PNTwistP1SecOne R (-4) s) ∧
    (∀ s : Γ(PNTwist R 1 (-4), U₀ R ⊓ U₁ R),
      twistSec₀₁ R (-4) ((PNTwist_p1_iso R (-4)).hom.app (U₀ R ⊓ U₁ R) s) =
        PNTwistP1SecOverlap R (-4) s) :=
  ⟨PNTwist_p1_twistSecZero R (-4), PNTwist_p1_twistSecOne R (-4), PNTwist_p1_twistSecOverlap R (-4)⟩

end ArithCoh.Projective
