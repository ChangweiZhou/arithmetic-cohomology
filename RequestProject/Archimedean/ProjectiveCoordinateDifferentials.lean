module

public import RequestProject.ProjectiveTwists.CoordinateRatios
public import Mathlib.RingTheory.Kaehler.Basic

/-! Differential transition formulas for the literal projective coordinate
sections. The formulas hold on the intersection of two coordinate charts;
the numerator coordinate need not be invertible. This supplies the actual
entries needed by a later ambient canonical determinant comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The genuine ratio identity only needs the two denominator charts. -/
theorem coordinateSection_comp_twoCharts (i j l : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    resO hi (coordinateSection R N i j) * resO hj (coordinateSection R N j l) =
      resO hi (coordinateSection R N i l) := by
  apply Subtype.ext
  funext p
  apply HomogeneousLocalization.val_injective
  change (((resO hi (coordinateSection R N i j)).1 p) *
    ((resO hj (coordinateSection R N j l)).1 p)).val =
      ((resO hi (coordinateSection R N i l)).1 p).val
  rw [HomogeneousLocalization.val_mul, coordinateSection_val, coordinateSection_val,
    coordinateSection_val, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- The actual differential of each target coordinate on a genuine two-chart
overlap. Its coefficients are the original regular coordinate sections. -/
theorem coordinateSection_derivation_transition
    {k M : Type*} [CommRing k] [AddCommGroup M]
    {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)] [Module Γ(space R N, W) M] [Module k M]
    [IsScalarTower k Γ(space R N, W) M]
    (D : Derivation k Γ(space R N, W) M)
    (i j l : Fin (N + 1)) (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    D (resO hj (coordinateSection R N j l)) =
      resO hj (coordinateSection R N j i) • D (resO hi (coordinateSection R N i l)) -
        (resO hi (coordinateSection R N i l) *
          resO hj (coordinateSection R N j i) ^ 2) •
            D (resO hi (coordinateSection R N i j)) := by
  have hinv : D (resO hj (coordinateSection R N j i)) =
      -(resO hj (coordinateSection R N j i)) ^ 2 •
        D (resO hi (coordinateSection R N i j)) :=
    D.leibniz_of_mul_eq_one (by
      rw [coordinateSection_comp_twoCharts R N j i j hj hi, coordinateSection_self])
  rw [← coordinateSection_comp_twoCharts R N j i l hj hi, D.leibniz, hinv,
    smul_smul]
  simp only [mul_neg, neg_smul, sub_eq_add_neg]

/-- The same formula in the actual Kähler module, with its universal differential. -/
theorem coordinateSection_kaehler_transition
    {k : Type*} [CommRing k] {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)]
    (i j l : Fin (N + 1)) (hi : W ≤ standardOpen R N i)
    (hj : W ≤ standardOpen R N j) :
    KaehlerDifferential.D k Γ(space R N, W) (resO hj (coordinateSection R N j l)) =
      resO hj (coordinateSection R N j i) •
        KaehlerDifferential.D k Γ(space R N, W) (resO hi (coordinateSection R N i l)) -
        (resO hi (coordinateSection R N i l) *
          resO hj (coordinateSection R N j i) ^ 2) •
            KaehlerDifferential.D k Γ(space R N, W) (resO hi (coordinateSection R N i j)) :=
  coordinateSection_derivation_transition R N (KaehlerDifferential.D k Γ(space R N, W))
    i j l hi hj

end ArithCoh.Projective
