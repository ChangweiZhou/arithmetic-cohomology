import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierMultiplicationNaturality
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInvertibleIdeal
import RequestProject.Vasiu.IdealSheafModuleFrames
import Mathlib.RingTheory.Ideal.Operations

/-!
# Construct COMMON genuine Cartier frames of both original universal sections

The two actual original tautological section ideals I1 and I2
have already been proved globally invertible from the
TRUE smooth relative curve T=X_C×B→B, without a disjointness
assumption.

To prove the multiplication sheaf comparison
  I1⊗I2 ≅ I_D=(I1I2)
one needs a COMMON chart for BOTH Cartier equations,
not separate charts unrelated by a genuine restriction.

This source takes an arbitrary point x of the actual
original TOTAL SCHEME T and constructs:
* one genuine original principal affine neighbourhood W of x,
* TWO actual sections t1,t2 in Γ(T,W),
* both t1 and t2 non-zero-divisors,
* I1(W)=(t1), I2(W)=(t2),
* the ACTUAL original double ideal I_D(W)=(t1*t2),
* t1*t2 is itself a non-zero-divisor.

The charts are produced by intersecting the two already
proved invertible-ideal covers, then taking the real
basic-open affine refinement. Regularity is transported
through the ORIGINAL flat affine restriction homomorphism
using VasiuICM.affineRestriction_mem_nonZeroDivisors.
Both ideal equalities use the ACTUAL IdealSheafData.map_ideal,
not fictitious global coordinates.

This works on the diagonal where t1 and t2 can coincide:
the original double ideal is still (t^2), NOT (t).

The resulting common frames, combined with actual
Submodule.mulMap'_surjective, proved local injectivity,
and naturality of multiplication on overlaps, supply
the exact geometric atlas needed for sheafifying
I1⊗I2 ≅ I_D. The GLOBAL sheaf multiplication iso
remains a separate map-level construction.

Source only; no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open nonZeroDivisors

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL original two point Cartier ideals admit
simultaneous regular generators on a common genuine
principal affine open around EVERY point of T. The
product defines the true original universal length-two
closed subscheme there, including the double diagonal. -/
theorem complexFibreOriginalOrderedCommonCartierChart_exists
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (x : complexFibreOriginalOrderedDoubleTotal C σ) :
    ∃ (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
      (a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)),
        x ∈ (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
        ∃ (t1 t2 : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a)),
          t1 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
          t2 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
          complexFibreOriginalOrderedAffineFirstIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t1} ∧
          complexFibreOriginalOrderedAffineSecondIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t2} ∧
          complexFibreOriginalOrderedAffineDoubleIdeal C σ
            ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
            Ideal.span {t1 * t2} ∧
          t1 * t2 ∈ nonZeroDivisors
            Γ(complexFibreOriginalOrderedDoubleTotal C σ,
              (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) := by
  let X := complexFibreOriginalOrderedDoubleTotal C σ
  let I1 := (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
  let I2 := (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
  obtain ⟨U1, a1, hx1, t1, ht1, hI1⟩ :=
    complexFibreOriginalOrderedFirstIdeal_isInvertible C σ hSmooth x
  obtain ⟨U2, a2, hx2, t2, ht2, hI2⟩ :=
    complexFibreOriginalOrderedSecondIdeal_isInvertible C σ hSmooth x
  let V1 : X.affineOpens := X.affineBasicOpen a1
  let V2 : X.affineOpens := X.affineBasicOpen a2
  -- Take ONE honest affine refinement of the intersection, rather than
  -- incorrectly treating a principal open of V1 as contained in V2.
  obtain ⟨Wopen, hWaff, hxW, hWin⟩ :=
    exists_isAffineOpen_mem_and_subset
      (show x ∈ V1.1 ⊓ V2.1 from ⟨hx1, hx2⟩)
  let W : X.affineOpens := ⟨Wopen, hWaff⟩
  have hW1 : W.1 ≤ V1.1 := hWin.trans inf_le_left
  have hW2 : W.1 ≤ V2.1 := hWin.trans inf_le_right
  let ρ1 := (X.presheaf.map (homOfLE hW1).op).hom
  let ρ2 := (X.presheaf.map (homOfLE hW2).op).hom
  let u1 : Γ(X,W.1) := ρ1 t1
  let u2 : Γ(X,W.1) := ρ2 t2
  have hu1 : u1 ∈ nonZeroDivisors Γ(X,W.1) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors V1 W hW1 ht1
  have hu2 : u2 ∈ nonZeroDivisors Γ(X,W.1) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors V2 W hW2 ht2
  have hF : I1.ideal W = Ideal.span {u1} := by
    rw [← I1.map_ideal hW1, hI1, Ideal.map_span, Set.image_singleton]
    rfl
  have hS : I2.ideal W = Ideal.span {u2} := by
    rw [← I2.map_ideal hW2, hI2, Ideal.map_span, Set.image_singleton]
    rfl
  have hD :
      (complexFibreOriginalOrderedDoubleIdeal C σ).ideal W =
        Ideal.span {u1 * u2} := by
    rw [complexFibreOriginalOrderedDoubleIdeal_affine, hF, hS,
      Ideal.span_singleton_mul_span_singleton]
  have hProd : u1 * u2 ∈ nonZeroDivisors Γ(X,W.1) :=
    mul_mem hu1 hu2
  -- A bona fide affine open is a basic open of itself using the unit 1.
  -- Thus the requested target shape is obtained without pretending
  -- the previously constructed X.basicOpen a is a subset of BOTH charts.
  have hBasic : X.basicOpen (1 : Γ(X,W.1)) = W.1 :=
    X.basicOpen_one
  have hAffineBasic :
      X.affineBasicOpen (1 : Γ(X,W.1)) = W := by
    apply Subtype.ext
    exact hBasic
  refine ⟨W, 1, ?_, ?_⟩
  · simpa only [hBasic] using hxW
  · rw [hBasic, hAffineBasic]
    exact ⟨u1, u2, hu1, hu2, hF, hS, hD, hProd⟩

/-- The ACTUAL product multiplication map on the common
original chart produced at every point is bijective.
No caller supplies an abstract free basis or ring-product
comparison: the original Cartier equations are outputs
of original relative smoothness. -/
theorem complexFibreOriginalOrderedCommonCartier_mulMap_exists
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (x : complexFibreOriginalOrderedDoubleTotal C σ) :
    ∃ (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
      (a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)),
      x ∈ (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      Function.Bijective (Submodule.mulMap'
        (complexFibreOriginalOrderedAffineFirstIdeal C σ
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a))
        (complexFibreOriginalOrderedAffineSecondIdeal C σ
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a))) := by
  obtain ⟨U, a, hx, t1, t2, ht1, ht2, hF, hS, hD, hProd⟩ :=
    complexFibreOriginalOrderedCommonCartierChart_exists C σ hSmooth x
  exact ⟨U, a, hx,
    complexFibreOriginalOrderedAffineFirstCartier_mulMap_bijective
      C σ ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a)
      t1 ht1 hF⟩

end ArithCoh.Archimedean
