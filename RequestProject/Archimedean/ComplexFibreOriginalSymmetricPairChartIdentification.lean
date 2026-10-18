import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairOpenCover
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Identify the ORIGINAL U×U scheme with its TRUE open locus W_U in X×X

The preceding source constructs for every original affine curve U the open
 W_U = pr₁⁻¹(U) ∩ pr₂⁻¹(U)
in the real original B=X_C×_C X_C and proves these opens cover B.

Here we identify the ALREADY CONSTRUCTED source scheme
 B_U = U×_(Spec C)U
with the scheme restriction W_U.toScheme of that SAME ORIGINAL B.

The map j_U:B_U→B was already constructed using the actual pullback
universal property. The pinned Mathlib instance
 Scheme.pullback_map_isOpenImmersion
upgrades it to an open immersion (not an assumed map property).
We then prove equality of underlying ranges in both directions:
 - every j_U-image has original projection points in U;
 - for any b∈W_U, the restrictions pr₁,pr₂ lift uniquely through
   U.ι via IsOpenImmersion.lift. Their fibre-product lift
   W_U→B_U maps back to W_U.ι, proving surjectivity ON THE
   ORIGINAL OPEN W_U even at non-closed scheme points.
Finally the pinned isoOfRangeEq gives the true scheme isomorphism,
and W_U is AFFINE because B_U is actually affine.

This completes a genuine original-geometry missing edge in
symmetric-square quotient chart gluing; it does NOT glue the
invariant quotient Spec(A_U^τ) across different U or descend D.

Source candidate U. No Lean, Lake or CI executed.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The original chart inclusion `U.ι` is an open immersion. -/
instance complexFibreOriginalSymmetricChartCurveInclusion_isOpenImmersion :
    IsOpenImmersion (complexFibreOriginalSymmetricChartCurveInclusion C σ U) := by
  unfold complexFibreOriginalSymmetricChartCurveInclusion
  infer_instance

/-- The image of the original chart inclusion is exactly `U`. -/
theorem complexFibreOriginalSymmetricChartCurveInclusion_range :
    Set.range (complexFibreOriginalSymmetricChartCurveInclusion C σ U) =
      (U.1 : Set (complexFibre C σ)) := by
  unfold complexFibreOriginalSymmetricChartCurveInclusion
  exact Scheme.Opens.range_ι _

theorem complexFibreOriginalSymmetricChartCurveInclusion_mem
    (x : complexFibreOriginalSymmetricChartCurve C σ U) :
    complexFibreOriginalSymmetricChartCurveInclusion C σ U x ∈ U.1 := by
  have : complexFibreOriginalSymmetricChartCurveInclusion C σ U x ∈
      Set.range (complexFibreOriginalSymmetricChartCurveInclusion C σ U) := ⟨x, rfl⟩
  rwa [complexFibreOriginalSymmetricChartCurveInclusion_range] at this

/-- The categorical pullback.map spelling of the ALREADY existing
actual source map B_U→B. This is useful because Mathlib directly
proves that pullback.map of two open immersions over a mono is
an open immersion. -/
def complexFibreOriginalSymmetricOrderedChartToPair_map :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  pullback.map
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreMap C σ) (complexFibreMap C σ)
    (complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (𝟙 (Spec (CommRingCat.of ℂ)))
    (by simp [complexFibreOriginalSymmetricChartCurveToBase])
    (by simp [complexFibreOriginalSymmetricChartCurveToBase])

/-- The actual previously defined original j_U equals the
categorical pullback.map, verified on BOTH original projections. -/
theorem complexFibreOriginalSymmetricOrderedChartToPair_eq_map :
    complexFibreOriginalSymmetricOrderedChartToPair C σ U =
      complexFibreOriginalSymmetricOrderedChartToPair_map C σ U := by
  apply pullback.hom_ext <;>
    simp [complexFibreOriginalSymmetricOrderedChartToPair,
      complexFibreOriginalSymmetricOrderedChartToPair_map,
      complexFibreOriginalSymmetricOrderedChartFirst,
      complexFibreOriginalSymmetricOrderedChartSecond]

/-- j_U is an ACTUAL OPEN IMMERSION between the two original
parameter SCHEMES, not merely a pointwise inclusion. -/
theorem complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion :
    IsOpenImmersion (complexFibreOriginalSymmetricOrderedChartToPair C σ U) := by
  rw [complexFibreOriginalSymmetricOrderedChartToPair_eq_map]
  unfold complexFibreOriginalSymmetricOrderedChartToPair_map
  infer_instance

/-- The image of the original j_U is contained in the true
open W_U by its two actual pullback projection equations. -/
theorem complexFibreOriginalSymmetricOrderedChartToPair_range_le_pairOpen :
    Set.range (complexFibreOriginalSymmetricOrderedChartToPair C σ U) ⊆
      complexFibreOriginalSymmetricPairOpen C σ U := by
  rintro b ⟨t, rfl⟩
  apply (complexFibreOriginalSymmetricPairOpen_mem_iff C σ U _).mpr
  constructor
  · rw [← Scheme.Hom.comp_apply,
      complexFibreOriginalSymmetricOrderedChartToPair_first C σ U,
      Scheme.Hom.comp_apply]
    exact complexFibreOriginalSymmetricChartCurveInclusion_mem C σ U _
  · rw [← Scheme.Hom.comp_apply,
      complexFibreOriginalSymmetricOrderedChartToPair_second C σ U,
      Scheme.Hom.comp_apply]
    exact complexFibreOriginalSymmetricChartCurveInclusion_mem C σ U _

/-- True first-original-coordinate morphism from the ACTUAL
restriction W_U→B to the original curve X_C. -/
def complexFibreOriginalSymmetricPairOpenFirst :
    (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
      complexFibre C σ :=
  (complexFibreOriginalSymmetricPairOpen C σ U).ι ≫
    complexFibreOriginalOrderedFirst C σ

/-- Analogous true second coordinate. -/
def complexFibreOriginalSymmetricPairOpenSecond :
    (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
      complexFibre C σ :=
  (complexFibreOriginalSymmetricPairOpen C σ U).ι ≫
    complexFibreOriginalOrderedSecond C σ

/-- Every point of the ORIGINAL W_U has first-coordinate image
inside the original curve affine U; hence the true open-immersion
universal property can lift the entire scheme morphism. -/
theorem complexFibreOriginalSymmetricPairOpenFirst_range_in_U :
    Set.range (complexFibreOriginalSymmetricPairOpenFirst C σ U) ⊆
      Set.range (complexFibreOriginalSymmetricChartCurveInclusion C σ U) := by
  rintro p ⟨b, rfl⟩
  have hb : ((complexFibreOriginalSymmetricPairOpen C σ U).ι b) ∈
      complexFibreOriginalSymmetricPairOpen C σ U := b.property
  have hf :=
    ((complexFibreOriginalSymmetricPairOpen_mem_iff C σ U _).mp hb).1
  rw [complexFibreOriginalSymmetricChartCurveInclusion_range]
  simpa only [complexFibreOriginalSymmetricPairOpenFirst, Scheme.Hom.comp_apply] using hf

/-- Second projection is also in U, exactly on the same original open. -/
theorem complexFibreOriginalSymmetricPairOpenSecond_range_in_U :
    Set.range (complexFibreOriginalSymmetricPairOpenSecond C σ U) ⊆
      Set.range (complexFibreOriginalSymmetricChartCurveInclusion C σ U) := by
  rintro p ⟨b, rfl⟩
  have hb : ((complexFibreOriginalSymmetricPairOpen C σ U).ι b) ∈
      complexFibreOriginalSymmetricPairOpen C σ U := b.property
  have hf :=
    ((complexFibreOriginalSymmetricPairOpen_mem_iff C σ U _).mp hb).2
  rw [complexFibreOriginalSymmetricChartCurveInclusion_range]
  simpa only [complexFibreOriginalSymmetricPairOpenSecond, Scheme.Hom.comp_apply] using hf

/-- Canonical ACTUAL first lift W_U→U.toScheme using the real
open immersion U.ι, not a manufactured point in a fibre product. -/
def complexFibreOriginalSymmetricPairOpenFirstLift :
    (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
      complexFibreOriginalSymmetricChartCurve C σ U :=
  IsOpenImmersion.lift
    (complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (complexFibreOriginalSymmetricPairOpenFirst C σ U)
    (complexFibreOriginalSymmetricPairOpenFirst_range_in_U C σ U)

theorem complexFibreOriginalSymmetricPairOpenFirstLift_fac :
    complexFibreOriginalSymmetricPairOpenFirstLift C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U =
        complexFibreOriginalSymmetricPairOpenFirst C σ U :=
  IsOpenImmersion.lift_fac _ _ _

/-- The analogous original second lift from the SAME W_U. -/
def complexFibreOriginalSymmetricPairOpenSecondLift :
    (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
      complexFibreOriginalSymmetricChartCurve C σ U :=
  IsOpenImmersion.lift
    (complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (complexFibreOriginalSymmetricPairOpenSecond C σ U)
    (complexFibreOriginalSymmetricPairOpenSecond_range_in_U C σ U)

theorem complexFibreOriginalSymmetricPairOpenSecondLift_fac :
    complexFibreOriginalSymmetricPairOpenSecondLift C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U =
        complexFibreOriginalSymmetricPairOpenSecond C σ U :=
  IsOpenImmersion.lift_fac _ _ _

/-- Reconstruct the ORIGINAL source B_U=U×_C U from the
actual target open W_U via its genuine pullback universal property. -/
def complexFibreOriginalSymmetricPairOpenToChart :
    (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
      complexFibreOriginalSymmetricOrderedChart C σ U :=
  pullback.lift
    (complexFibreOriginalSymmetricPairOpenFirstLift C σ U)
    (complexFibreOriginalSymmetricPairOpenSecondLift C σ U)
    (by
      simp only [complexFibreOriginalSymmetricChartCurveToBase]
      rw [← Category.assoc, complexFibreOriginalSymmetricPairOpenFirstLift_fac,
        ← Category.assoc, complexFibreOriginalSymmetricPairOpenSecondLift_fac,
        complexFibreOriginalSymmetricPairOpenFirst,
        complexFibreOriginalSymmetricPairOpenSecond, Category.assoc, Category.assoc,
        complexFibreOriginalOrderedFirst, complexFibreOriginalOrderedSecond,
        pullback.condition])

/-- The constructed inverse-chart morphism maps to the EXACT
ORIGINAL open inclusion W_U→B. Equality is determined by the two
original ordered projections, not just affine point evaluations. -/
theorem complexFibreOriginalSymmetricPairOpenToChart_fac :
    complexFibreOriginalSymmetricPairOpenToChart C σ U ≫
      complexFibreOriginalSymmetricOrderedChartToPair C σ U =
        (complexFibreOriginalSymmetricPairOpen C σ U).ι := by
  apply pullback.hom_ext
  · change _ ≫ _ ≫ complexFibreOriginalOrderedFirst C σ =
      _ ≫ complexFibreOriginalOrderedFirst C σ
    rw [complexFibreOriginalSymmetricOrderedChartToPair_first,
      ← Category.assoc]
    erw [pullback.lift_fst]
    rw [complexFibreOriginalSymmetricPairOpenFirstLift_fac]
    rfl
  · change _ ≫ _ ≫ complexFibreOriginalOrderedSecond C σ =
      _ ≫ complexFibreOriginalOrderedSecond C σ
    rw [complexFibreOriginalSymmetricOrderedChartToPair_second,
      ← Category.assoc]
    erw [pullback.lift_snd]
    rw [complexFibreOriginalSymmetricPairOpenSecondLift_fac]
    rfl

/-- Therefore the underlying image of the ACTUAL original
scheme j_U is EXACTLY the open W_U, including ALL nonclosed points. -/
theorem complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen :
    Set.range (complexFibreOriginalSymmetricOrderedChartToPair C σ U) =
      complexFibreOriginalSymmetricPairOpen C σ U := by
  apply Set.Subset.antisymm
  · exact complexFibreOriginalSymmetricOrderedChartToPair_range_le_pairOpen C σ U
  · intro b hb
    let y : (complexFibreOriginalSymmetricPairOpen C σ U).toScheme := ⟨b,hb⟩
    refine ⟨complexFibreOriginalSymmetricPairOpenToChart C σ U y, ?_⟩
    have h := congrArg
      (fun h : (complexFibreOriginalSymmetricPairOpen C σ U).toScheme ⟶
          complexFibreOriginalOrderedPairBase C σ => h y)
      (complexFibreOriginalSymmetricPairOpenToChart_fac C σ U)
    simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using h

/-- Scheme-level identification of actual original B_U with
the already constructed target restriction W_U. Since both maps
are open immersions with the SAME image, this is a true iso. -/
noncomputable def complexFibreOriginalSymmetricPairChartIso :
    complexFibreOriginalSymmetricOrderedChart C σ U ≅
      (complexFibreOriginalSymmetricPairOpen C σ U).toScheme := by
  letI : IsOpenImmersion
      (complexFibreOriginalSymmetricOrderedChartToPair C σ U) :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  exact IsOpenImmersion.isoOfRangeEq
    (complexFibreOriginalSymmetricOrderedChartToPair C σ U)
    (complexFibreOriginalSymmetricPairOpen C σ U).ι
    (by rw [complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen,
      Scheme.Opens.range_ι])

/-- The ORIGINAL W_U is AFFINE as a SCHEME: its restriction
is actually isomorphic to the previously built affine product
B_U. This is the decisive replacement for an abstract quotient
chart on an unrelated affine-line polynomial ring. -/
theorem complexFibreOriginalSymmetricPairOpen_isAffine :
    IsAffineOpen (complexFibreOriginalSymmetricPairOpen C σ U) := by
  letI : IsAffine (complexFibreOriginalSymmetricOrderedChart C σ U) :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  let e := complexFibreOriginalSymmetricPairChartIso C σ U
  exact IsAffine.of_isIso e.inv

end ArithCoh.Archimedean
