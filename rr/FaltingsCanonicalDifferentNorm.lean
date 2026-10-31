import FaltingsCanonicalDifferentCodifferent
import FaltingsRRHorizontalResidueChartChoice
import FaltingsRRHorizontalAdjunctionProductFormulaTrace
import FaltingsRRPublicNamesUnfold

/-! M13 / A07 (K lane): the different of the order O_E and the horizontal constant b_E.

Finite part (unconditional):
* `frrCanonicalTraceScalar_self`: the trace determinant scalar c′(r, r) is `Algebra.discr K r`.
* `frrCanonicalDiscr_codifferent_product`: for EVERY K-basis r of L = K(E),
  span{disc r} · det_r(O_E) · det_r(𝔇⁻¹) = 1, with 𝔇⁻¹ the codifferent of O_E.
* `frrCanonicalOrderDiscriminant` 𝔡: span{disc r} · DB · DB for the native basis r of DB.
  `frrCanonicalOrderDiscriminant_index`: det_{r'}(𝔇⁻¹) · 𝔡 = det_{r'}(O_E) for every basis r';
  so 𝔡 is the 𝓞 K-index ideal [𝔇⁻¹ : O_E] (independent of all bases), and
  N(𝔡) = N(𝔇_{O_E}) (`frrCanonicalDifferentLogNorm`).
* `frrCanonicalHorizontalConstant_eq`: b_E = −½ log N(𝔇_{O_E})
  + Σ_w m_w (½ log‖σ_w disc r‖ − log Q_B(w)) − Σ_w m_w log V_w.

Archimedean part (isolated as one named Prop):
* `FrrCanonicalUnitFrameDiscriminant`: Q_B(w)² = ‖σ_w(disc r)‖ (the unit frame norm of H⁰(E,O_E)
  at w is the covolume of the native basis under the embeddings of L over σ_w).
* `frrCanonicalHorizontalConstant_eq_different`: under it,
  b_E = −½ log N(𝔇_{O_E}) − Σ_w m_w log V_w.
  The Green term V_w (product of G(x_i,x_j)⁻¹ over the points of E over w) is part of the
  definition of b_E; it is 1 when E has one point over each w (sections, see
  `FaltingsCanonicalSectionAdjunction`), and is NOT 1 in general, so the literal
  b_E = −½ log N(𝔇) holds exactly for sections. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped TensorProduct nonZeroDivisors BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The unit `span{x}` of `Submodule (𝓞 K) K`, for `x ≠ 0`. -/
def frrCanonicalSpanUnit {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    (Submodule (𝓞 K) K)ˣ where
  val := Submodule.span (𝓞 K) {x}
  inv := Submodule.span (𝓞 K) {x⁻¹}
  val_inv := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, mul_inv_cancel₀ hx,
      ← Submodule.one_eq_span]
  inv_val := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, inv_mul_cancel₀ hx,
      ← Submodule.one_eq_span]

theorem frrCanonicalSpanUnit_absNorm {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates (frrCanonicalSpanUnit x hx) :
      FractionalIdeal (𝓞 K)⁰ K) : ℝ) = ∏ w : InfinitePlace K, ‖w.embedding x‖ ^ w.mult := by
  have hf : (ActualRR.fractionalCoordinates (frrCanonicalSpanUnit x hx) :
      FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ x := by
    apply FractionalIdeal.coeToSubmodule_injective
    change ((ActualRR.fractionalCoordinates (frrCanonicalSpanUnit x hx) :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) =
      ((FractionalIdeal.spanSingleton (𝓞 K)⁰ x : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
    rw [FractionalIdeal.coe_spanSingleton, ActualRR.fractionalCoordinates_submodule]
    rfl
  rw [hf, FractionalIdeal.absNorm_span_singleton, ← mixedEmbedding.norm_eq_norm,
    mixedEmbedding.norm_apply]
  simp only [mixedEmbedding.normAtPlace_apply, InfinitePlace.norm_embedding_eq]

theorem frrCanonical_absNorm_ne_zero {K : Type} [Field K] [NumberField K]
    (I : (Submodule (𝓞 K) K)ˣ) :
    (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 :=
  Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr
    (Units.ne_zero (ActualRR.fractionalCoordinates I)))

section Finite
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local notation "L" => primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalDifferentNormField : Field L :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalDifferentNormFinite : FiniteDimensional K L :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalDifferentNormSeparable : Algebra.IsSeparable K L :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- The trace determinant scalar of `originalSupportedResidueTraceScalar`, with the same
basis on both sides, is the discriminant of that basis. -/
theorem frrCanonicalTraceScalar_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Module.Basis ι K L) :
    determinantScalar r r.dualBasis
      ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)) = Algebra.discr K r := by
  unfold determinantScalar
  rw [Module.Basis.det_apply, Algebra.discr_def, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr, Matrix.transpose_apply,
    Algebra.traceMatrix_apply, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]

/-- **span{disc r} · det_r(O_E) · det_r(𝔇⁻¹) = 1** for every K-basis r of L. -/
theorem frrCanonicalDiscr_codifferent_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Module.Basis ι K L) :
    Submodule.span (𝓞 K) {Algebra.discr K r} *
      (detIdeal r (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule *
        detIdeal r (frrCanonicalCodifferent C E)) = 1 := by
  let ch := frrResidueChart C E
  haveI := ch.instNonempty
  have h := actualHorizontalResidueH0Image_globalTraceProduct C E ch.k ch.V ch.hV ch.hj ch.ha r r
  change Submodule.span (𝓞 K) {determinantScalar r r.dualBasis
      ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L))} *
    (detIdeal r (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule *
      detIdeal r (actualHorizontalResidueH0Image C E ch.k ch.V ch.hV ch.hj ch.ha)) = 1 at h
  rwa [frrCanonicalTraceScalar_self, frrCanonicalResidueH0Image_eq_codifferent] at h

/-- The native K-basis r of L underlying DB (the `r` of `originalSupportedResidueTraceScalar`). -/
def frrCanonicalUnitBasis :
    Module.Basis (Fin (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).rank) K L :=
  (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).basis.map
    (actualHorizontalUnitH0GenericEquiv C E)

omit [IsIntegral E.D] in
/-- DB is det_r(O_E) for the native basis. -/
theorem frrCanonicalUnitBasis_detIdeal :
    detIdeal (frrCanonicalUnitBasis C E)
        (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule =
      ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
        Submodule (𝓞 K) K) :=
  actualHorizontalUnitH0DetData_coordinates C E

theorem frrCanonicalUnitBasis_discr_ne_zero : Algebra.discr K (frrCanonicalUnitBasis C E) ≠ 0 :=
  Algebra.discr_not_zero_of_basis K (frrCanonicalUnitBasis C E)

/-- The discriminant ideal 𝔡(O_E/𝓞 K) := span{disc r} · DB², in the native basis r. -/
def frrCanonicalOrderDiscriminant : (Submodule (𝓞 K) K)ˣ :=
  frrCanonicalSpanUnit (Algebra.discr K (frrCanonicalUnitBasis C E))
      (frrCanonicalUnitBasis_discr_ne_zero C E) *
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice *
    (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice

/-- **A07, the different as an index.** For EVERY K-basis r' of L,
det_{r'}(𝔇⁻¹) · 𝔡 = det_{r'}(O_E): 𝔡 is the 𝓞 K-index ideal [𝔇⁻¹ : O_E] of the order in its
codifferent, independently of all bases. -/
theorem frrCanonicalOrderDiscriminant_index {ι : Type} [Fintype ι] [DecidableEq ι]
    (r' : Module.Basis ι K L) :
    detIdeal r' (frrCanonicalCodifferent C E) * (frrCanonicalOrderDiscriminant C E : Submodule (𝓞 K) K) =
      detIdeal r' (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule := by
  let r := frrCanonicalUnitBasis C E
  let B := (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule
  have h := frrCanonicalDiscr_codifferent_product C E r
  have hX := frrCanonicalUnitBasis_detIdeal C E
  -- reduce r' to r: both determinant ideals change by the same principal factor
  have hcard : Fintype.card ι = Fintype.card (Fin (originalSupportedUnitDetData
      C.toProjectiveFlatRelativeCurve E).rank) := by
    rw [← Module.finrank_eq_card_basis r', ← Module.finrank_eq_card_basis r]
  let e : Fin (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).rank ≃ ι :=
    (Fintype.equivOfCardEq hcard).symm
  let r'' := r'.reindex e.symm
  have hre (Λ : Submodule (𝓞 K) L) : detIdeal r' Λ = detIdeal r'' Λ := by
    unfold detIdeal
    congr 1
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun i => v (e i), by simp [r'', Module.Basis.det_reindex, Function.comp_def]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨fun i => v (e.symm i), by simp [r'', Module.Basis.det_reindex, Function.comp_def]⟩
  rw [hre, hre, detIdeal_basis_change r r'', detIdeal_basis_change r r'' B]
  simp only [frrCanonicalOrderDiscriminant, Units.val_mul]
  rw [← hX]
  change Submodule.span (𝓞 K) {r''.det r} * detIdeal r (frrCanonicalCodifferent C E) *
      (Submodule.span (𝓞 K) {Algebra.discr K r} * detIdeal r B * detIdeal r B) =
    Submodule.span (𝓞 K) {r''.det r} * detIdeal r B
  calc _ = Submodule.span (𝓞 K) {r''.det r} *
        (Submodule.span (𝓞 K) {Algebra.discr K r} *
          (detIdeal r B * detIdeal r (frrCanonicalCodifferent C E))) * detIdeal r B := by ring
    _ = _ := by rw [h, mul_one]

/-- log N(𝔇_{O_E}) := log N(𝔡(O_E/𝓞 K)) (absolute norm). -/
def frrCanonicalDifferentLogNorm : ℝ :=
  Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
    (frrCanonicalOrderDiscriminant C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ)

/-- log N(𝔇_{O_E}) = 2 log N(DB) + Σ_w m_w log‖σ_w disc r‖. -/
theorem frrCanonicalDifferentLogNorm_eq :
    frrCanonicalDifferentLogNorm C E =
      2 * Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖ := by
  set d := Algebra.discr K (frrCanonicalUnitBasis C E)
  have hd : d ≠ 0 := frrCanonicalUnitBasis_discr_ne_zero C E
  set DB := (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice
  have hsplit : (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
      (frrCanonicalOrderDiscriminant C E) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates (frrCanonicalSpanUnit d hd) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates DB : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    simp only [frrCanonicalOrderDiscriminant, ActualRR.fractionalCoordinates, map_mul,
      Units.val_mul, Rat.cast_mul]
    rfl
  have hw (w : InfinitePlace K) : ‖w.embedding d‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).mpr hd)
  have hB := frrCanonical_absNorm_ne_zero DB
  unfold frrCanonicalDifferentLogNorm
  rw [hsplit, frrCanonicalSpanUnit_absNorm,
    Real.log_mul (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hw w))) hB) hB,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun w _ => pow_ne_zero _ (hw w))) hB,
    Real.log_prod (fun w _ => pow_ne_zero _ (hw w))]
  simp only [Real.log_pow]
  ring

end Finite

section Horizontal
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => RR.horizontalCartier C₀ hregular hdim p hp
local instance : IsIntegral (E).D := RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
local notation "QB" w:arg => actualRRRestrictionUnitFrameNorm C₀ E (InfinitePlace.embedding w)
local notation "V" w:arg => actualRRUnitOrderedGreenFactor C₀ (InfinitePlace.embedding w) hSmooth
  (P w) (A w) (hConnected w) (primeHorizontalOrderedPoints C₀ E (InfinitePlace.embedding w))

/-- **A07, unconditional decomposition of b_E.**
b_E = −½ log N(𝔇_{O_E}) + Σ_w m_w (½ log‖σ_w disc r‖ − log Q_B(w)) − Σ_w m_w log V_w. -/
theorem frrCanonicalHorizontalConstant_eq :
    actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp =
      -(1 / 2 : ℝ) * frrCanonicalDifferentLogNorm C E +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ((1 / 2 : ℝ) * Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖ -
          Real.log (QB w)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w) := by
  have hb : actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp =
      -Real.log (FractionalIdeal.absNorm (ActualRR.fractionalCoordinates
        (originalSupportedUnitDetData C₀ E).lattice : FractionalIdeal (𝓞 K)⁰ K) : ℝ) -
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (QB w)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w) := rfl
  rw [hb, frrCanonicalDifferentLogNorm_eq]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum]
  ring

/-- **A07, archimedean input (named Prop).** The unit frame norm of H⁰(E, O_E) at w is the
covolume of the native basis r under the embeddings of L over σ_w:
Q_B(w)² = ‖σ_w(disc r)‖. -/
def FrrCanonicalUnitFrameDiscriminant : Prop :=
  ∀ w : InfinitePlace K,
    (QB w) ^ 2 = ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖

/-- **A07.** Under `FrrCanonicalUnitFrameDiscriminant`:
b_E = −½ log N(𝔇_{O_E}) − Σ_w m_w log V_w. -/
theorem frrCanonicalHorizontalConstant_eq_different
    (hQ : FrrCanonicalUnitFrameDiscriminant C hregular hdim p hp) :
    actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp =
      -(1 / 2 : ℝ) * frrCanonicalDifferentLogNorm C E -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (V w) := by
  rw [frrCanonicalHorizontalConstant_eq]
  have hz : ∀ w : InfinitePlace K, (w.mult : ℝ) *
      ((1 / 2 : ℝ) * Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖ -
        Real.log (QB w)) = 0 := by
    intro w
    rw [← hQ w, Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_eq_zero (fun w _ => hz w), add_zero]

end Horizontal
end ArithCoh.Faltings.RiemannRochConstruction
