import FaltingsCanonicalDifferentNorm
import FaltingsRRHorizontalTraceRestrictionIntersection

/-! M13 / C02, finite part (K lane): section adjunction (S,S) + (ω,S) = 0.

A section is a horizontal prime S whose generic field L = K(S) has degree one over K
(`hsec : finrank K L = 1`). Then:
* `frrCanonicalSection_codifferent_eq`: 𝔇⁻¹ = O_S (O_S is the image of 𝓞 K);
* `frrCanonicalSection_differentLogNorm`: log N(𝔇_{O_S}) = 0 (finite part of b_S vanishes);
* `frrCanonicalSection_greenFactor`: V_w = 1 at every infinite place (one point over w);
* `frrCanonicalSection_horizontalConstant`: b_S = Σ_w m_w (½ log‖σ_w disc r‖ − log Q_B(w));
* `frrCanonicalSection_adjunction_finite`: given the existing A3 input `hA3`,
  (S,S) + ((S,ω) + δ(S)) = Σ_w m_w (2 log Q_B(w) − log‖σ_w disc r‖):
  every finite-place contribution cancels; what is left is purely archimedean;
* under `FrrCanonicalUnitFrameDiscriminant` (A07's named archimedean Prop):
  b_S = 0 and (S,S) + ((S,ω) + δ(S)) = 0 (`frrCanonicalSection_adjunction`).
  δ(S) = 0 (κ_ω = (·,ω̂)) is the R00 part of C02 and is not claimed here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped TensorProduct nonZeroDivisors BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

section GreenFactor
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable [IsIntegral C.X]
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

omit [IsIntegral C.X] in
/-- The ordered Green factor of at most one point is 1. -/
theorem frrCanonicalGreenFactor_of_length_le_one
    (l : List (ComplexRationalPoint C σ)) (hl : l.length ≤ 1) :
    actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected l = 1 := by
  match l, hl with
  | [], _ => rfl
  | [q], _ => simp
end GreenFactor

/-- A commutative ℂ-algebra of dimension one has at most one maximal ideal. -/
theorem frrCanonical_maximalSpectrum_subsingleton (R : Type*) [CommRing R] [Algebra ℂ R]
    (h : Module.finrank ℂ R = 1) : Subsingleton (MaximalSpectrum R) := by
  haveI : Nontrivial R := Module.nontrivial_of_finrank_eq_succ h
  have hall := (finrank_eq_one_iff_of_nonzero' (1 : R) one_ne_zero).mp h
  have hbot (m : MaximalSpectrum R) : m.asIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := hall x
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply m.isMaximal.ne_top
      rw [Ideal.eq_top_iff_one]
      have := m.asIdeal.smul_mem (algebraMap ℂ R c⁻¹) hx
      rwa [smul_eq_mul, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
        map_one, one_mul] at this
  constructor
  intro m m'
  exact MaximalSpectrum.ext ((hbot m).trans (hbot m').symm)

section Finite
attribute [local instance] actualBasicSectionsCoordinateAlgebra localTraceCoordinateFinite
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local notation "L" => primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalSectionField : Field L :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalSectionFinite : FiniteDimensional K L :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance frrCanonicalSectionSeparable : Algebra.IsSeparable K L :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- In degree one, every element of O_S comes from 𝓞 K. -/
theorem frrCanonicalSection_order_mem (hsec : Module.finrank K L = 1) (y : L)
    (hy : y ∈ actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) L a = y := by
  obtain ⟨k, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp hsec y
  rw [← Algebra.algebraMap_eq_smul_one]
  letI := actualHorizontalTraceOrder_finite C.toProjectiveFlatRelativeCurve E
  have hint : IsIntegral (𝓞 K) (⟨_, hy⟩ :
      actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E) :=
    Algebra.IsIntegral.isIntegral _
  have hint' : IsIntegral (𝓞 K) (algebraMap K L k) := by
    have h0 : IsIntegral (𝓞 K) (k • (1 : L)) :=
      hint.map (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).val
    rwa [Algebra.smul_def, mul_one] at h0
  have hk : IsIntegral (𝓞 K) k :=
    (isIntegral_algHom_iff ((Algebra.ofId K L).restrictScalars (𝓞 K))
      (algebraMap K L).injective).mp hint'
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply (𝓞 K) K L, ha]⟩

/-- In degree one, the codifferent of O_S is O_S. -/
theorem frrCanonicalSection_codifferent_eq (hsec : Module.finrank K L = 1) :
    frrCanonicalCodifferent C E =
      (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule := by
  have htr (a : 𝓞 K) : Algebra.trace K L (algebraMap (𝓞 K) L a) = algebraMap (𝓞 K) K a := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L, Algebra.trace_algebraMap, hsec, one_smul]
  ext x
  rw [frrCanonical_mem_codifferent_iff]
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).mp hsec x
    obtain ⟨a, ha⟩ := hx 1 (Subalgebra.one_mem _)
    rw [mul_one, ← Algebra.algebraMap_eq_smul_one, Algebra.trace_algebraMap, hsec,
      one_smul] at ha
    rw [← Algebra.algebraMap_eq_smul_one, ← ha, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · intro hx m hm
    obtain ⟨a, rfl⟩ := frrCanonicalSection_order_mem C E hsec x hx
    obtain ⟨b, rfl⟩ := frrCanonicalSection_order_mem C E hsec m hm
    rw [← map_mul, htr]
    exact ⟨a * b, rfl⟩

/-- **C02, finite part of b_S.** For a section, 𝔡(O_S/𝓞 K) = 1 and log N(𝔇_{O_S}) = 0. -/
theorem frrCanonicalSection_orderDiscriminant (hsec : Module.finrank K L = 1) :
    frrCanonicalOrderDiscriminant C E = 1 := by
  have h := frrCanonicalOrderDiscriminant_index C E (frrCanonicalUnitBasis C E)
  rw [frrCanonicalSection_codifferent_eq C E hsec, frrCanonicalUnitBasis_detIdeal] at h
  apply Units.ext
  have h' : ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
      Submodule (𝓞 K) K) * (frrCanonicalOrderDiscriminant C E : Submodule (𝓞 K) K) =
      ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).lattice :
        Submodule (𝓞 K) K) * 1 := by rw [h, mul_one]
  have := congrArg (fun X => (((originalSupportedUnitDetData
    C.toProjectiveFlatRelativeCurve E).lattice⁻¹ : (Submodule (𝓞 K) K)ˣ) : Submodule (𝓞 K) K) * X) h'
  simpa only [← mul_assoc, Units.inv_mul, one_mul, Units.val_one] using this

theorem frrCanonicalSection_differentLogNorm (hsec : Module.finrank K L = 1) :
    frrCanonicalDifferentLogNorm C E = 0 := by
  unfold frrCanonicalDifferentLogNorm
  rw [frrCanonicalSection_orderDiscriminant C E hsec]
  simp [ActualRR.fractionalCoordinates]

/-- For a section, E has exactly one complex point over each σ. -/
theorem frrCanonicalSection_orderedPoints_length (hsec : Module.finrank K L = 1) (σ : K →+* ℂ) :
    (primeHorizontalOrderedPoints C.toProjectiveFlatRelativeCurve E σ).length ≤ 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
  have hR : Module.finrank ℂ (ℂ ⊗[K] L) = 1 := by
    rw [Module.finrank_baseChange, hsec]
  haveI := frrCanonical_maximalSpectrum_subsingleton (ℂ ⊗[K] L) hR
  unfold primeHorizontalOrderedPoints
  simp only [List.length_ofFn]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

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
local notation "I" => actualRRIntersection C₀ hregular hdim hSmooth P A hConnected
local notation "S" => finitePrime (RR.Prime C₀) (InfinitePlace K) p

/-- **C02, b_S.** For a section the finite part −½ log N(𝔇) and the Green term vanish:
b_S = Σ_w m_w (½ log‖σ_w disc r‖ − log Q_B(w)). -/
theorem frrCanonicalSection_horizontalConstant
    (hsec : letI := primeHorizontalGenericField_field C₀ E
      Module.finrank K (primeHorizontalGenericField C₀ E) = 1) :
    actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ((1 / 2 : ℝ) * Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖ -
          Real.log (QB w)) := by
  rw [frrCanonicalHorizontalConstant_eq, frrCanonicalSection_differentLogNorm C E hsec]
  have hV (w : InfinitePlace K) :
      actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C₀ E w.embedding) = 1 :=
    frrCanonicalGreenFactor_of_length_le_one C₀ w.embedding hSmooth (P w) (A w) (hConnected w) _
      (frrCanonicalSection_orderedPoints_length C E hsec w.embedding)
  simp only [hV, Real.log_one, mul_zero, Finset.sum_const_zero, sub_zero]
  ring

/-- **C02, finite part.** For a section S, with the existing A3 input `hA3`, every finite-place
term cancels: (S,S) + ((S,ω) + δ(S)) = Σ_w m_w (2 log Q_B(w) − log‖σ_w disc r‖). -/
theorem frrCanonicalSection_adjunction_finite
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (hsec : letI := primeHorizontalGenericField_field C₀ E
      Module.finrank K (primeHorizontalGenericField C₀ E) = 1)
    (hA3 : ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp) :
    (I).pair S S + ((I).pair S omega_rel +
      actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (2 * Real.log (QB w) -
          Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖) := by
  have h := actualRRHorizontalConstant_trace_intersection C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp hA3
  rw [frrCanonicalSection_horizontalConstant C hregular hdim hSmooth P A hConnected p hp hsec] at h
  have hs : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (2 * Real.log (QB w) -
          Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖) =
      -(2 * ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ((1 / 2 : ℝ) * Real.log ‖w.embedding (Algebra.discr K (frrCanonicalUnitBasis C E))‖ -
          Real.log (QB w))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hs]
  linarith only [h]

/-- **C02 (finite part), with A07's archimedean Prop.** b_S = 0. -/
theorem frrCanonicalSection_horizontalConstant_eq_zero
    (hsec : letI := primeHorizontalGenericField_field C₀ E
      Module.finrank K (primeHorizontalGenericField C₀ E) = 1)
    (hQ : FrrCanonicalUnitFrameDiscriminant C hregular hdim p hp) :
    actualRRHorizontalConstant C₀ hregular hdim hSmooth P A hConnected p hp = 0 := by
  rw [frrCanonicalHorizontalConstant_eq_different C hregular hdim hSmooth P A hConnected p hp hQ,
    frrCanonicalSection_differentLogNorm C E hsec]
  have hV (w : InfinitePlace K) :
      actualRRUnitOrderedGreenFactor C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
        (primeHorizontalOrderedPoints C₀ E w.embedding) = 1 :=
    frrCanonicalGreenFactor_of_length_le_one C₀ w.embedding hSmooth (P w) (A w) (hConnected w) _
      (frrCanonicalSection_orderedPoints_length C E hsec w.embedding)
  simp only [hV, Real.log_one, mul_zero, Finset.sum_const_zero, sub_zero]

/-- **C02 (finite part), with A07's archimedean Prop.** (S,S) + ((S,ω) + δ(S)) = 0. -/
theorem frrCanonicalSection_adjunction
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (hsec : letI := primeHorizontalGenericField_field C₀ E
      Module.finrank K (primeHorizontalGenericField C₀ E) = 1)
    (hQ : FrrCanonicalUnitFrameDiscriminant C hregular hdim p hp)
    (hA3 : ActualRRTraceAdjunctionIdentity C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp) :
    (I).pair S S + ((I).pair S omega_rel +
      actualRRTraceAdjunctionDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p hp) =
      0 := by
  have h := actualRRHorizontalConstant_trace_intersection C hregular hdim hSmooth P A hConnected
    omega_rel eOmega p hp hA3
  rw [frrCanonicalSection_horizontalConstant_eq_zero C hregular hdim hSmooth P A hConnected p hp
    hsec hQ] at h
  linarith only [h]

end Horizontal
end ArithCoh.Faltings.RiemannRochConstruction
