module

public import RequestProject.Archimedean.ComplexFibreComplementaryHolomorphicSections
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-!
# Actual holomorphic one-forms from the canonical unit section

The complementary-section carrier has an inverse line-frame multiplier.
Multiplication by the coefficient of the genuine pulled-back unit cancels
that multiplier. The result is the ordinary holomorphic differential
Jacobian law on the original coordinate charts. The inverse divides by
that same actual, proved nonvanishing coefficient.

No area, line metric, differential comparison, or correction function is
an input. This is an analytic one-form construction; identification with
the algebraic adjunction line is a separate theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance unitCorrectedFormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Holomorphic differential coefficients on the actual full atlas, with
the actual coordinate derivative and the original zero-extension convention. -/
def complexFibreUnitCorrectedHolomorphicOneFormSubmodule :
    Submodule ℂ (I → ℂ → ℂ) where
  carrier := {ω |
    (∀ i, AnalyticOnNhd ℂ (ω i) (φ i).target) ∧
    (∀ i j z, z ∈ ((φ i).symm.trans (φ j)).source →
      ω i z = ω j (((φ i).symm.trans (φ j)) z) *
        deriv ((φ i).symm.trans (φ j)) z) ∧
    (∀ i z, z ∉ (φ i).target → ω i z = 0)}
  zero_mem' := by
    refine ⟨fun _ => analyticOnNhd_const, ?_, ?_⟩
    · intro i j z hz
      simp only [Pi.zero_apply, zero_mul]
    · intro i z hz
      rfl
  add_mem' := by
    intro ω ψ hω hψ
    refine ⟨fun i => (hω.1 i).add (hψ.1 i), ?_, ?_⟩
    · intro i j z hz
      change ω i z + ψ i z = _
      rw [hω.2.1 i j z hz, hψ.2.1 i j z hz]
      exact (add_mul _ _ _).symm
    · intro i z hz
      change ω i z + ψ i z = 0
      rw [hω.2.2 i z hz, hψ.2.2 i z hz, zero_add]
  smul_mem' := by
    intro c ω hω
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change AnalyticOnNhd ℂ (fun z => c * ω i z) _
      exact analyticOnNhd_const.mul (hω.1 i)
    · intro i j z hz
      change c * ω i z = _
      rw [hω.2.1 i j z hz]
      exact (mul_assoc _ _ _).symm
    · intro i z hz
      change c * ω i z = 0
      rw [hω.2.2 i z hz, mul_zero]

abbrev ComplexFibreUnitCorrectedHolomorphicOneForms :=
  ↥(complexFibreUnitCorrectedHolomorphicOneFormSubmodule C σ hSmooth)

/-- The genuine global unit corrects the complementary coefficients. -/
def complexFibreComplementaryUnitCorrection :
    ComplexFibreComplementaryHolomorphicSections C σ hSmooth O →ₗ[ℂ]
      ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth where
  toFun t := ⟨fun i z => u i z * t.val i z, by
    refine ⟨fun i =>
      (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).mul
        (t.property.1 i), ?_, ?_⟩
    · intro i j z hz
      dsimp only
      rw [complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz,
        t.property.2.1 i j z hz]
      have hg := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O i j z hz
      field_simp [hg]
      <;> ring
    · intro i z hz
      dsimp only
      rw [t.property.2.2 i z hz, mul_zero]⟩
  map_add' t s := by
    apply Subtype.ext
    funext i z
    exact mul_add _ _ _
  map_smul' c t := by
    apply Subtype.ext
    funext i z
    change u i z * (c * t.val i z) = c * (u i z * t.val i z)
    ring

@[simp] theorem complexFibreComplementaryUnitCorrection_apply
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (i : I) (z : ℂ) :
    (complexFibreComplementaryUnitCorrection C σ hSmooth t).val i z =
      u i z * t.val i z := rfl

/-- Division by the same actual unit gives the inverse map. -/
def complexFibreUnitCorrectionInverse :
    ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ]
      ComplexFibreComplementaryHolomorphicSections C σ hSmooth O where
  toFun ω := ⟨fun i z => ω.val i z / u i z, by
    refine ⟨?_, ?_, ?_⟩
    · intro i z hz
      simpa only [div_eq_mul_inv] using
        (ω.property.1 i z hz).mul
          ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i z hz).inv
            (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz))
    · intro i j z hz
      dsimp only
      rw [ω.property.2.1 i j z hz,
        complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · intro i z hz
      dsimp only
      rw [ω.property.2.2 i z hz, zero_div]⟩
  map_add' ω ψ := by
    apply Subtype.ext
    funext i z
    exact add_div _ _ _
  map_smul' c ω := by
    apply Subtype.ext
    funext i z
    change (c * ω.val i z) / u i z = c * (ω.val i z / u i z)
    exact mul_div_assoc _ _ _

@[simp] theorem complexFibreUnitCorrectionInverse_apply
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (i : I) (z : ℂ) :
    (complexFibreUnitCorrectionInverse C σ hSmooth ω).val i z =
      ω.val i z / u i z := rfl

/-- The corrected analytic carrier is canonically linearly equivalent to
the already constructed actual complementary-section carrier. -/
def complexFibreComplementaryUnitCorrectionEquiv :
    ComplexFibreComplementaryHolomorphicSections C σ hSmooth O ≃ₗ[ℂ]
      ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth :=
  LinearEquiv.ofLinear
    (complexFibreComplementaryUnitCorrection C σ hSmooth)
    (complexFibreUnitCorrectionInverse C σ hSmooth)
    (by
      ext ω i z
      change u i z * (ω.val i z / u i z) = ω.val i z
      by_cases hz : z ∈ (φ i).target
      · exact mul_div_cancel₀ _ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz)
      · rw [ω.property.2.2 i z hz, zero_div, mul_zero])
    (by
      ext t i z
      change (u i z * t.val i z) / u i z = t.val i z
      by_cases hz : z ∈ (φ i).target
      · exact mul_div_cancel_left₀ _ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz)
      · rw [t.property.2.2 i z hz, mul_zero, zero_div])

@[simp] theorem complexFibreComplementaryUnitCorrectionEquiv_apply
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (i : I) (z : ℂ) :
    (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth t).val i z =
      u i z * t.val i z := rfl

@[simp] theorem complexFibreComplementaryUnitCorrectionEquiv_symm_apply
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (i : I) (z : ℂ) :
    ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω).val i z =
      ω.val i z / u i z := rfl

/-- The canonical dual-metric density is literally the ordinary differential
density. This is algebraic cancellation, with no area normalization input. -/
theorem complexFibreComplementaryUnitCorrection_normSq
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (i : I) (z : ℂ) :
    Complex.normSq ((complexFibreComplementaryUnitCorrection C σ hSmooth t).val i z) =
      ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z)⁻¹ *
        Complex.normSq (t.val i z) := by
  simp only [complexFibreComplementaryUnitCorrection_apply, Complex.normSq_mul,
    complexFibreCanonicalUnitMetric, complexFibreCanonicalUnitWeight, inv_inv]

end ArithCoh.Archimedean
