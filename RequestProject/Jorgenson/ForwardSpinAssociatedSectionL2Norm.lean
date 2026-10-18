module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalAreaPushforward
public import RequestProject.Jorgenson.ForwardSpinAssociatedSections
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# ACTUAL sign-associated spin line: geometric fibre norm and L²-area identity

The previous sources construct:
* the true physical x/y/diagonal complex-period two-sheeted cover;
* its exact nontrivial deck involution and associated sign quotient
    (X_cover × C)/(x,v)~(x+deck,-v);
* the section ↔ original physical-cover odd-function equivalence;
* physical Euclidean-area disintegration under the genuine cover map:
    P_* μ_cover,norm = μ_base,norm,
    P_* dA_cover = 2*dA_base.

Here we construct the FIBRE HERMITIAN NORM of the actual sign
associated quotient, descended from |v|. It is well-defined
because the original sign representation is UNITARY:
   |-v|=|v|.
It is not an eta-valued prescribed metric.

For every genuine odd function f and its independently descended
associated section s_f we prove pointwise on the physical cover:
   |s_f(P(x))|² = |f(x)|².
Combined with the earlier exact pushforward measure identity,
this proves the normalized L² change-of-variables equality and
the true UNNORMALIZED factor of two.

The integrals are stated for sections whose BASE squared-norm
function is AEMeasurable. This is an ANALYTIC REGULARITY hypothesis,
not a free desired-value assumption. Deriving it for continuous or
smooth associated sections requires a genuine topological line
atlas; that is the next geometrical source frontier.

No Lean/Lake compilation, CI, or new branch.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance (priority := high) originalSpinL2NormPhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) :=
  borel _

local instance (priority := high) originalSpinL2NormPhysicalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) :=
  ⟨rfl⟩

local instance (priority := high) originalSpinL2NormBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  borel _

local instance (priority := high) originalSpinL2NormBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  ⟨rfl⟩



local instance spinSectionNormPhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) :=
  borel _

local instance spinSectionNormPhysicalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) :=
  ⟨rfl⟩

local instance spinSectionNormBaseMeasurable
    (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinGeometricBase a b hb) :=
  borel _

local instance spinSectionNormBaseBorel
    (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinGeometricBase a b hb) :=
  ⟨rfl⟩

/-- Canonical fibre norm on the ORIGINAL sign-associated quotient:
descends the usual complex absolute value along the genuine
two-element deck/sign action, with no extra normalization. -/
def originalSpinAssociatedFibreNorm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinAssociatedTotal c a b hb → ℝ :=
  Quotient.lift (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
    ‖p.2‖) (by
    intro p q hpq
    rcases hpq with hpq | hpq
    · rw [hpq]
    · rw [hpq]
      simp only [originalSpinAssociatedFlip,Prod.snd, norm_neg])

theorem originalSpinAssociatedFibreNorm_class
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) (v : ℂ) :
    originalSpinAssociatedFibreNorm c a b hb
      (originalSpinAssociatedClass c a b hb x v) = ‖v‖ :=
  rfl

theorem originalSpinAssociatedFibreNorm_nonneg
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (t : OriginalSpinAssociatedTotal c a b hb) :
    0 ≤ originalSpinAssociatedFibreNorm c a b hb t := by
  induction t using Quotient.inductionOn with
  | h p => exact norm_nonneg _

/-- Squared actual associated spin fibre norm, expressed as a
nonnegative extended real function for true Lebesgue integration. -/
def originalSpinAssociatedSectionNormSq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb)
    (y : OriginalSpinGeometricBase a b hb) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((originalSpinAssociatedFibreNorm c a b hb (s.toFun y))^2)

/-- Fundamental POINTWISE norm identity from the ORIGINAL physical
covering sign descent: no metric factor or spectral constant is
passed as a premise. -/
theorem originalSpinAssociatedSectionNormSq_pullback
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinAssociatedSectionNormSq c a b hb
      (originalSpinAssociatedSectionOfOdd c a b hb f)
      (originalCoverPhysicalToBaseHom c a b hb x) =
        ENNReal.ofReal (‖f.val x‖^2) := by
  unfold originalSpinAssociatedSectionNormSq
  rw [originalSpinAssociatedSectionOfOdd_at_cover,
    originalSpinAssociatedFibreNorm_class]

/-- A generic original geometric covering normalized-area
change-of-variables formula for ANY a.e. measurable nonnegative
function on the ORIGINAL base quotient. -/
theorem originalCoverPhysicalToBase_lintegral_normalized
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℝ≥0∞)
    (hg : AEMeasurable g (flatComplexQuotientArea a b hb.ne')) :
    (∫⁻ y, g y ∂flatComplexQuotientArea a b hb.ne') =
    (∫⁻ x, g (originalCoverPhysicalToBaseHom c a b hb x)
      ∂originalCoverPhysicalQuotientArea c a b hb) := by
  have hP := originalCoverPhysicalToBase_measurePreserving c a b hb
  have hm :=
    (lintegral_map'
      (μ := originalCoverPhysicalQuotientArea c a b hb)
      (g := originalCoverPhysicalToBaseHom c a b hb)
      (f := g)
      (by simpa only [hP.map_eq] using hg)
      hP.measurable.aemeasurable)
  simpa only [hP.map_eq] using hm

/-- MAIN normalized genuine sign-line L² norm equality.
Both sides use INDEPENDENT ORIGINAL Euclidean-period quotient
probability measures. The only extra premise is measurable norm
of the actual geometric section, not a prescribed norm identity. -/
theorem originalSpinAssociatedSection_L2_normalized
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (hMeas :
      AEMeasurable
        (originalSpinAssociatedSectionNormSq c a b hb
          (originalSpinAssociatedSectionOfOdd c a b hb f))
        (flatComplexQuotientArea a b hb.ne')) :
    (∫⁻ y,
      originalSpinAssociatedSectionNormSq c a b hb
        (originalSpinAssociatedSectionOfOdd c a b hb f) y
      ∂flatComplexQuotientArea a b hb.ne') =
    (∫⁻ x,
      ENNReal.ofReal (‖f.val x‖^2)
      ∂originalCoverPhysicalQuotientArea c a b hb) := by
  rw [originalCoverPhysicalToBase_lintegral_normalized
    c a b hb _ hMeas]
  apply lintegral_congr
  intro x
  exact originalSpinAssociatedSectionNormSq_pullback c a b hb f x

/-- With TRUE unnormalized original Euclidean metrics, the
physical covering spin L² squared norm is TWICE the associated
base spin-section norm. This factor is crucial for Quillen
normalization and comes from actual two-sheeted geometry. -/
theorem originalSpinAssociatedSection_L2_physical_factor_two
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (hMeas :
      AEMeasurable
        (originalSpinAssociatedSectionNormSq c a b hb
          (originalSpinAssociatedSectionOfOdd c a b hb f))
        (flatComplexQuotientArea a b hb.ne')) :
    (∫⁻ x, ENNReal.ofReal (‖f.val x‖^2)
      ∂originalCoverPhysicalEuclideanArea c a b hb) =
      (2 : ℝ≥0∞) *
      (∫⁻ y,
        originalSpinAssociatedSectionNormSq c a b hb
          (originalSpinAssociatedSectionOfOdd c a b hb f) y
        ∂originalSpinBaseEuclideanArea a b hb) := by
  unfold originalCoverPhysicalEuclideanArea
    originalSpinBaseEuclideanArea
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [← originalSpinAssociatedSection_L2_normalized
    c a b hb f hMeas]
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  norm_num
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
