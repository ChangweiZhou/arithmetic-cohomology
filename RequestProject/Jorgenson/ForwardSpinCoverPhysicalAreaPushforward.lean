module

public import RequestProject.Jorgenson.ForwardSpinAssociatedSections
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import RequestProject.Jorgenson.ForwardFlatTorusComplexL2
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

/-!
# Genuine index-two original covering: normalized Euclidean area disintegration

An exact TWO-SHEET covering does not automatically imply the right
Quillen L2 normalization. The original physical cover has area 2*b;
the base has area b. Earlier modules constructed both actual
Euclidean period-cell measures and their independently normalized
Haar probability coordinates.

We show the ORIGINAL covering map preserves the NORMALIZED quotient
Euclidean-area probability measures. The base-to-cover Fourier torus
map is a continuous surjective additive homomorphism with exact
two-element deck kernel; Mathlib's Haar uniqueness theorem proves
that its pushforward sends probability Haar to probability Haar.

Transporting this through the ACTUAL physical and base quotient
homeomorphisms yields an independent geometric area theorem:

     (P_phys)_* μ_cover,norm = μ_base,norm.

For the UNNORMALIZED original Euclidean areas, the correct formula
instead reads

     (P_phys)_* dA_cover = 2 * dA_base,

because the index-two cover has physical area 2*b, not b.
This factor two is essential in the actual spin section L2 norm;
it is not installed as a Quillen metric premise.

No spin section measurability or Dirac comparison is assumed in
this module. Uncompiled Lean source candidates; no Lean/Lake/CI.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal
namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalSpinAreaCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance originalSpinAreaPhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) :=
  borel _

local instance originalSpinAreaPhysicalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) :=
  ⟨rfl⟩

local instance originalSpinAreaBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  borel _

local instance originalSpinAreaBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) :=
  ⟨rfl⟩

local instance originalSpinAreaTorusHaar :
    (volume : Measure (UnitAddTorus (Fin 2))).IsAddHaarMeasure := by
  change (Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle)).IsAddHaarMeasure
  infer_instance

/-- Continuity of the actual x/y/diagonal integer period matrix on
the compact two-torus, derived from the genuine group operations. -/
theorem originalCoverToBaseTorusHom_continuous
    (c : SpinDoubleCoverKind) :
    Continuous (originalCoverToBaseTorusHom c) := by
  cases c with
  | x =>
      change Continuous (fun z : UnitAddTorus (Fin 2) => ![2 • z 0, z 1])
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  | y =>
      change Continuous (fun z : UnitAddTorus (Fin 2) => ![z 0, 2 • z 1])
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  | diagonal =>
      change Continuous (fun z : UnitAddTorus (Fin 2) => ![2 • z 0 + z 1, z 1])
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop

/-- A continuous surjective additive homomorphism of the
compact two-dimensional Haar torus preserves its probability
Haar measure. Surjectivity was proved by explicit halving,
not provided as a hypothesis. -/
theorem originalCoverToBaseTorusHom_measurePreserving
    (c : SpinDoubleCoverKind) :
    MeasurePreserving (originalCoverToBaseTorusHom c)
      (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) :=
  (originalCoverToBaseTorusHom c).measurePreserving
    (originalCoverToBaseTorusHom_continuous c)
    (originalCoverToBaseTorusHom_surjective c) rfl

/-- The ORIGINAL geometric quotient-to-quotient index-two map
is continuous (as a composite of two independently constructed
period-coordinate homeomorphisms and the actual integer matrix). -/
theorem originalCoverPhysicalToBaseHom_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalCoverPhysicalToBaseHom c a b hb) := by
  have hPhys := (originalCoverPhysicalQuotientHomeomorph c a b hb).continuous
  have hBase := (flatComplexQuotientHomeomorph a b hb.ne').symm.continuous
  exact hBase.comp
    ((originalCoverToBaseTorusHom_continuous c).comp hPhys)

/-- MAIN ORIGINAL quotient Euclidean normalized-area theorem:
the true 2:1 covering map between the independently constructed
physical complex quotient and base quotient preserves
PROBABILITY-normalized Euclidean area. -/
theorem originalCoverPhysicalToBase_measurePreserving
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurePreserving (originalCoverPhysicalToBaseHom c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb)
      (flatComplexQuotientArea a b hb.ne') := by
  let E := (originalCoverPhysicalQuotientHomeomorph c a b hb).toMeasurableEquiv
  let B := (flatComplexQuotientHomeomorph a b hb.ne').toMeasurableEquiv
  have hPhys : MeasurePreserving E
      (originalCoverPhysicalQuotientArea c a b hb)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    originalCoverPhysicalQuotient_measurePreserving c a b hb
  have hBase : MeasurePreserving B
      (flatComplexQuotientArea a b hb.ne')
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    flatComplexQuotientHomeomorph_measurePreserving a b hb.ne'
  have hBaseSymm := MeasurePreserving.symm B hBase
  have hMap := originalCoverToBaseTorusHom_measurePreserving c
  change MeasurePreserving
    (fun x => B.symm (originalCoverToBaseTorusHom c (E x)))
    (originalCoverPhysicalQuotientArea c a b hb)
    (flatComplexQuotientArea a b hb.ne')
  exact hBaseSymm.comp (hMap.comp hPhys)

/-- Physical scalar Euclidean area (NOT probability-normalized):
the period cell has actual area 2*b by its proved real Jacobian. -/
def originalCoverPhysicalEuclideanArea
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure (OriginalSpinPhysicalCover c a b hb) :=
  ENNReal.ofReal (2*b) • originalCoverPhysicalQuotientArea c a b hb

/-- Physical ORIGINAL base Euclidean area (NOT normalized):
its actual fundamental period-cell Jacobian equals b. -/
def originalSpinBaseEuclideanArea
    (a b : ℝ) (hb : 0 < b) :
    Measure (OriginalSpinGeometricBase a b hb) :=
  ENNReal.ofReal b • flatComplexQuotientArea a b hb.ne'

/-- Original geometric pushforward of TRUE unnormalized Euclidean
cover area: each original base point has two sheets, hence factor
TWO. Haar normalization has not hidden that factor. -/
theorem originalCoverPhysicalEuclideanArea_map_eq_two_base
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map (originalCoverPhysicalToBaseHom c a b hb)
      (originalCoverPhysicalEuclideanArea c a b hb) =
      (2 : ℝ≥0∞) • originalSpinBaseEuclideanArea a b hb := by
  unfold originalCoverPhysicalEuclideanArea originalSpinBaseEuclideanArea
  rw [Measure.map_smul,
    (originalCoverPhysicalToBase_measurePreserving c a b hb).map_eq]
  have htwo :
      ENNReal.ofReal (2*b) = 2 * ENNReal.ofReal b := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  rw [htwo]
  simp only [mul_smul]

end ArithCoh.Jorgenson.ForwardFlatTorus
