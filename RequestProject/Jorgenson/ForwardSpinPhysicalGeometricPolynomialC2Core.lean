module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultL2Core
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothPolynomial
public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2Inverse
public import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.FinCases

/-! Original physical Fourier polynomials with constructed geometric C² data. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPhysicalPolyCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance originalPhysicalPolyCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance originalPhysicalPolyMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalPhysicalPolyBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalPhysicalPolyCompact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace

local instance originalPhysicalPolyProbability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinPhysicalQuotientArea_probability c a b hb

/-- Continuous actual ORIGINAL physical-cover representative of
a genuine continuous Fourier-torus function. This is composition
with the independently proved physical covering quotient chart,
not a manufactured spectral element. -/
noncomputable def originalSpinPhysicalFromTorusContinuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : C(UnitAddTorus (Fin 2),ℂ)) :
    C(OriginalSpinPhysicalCover c a b hb,ℂ) :=
  g.comp ⟨originalCoverPhysicalQuotientHomeomorph c a b hb,
    (originalCoverPhysicalQuotientHomeomorph c a b hb).continuous⟩

/-- The original physical Fourier-coordinate map and its inverse
really cancel on genuine CONTINUOUS functions. -/
theorem originalSpinPhysicalToTorus_fromTorus
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : C(UnitAddTorus (Fin 2),ℂ)) :
    originalSpinPhysicalToTorusContinuous c a b hb
      (originalSpinPhysicalFromTorusContinuous c a b hb g) = g := by
  ext z
  change g ((originalCoverPhysicalQuotientHomeomorph c a b hb)
    ((originalCoverPhysicalQuotientHomeomorph c a b hb).symm z)) = g z
  rw [Homeomorph.apply_symm_apply]

/-- The genuine original physical-to-reduced homothety sends
the actual continuous pullback of a trigonometric Fourier
function to its previously constructed reduced complex-quotient
function, with no Fourier or metric theorem as a premise. -/
theorem originalSpinPhysicalReduced_fromTorus
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : C(UnitAddTorus (Fin 2),ℂ)) :
    originalSpinPhysicalReducedContinuous c a b hb
      (originalSpinPhysicalFromTorusContinuous c a b hb g) =
      flatTorusContinuousToComplex
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' g := by
  ext z
  let P := originalCoverPhysicalQuotientHomeomorph c a b hb
  let R := flatComplexQuotientHomeomorph
    (ForwardElliptic.originalCoverReducedA c a)
    (ForwardElliptic.originalCoverReducedB c b)
    (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  change g (P
    ((originalCoverPhysicalToReducedHomeomorph c a b hb).symm z)) =
    g (R z)
  change g (P (P.symm (R z))) = g (R z)
  rw [P.apply_symm_apply]

/-- Every actual finite ORIGINAL physical-cover Fourier polynomial
has genuine C² derivatives constructed by pulling back the
independently proved real torus polynomial HasDerivAt data. -/
noncomputable def originalSpinPhysicalPolynomialC2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : Finset FlatTorusFrequency)
    (weights : FlatTorusFrequency → ℂ) :
    OriginalSpinPhysicalC2Data c a b hb where
  f := originalSpinPhysicalFromTorusContinuous c a b hb
    (flatTorusPolynomial s weights)
  derivatives := by
    rw [originalSpinPhysicalReduced_fromTorus]
    exact (flatTorusPolynomialC2 s weights).toComplex
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'

/-- Its genuine Euclidean physical-cover L² class is EXACTLY
the finite linear combination of ORIGINAL physical covering
Hilbert Fourier basis vectors. This equality is deduced from
the real geometric quotient map and the old polynomial toLp
theorem, not installed as a source graph condition. -/
theorem originalSpinPhysicalPolynomialC2_toLp
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : Finset FlatTorusFrequency)
    (weights : FlatTorusFrequency → ℂ) :
    ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (originalSpinPhysicalPolynomialC2 c a b hb s weights).f =
        ∑ k ∈ s, weights k •
          originalCoverPhysicalFourierBasis c a b hb k := by
  let U := originalCoverPhysicalL2Equiv c a b hb
  have h :=
    originalSpinPhysicalL2Equiv_continuous c a b hb
      (originalSpinPhysicalPolynomialC2 c a b hb s weights).f
  have ht :
      originalSpinPhysicalToTorusContinuous c a b hb
        (originalSpinPhysicalPolynomialC2 c a b hb s weights).f =
      flatTorusPolynomial s weights := by
    exact originalSpinPhysicalToTorus_fromTorus c a b hb
      (flatTorusPolynomial s weights)
  rw [ht,flatTorusPolynomial_L2] at h
  rw [← h]
  simp only [map_sum,map_smul,originalCoverPhysicalFourierBasis_apply]

/-- Every SINGLE genuine physical-cover Fourier basis vector
has its OWN original physical complex-quotient C² geometric
function, constructed from a literal one-mode trigonometric
polynomial rather than specified as an L² eigenvector. -/
noncomputable def originalSpinPhysicalFourierC2Mode
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) : OriginalSpinPhysicalC2Data c a b hb :=
  originalSpinPhysicalPolynomialC2 c a b hb {k} (fun _ => 1)

/-- The original physical-cover C² SINGLE Fourier mode's
continuous function is precisely the old physical complete
Hilbert Fourier basis vector in genuine Euclidean-area L². -/
theorem originalSpinPhysicalFourierC2Mode_toLp
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (originalSpinPhysicalFourierC2Mode c a b hb k).f =
        originalCoverPhysicalFourierBasis c a b hb k := by
  change ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (originalSpinPhysicalPolynomialC2 c a b hb {k}
        (fun _ => 1)).f =
    originalCoverPhysicalFourierBasis c a b hb k
  rw [originalSpinPhysicalPolynomialC2_toLp]
  simp

end ArithCoh.Jorgenson.ForwardFlatTorus
