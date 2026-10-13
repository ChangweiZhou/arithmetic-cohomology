module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricDolbeaultL2
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothPolynomial
public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2Inverse
public import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.FinCases

/-!
# J09d3b2: actual original physical-cover trigonometric polynomials are genuine C² functions

The independently constructed x/y/diagonal physical complex quotient
X_c and its literal normalized Euclidean period-area L² are now
attached to the geometric Wirtinger C² derivative graph.

To identify the geometric graph closure with the closed Fourier
operator it is NOT enough to know each geometric C² pair satisfies
the spectral coefficient equation. The reverse inclusion requires
the actual PHYSICAL Fourier basis modes to lie in that genuine
differential core, with their differentiated outputs.

This source constructs those modes and EVERY finite trigonometric
polynomial on the physical quotient as continuous complex functions,
using the already proved physical quotient-to-Fourier torus
homeomorphism, then transfers the independently constructed real
periodic C² derivative data through the TRUE complex homothety
[z]_physical -> [z/L_c]_reduced.

The actual geometric function with a prescribed finite coefficient
list is NOT defined by the closed Fourier graph. Its derivative
data are constructed from the earlier literal HasDerivAt proof
`flatTorusPolynomialC2`, valid at every real torus point.

The source identifies the original normalized Euclidean physical
L² function with the finite sum of original genuine physical
Hilbert basis vectors. Singleton modes then give a bona fide
original-quotient C² representative of EACH Fourier basis vector.

The next file uses the previously derived real-derivative Fourier
graph inclusion and Hilbert graph uniqueness to compute those
modes' true geometric dbar outputs, including the deck-odd
sector, and establishes the graph core.

No Lean/Lake/tests/CI/Actions or new branch.
All proofs are UNCOMPILED source candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPhysicalPolyCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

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
  simp only [originalCoverPhysicalToReducedHomeomorph,
    Homeomorph.symm_trans,Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]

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
