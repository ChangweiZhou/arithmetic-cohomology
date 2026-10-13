module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2Dolbeault
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothGraph
public import RequestProject.Jorgenson.ForwardFlatTorusFourierDerivatives
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# ORIGINAL physical-cover C² geometric dbar has the SAME genuine first-order Fourier multiplier

Earlier iterations produced two INDEPENDENT objects:

(1) The geometric original physical-cover complex quotient X_c
    with actual C² functions, ordinary real derivatives on the
    independently constructed physical covering plane, and the
    literal first-order metric Wirtinger dbar (new J09d3b
    source preceding this file).

(2) The true original physical-cover L² Hilbert Fourier basis
    with the closed spectral dbar multiplier
    sigma_phys,c(k)=sigma_dbar(tau_reduced,c;k)/L_c.

It is NOT mathematically legitimate to identify (1) with (2)
merely by the name "Dolbeault". This source supplies the
missing FIRST-ORDER Fourier coefficient equation for ALL
original physical-cover geometric C² data, using Mathlib's
actual periodic integration-by-parts/Fourier derivative
theorems (already proved in ForwardFlatTorusFourierDerivatives).

It proves that the continuous geometric dbar, transported
through the PROVED actual physical-to-reduced homeomorphism,
has Fourier coefficients

  coeff_k(dbar_geom f) = sigma_phys,c(k)*coeff_k(f).

The complex Fourier multiplier comes out of the REAL
HasDerivAt hypotheses on C² data, not from a desired
spectral graph assertion. This is the key finite/analytic
boundary needed to embed the genuine geometric dbar graph
into the closed physical first-order Fourier graph.

Still OPEN: prove the actual L² map from original physical
continuous quotient functions to the independently constructed
physical Hilbert basis respects these coefficients, prove
a physical C²/Fourier core closure equality on the
deck-odd subspace, and construct the HILBERT ADJOINT and
canonical Quillen normalization. These are NOT asserted here.

No Lean/Lake/tests/CI/Actions or new branch.
UNCOMPILED PROOF SOURCE CANDIDATES.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance actualC2DolbeaultCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The literal geometric physical dbar derivative on the
REDUCED complex quotient, before composing back to the
original physical quotient by the proved period homothety. -/
noncomputable def OriginalSpinPhysicalC2Data.reducedDolbeault
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb) :
    C(ℂ ⧸ flatComplexPeriodLattice
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne',ℂ) :=
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let L : ℂ := originalCoverPhysicalLength c
  (1/(2*L) : ℂ) •
    ((1-Complex.I*((A/B : ℝ) : ℂ)) • D.derivatives.dx +
      (Complex.I/(B : ℂ)) • D.derivatives.dy)

/-- Actual original physical dbar matches its independent
reduced-lattice geometric first derivatives at EVERY
point under the previously constructed true complex
quotient homothety (no Fourier mode premise). -/
theorem OriginalSpinPhysicalC2Data.reducedDolbeault_of_physical
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb) :
    originalSpinPhysicalReducedContinuous c a b hb D.dolbeault =
      D.reducedDolbeault := by
  ext z
  unfold originalSpinPhysicalReducedContinuous
    OriginalSpinPhysicalC2Data.dolbeault
    OriginalSpinPhysicalC2Data.reducedDolbeault
  simp only [ContinuousMap.comp_apply,
    ContinuousMap.smul_apply,ContinuousMap.add_apply,
    (originalCoverPhysicalToReducedHomeomorph c a b hb).
      apply_symm_apply]

private theorem originalTorusCoeff_smul
    (v : ℂ) (f : C(UnitAddTorus (Fin 2),ℂ))
    (k : FlatTorusFrequency) :
    UnitAddTorus.mFourierCoeff (v • f) k =
      v*UnitAddTorus.mFourierCoeff f k := by
  rw [flatTorus_fourierCoeff_eq_inner,
    flatTorus_fourierCoeff_eq_inner]
  simp only [map_smul,inner_smul_right]

private theorem originalTorusCoeff_add
    (f g : C(UnitAddTorus (Fin 2),ℂ))
    (k : FlatTorusFrequency) :
    UnitAddTorus.mFourierCoeff (f+g) k =
      UnitAddTorus.mFourierCoeff f k+
        UnitAddTorus.mFourierCoeff g k := by
  rw [flatTorus_fourierCoeff_eq_inner,
    flatTorus_fourierCoeff_eq_inner,
    flatTorus_fourierCoeff_eq_inner]
  simp only [map_add,inner_add_right]

/-- Actual FIRST-ORDER geometric dbar Fourier coefficient
identity on the real torus parametrizing the original
complex-period physical cover. Both derivative coefficients
are obtained from the existing genuine Fourier
integration-by-parts theorems, not inserted into the C²
data as an assumed spectral multiplier. -/
theorem originalSpinPhysicalGeometricC2Dolbeault_fourierCoeff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D : OriginalSpinPhysicalC2Data c a b hb)
    (k : FlatTorusFrequency) :
    UnitAddTorus.mFourierCoeff
      (flatComplexContinuousToTorus
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
        (originalSpinPhysicalReducedContinuous
          c a b hb D.dolbeault)) k =
      originalCoverPhysicalDolbeaultSymbol c a b k *
        UnitAddTorus.mFourierCoeff
          (flatComplexContinuousToTorus
            (ForwardElliptic.originalCoverReducedA c a)
            (ForwardElliptic.originalCoverReducedB c b)
            (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
            (originalSpinPhysicalReducedContinuous
              c a b hb D.f)) k := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let L : ℂ := originalCoverPhysicalLength c
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  have hb0 : B ≠ 0 := hB
  have hL : L ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (originalCoverPhysicalLength_pos c).ne'
  let E := D.derivatives.toTorus
  let F := flatComplexContinuousToTorus A B hB
    (originalSpinPhysicalReducedContinuous c a b hb D.f)
  have hCoeffX :=
    flatTorus_fourierCoeff_partial0 F E.dx E.has_dx k
  have hCoeffY :=
    flatTorus_fourierCoeff_partial1 F E.dy E.has_dy k
  rw [D.reducedDolbeault_of_physical]
  have hValue :
      flatComplexContinuousToTorus A B hB D.reducedDolbeault =
        (1/(2*L) : ℂ) •
          ((1-Complex.I*((A/B : ℝ) : ℂ)) • E.dx +
            (Complex.I/(B : ℂ)) • E.dy) := by
    ext z
    rfl
  rw [hValue]
  simp only [originalTorusCoeff_smul,originalTorusCoeff_add]
  rw [hCoeffX,hCoeffY]
  change
    (1/(2*L) : ℂ) *
      ((1-Complex.I*((A/B : ℝ) : ℂ)) *
        (2*(Real.pi:ℂ)*Complex.I*(k 0:ℂ)) *
          UnitAddTorus.mFourierCoeff F k +
       (Complex.I/(B:ℂ)) *
        (2*(Real.pi:ℂ)*Complex.I*(k 1:ℂ)) *
          UnitAddTorus.mFourierCoeff F k) =
    originalCoverPhysicalDolbeaultSymbol c a b k *
      UnitAddTorus.mFourierCoeff F k
  unfold originalCoverPhysicalDolbeaultSymbol
    originalFlatDolbeaultSymbol
  push_cast
  field_simp [hb0,hL]
  simp only [Complex.I_sq]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
