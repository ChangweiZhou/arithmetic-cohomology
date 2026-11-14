module

public import RequestProject.Jorgenson.ForwardSpinPhysicalCoverCarrier

public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalHomothety
public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultSymbolCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! Actual physical
continuous C² data and literal first-order coefficient differential. -/

@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Original PHYSICAL covering complex-plane point in
literal real primitive-period coordinates (u,v). -/
def originalSpinPhysicalCoverPoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (u v : ℝ) :
    OriginalSpinPhysicalCover c a b hb :=
  QuotientAddGroup.mk
    ((originalCoverPhysicalLength c : ℂ) *
      flatPeriodCoordinate
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b) (u,v))

/-- The original physical-to-reduced HOMOTHEty sends
a true physical point in real primitive coordinates
to the independently constructed reduced complex-cover
point with EXACTLY the same real primitive coordinates. -/
theorem originalSpinPhysicalCoverPoint_reduced
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (u v : ℝ) :
    originalCoverPhysicalToReducedHomeomorph c a b hb
      (originalSpinPhysicalCoverPoint c a b hb u v) =
    flatComplexCoverPoint
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
      u v := by
  rw [originalSpinPhysicalCoverPoint,
    originalCoverPhysicalToReducedHomeomorph_mk]
  have hL : (originalCoverPhysicalLength c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (originalCoverPhysicalLength_pos c).ne'
  rw [mul_div_cancel_left₀ _ hL] <;> rfl

/-- Pullback of an actual physical-cover continuous function
along the PROVED original homothety from the reduced
complex-period quotient. It is not a Fourier model. -/
noncomputable def originalSpinPhysicalReducedContinuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    C(ℂ ⧸ flatComplexPeriodLattice
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne',ℂ) :=
  f.comp
    ⟨(originalCoverPhysicalToReducedHomeomorph c a b hb).symm,
      (originalCoverPhysicalToReducedHomeomorph c a b hb).symm.continuous⟩

/-- Original physical continuous functions have EXACTLY the
same primitive-coordinate pullback as the reduced
homothety representation, proved at literal plane points. -/
theorem originalSpinPhysicalReducedContinuous_cover
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : C(OriginalSpinPhysicalCover c a b hb,ℂ))
    (u v : ℝ) :
    originalSpinPhysicalReducedContinuous c a b hb f
      (flatComplexCoverPoint
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
        u v) =
      f (originalSpinPhysicalCoverPoint c a b hb u v) := by
  let E := originalCoverPhysicalToReducedHomeomorph c a b hb
  change f (E.symm
    (flatComplexCoverPoint _ _ _ u v)) = _
  rw [← originalSpinPhysicalCoverPoint_reduced c a b hb u v,
    E.symm_apply_apply]

/-- Genuine geometric physical-cover C² differentiability
data: continuous physical function and actual derivatives
on the reduced geometric quotient, linked by the proved
physical-plane homothety. No desired spectral value is
part of this data. -/
structure OriginalSpinPhysicalC2Data
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) where
  f : C(OriginalSpinPhysicalCover c a b hb,ℂ)
  derivatives :
    FlatComplexC2Derivatives
      (ForwardElliptic.originalCoverReducedA c a)
      (ForwardElliptic.originalCoverReducedB c b)
      (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
      (originalSpinPhysicalReducedContinuous c a b hb f)

/-- The ACTUAL ORIGINAL geometric first-order Wirtinger
differential on physical-cover C² data. This is a
continuous function on the TRUE physical quotient,
not a Fourier basis multiplier. -/
noncomputable def OriginalSpinPhysicalC2Data.dolbeault
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb) :
    C(OriginalSpinPhysicalCover c a b hb,ℂ) :=
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let L : ℂ := (originalCoverPhysicalLength c : ℂ)
  (((1/(2*L) : ℂ) •
    ((1-Complex.I*((A/B : ℝ) : ℂ)) • D.derivatives.dx +
      (Complex.I / (B : ℂ)) • D.derivatives.dy))).comp
    ⟨originalCoverPhysicalToReducedHomeomorph c a b hb,
      (originalCoverPhysicalToReducedHomeomorph c a b hb).continuous⟩

/-- A TRUE physical-cover C² derivative is the differentiated
original reduced cover function along its literal
complex-plane primitive directions. -/
theorem OriginalSpinPhysicalC2Data.deriv_x_cover
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb)
    (u v : ℝ) :
    deriv (fun r : ℝ =>
      D.f (originalSpinPhysicalCoverPoint c a b hb r v)) u =
    D.derivatives.dx
      (flatComplexCoverPoint
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
        u v) := by
  have hfun :
      (fun r : ℝ =>
        D.f (originalSpinPhysicalCoverPoint c a b hb r v)) =
      (fun r : ℝ =>
        originalSpinPhysicalReducedContinuous c a b hb D.f
          (flatComplexCoverPoint _ _ _ r v)) := by
    funext r
    exact (originalSpinPhysicalReducedContinuous_cover
      c a b hb D.f r v).symm
  rw [hfun]
  exact (D.derivatives.has_dx v u).deriv

theorem OriginalSpinPhysicalC2Data.deriv_y_cover
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb)
    (u v : ℝ) :
    deriv (fun r : ℝ =>
      D.f (originalSpinPhysicalCoverPoint c a b hb u r)) v =
    D.derivatives.dy
      (flatComplexCoverPoint
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
        u v) := by
  have hfun :
      (fun r : ℝ =>
        D.f (originalSpinPhysicalCoverPoint c a b hb u r)) =
      (fun r : ℝ =>
        originalSpinPhysicalReducedContinuous c a b hb D.f
          (flatComplexCoverPoint _ _ _ u r)) := by
    funext r
    exact (originalSpinPhysicalReducedContinuous_cover
      c a b hb D.f u r).symm
  rw [hfun]
  exact (D.derivatives.has_dy u v).deriv

/-- MAIN original-object differential attachment: the
continuous physical quotient dbar output at every
literal covering-plane point equals 1/L times
the ACTUAL original Wirtinger differential of the
primitive-plane pullback. Its derivative values come
from the existing genuine complex C² geometric data. -/
theorem OriginalSpinPhysicalC2Data.dolbeault_cover
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D : OriginalSpinPhysicalC2Data c a b hb)
    (u v : ℝ) :
    D.dolbeault (originalSpinPhysicalCoverPoint c a b hb u v) =
      (originalCoverPhysicalLength c : ℂ)⁻¹ *
        originalFlatDolbeaultPlane
          (ForwardElliptic.originalCoverReducedA c a)
          (ForwardElliptic.originalCoverReducedB c b)
          (fun r s =>
            D.f (originalSpinPhysicalCoverPoint c a b hb r s))
          u v := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let L : ℂ := (originalCoverPhysicalLength c : ℂ)
  have hx := D.deriv_x_cover u v
  have hy := D.deriv_y_cover u v
  unfold OriginalSpinPhysicalC2Data.dolbeault
    originalFlatDolbeaultPlane
  simp only [ContinuousMap.comp_apply,ContinuousMap.smul_apply,
    ContinuousMap.add_apply,ContinuousMap.coe_mk,smul_eq_mul]
  rw [originalSpinPhysicalCoverPoint_reduced,hx,hy]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
