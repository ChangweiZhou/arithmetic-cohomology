module

public import RequestProject.Mumford.PlanePresentationUnitComparison
public import RequestProject.Mumford.PlaneAdjunctionIsomorphism
public import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-!
# Original plane adjunction across two separate equation presentations

The underlying hypersurface quotient changes from R[X,Y]/(wF) to R[X,Y]/(F)
through the already constructed quotientIdentification. The ORIGINAL conormal
I/I² of the new equation has generator [wF], whose image must be w[F], and
the dual transport is forced to have coordinate w⁻¹. We prove the evaluation
law for EVERY conormal class and the wedge law for EVERY pair of ambient
forms. Combining them with the original separate-presentation Kaehler/residue
naturality identifies the two ORIGINAL adjunction equivalences on pure tensors.

Typechecked with the pinned toolchain on 2026-10-14 after proof repairs;
it does NOT prove global DRR.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.Mumford.PlaneSmoothResidue
open ArithCoh.Mumford.PlaneResidueNaturality
open ArithCoh.Mumford.PlanePresentationUnitComparison
open ArithCoh.Mumford.PrincipalConormalFrame

namespace ArithCoh.Mumford.PlaneSeparateAdjunctionTransport

variable (R : Type*) [CommRing R] (F : Ambient R) (w : (Ambient R)ˣ)

abbrev G := rescaledEquation R F w
abbrev Anew := PlaneRing R (G R F w)
abbrev Aold := PlaneRing R F
abbrev q := quotientIdentification R F w
abbrev Dnew := PlaneResidueNaturality.AmbientDeterminant R (G R F w)
abbrev Dold := PlaneResidueNaturality.AmbientDeterminant R F

/-- Regularity of the original Cartier equation survives multiplication by
an actual ambient unit; no extra regularity hypothesis for wF is supplied. -/
theorem rescaledRegular (hF : F ∈ nonZeroDivisors (Ambient R)) :
    G R F w ∈ nonZeroDivisors (Ambient R) := by
  change (w : Ambient R) * F ∈ nonZeroDivisors (Ambient R)
  exact mul_mem_nonZeroDivisors_of_mem_nonZeroDivisors
    (Units.isUnit w).mem_nonZeroDivisors hF

/-- Transport of the ORIGINAL ambient forms, with coefficient action q
and unchanged coordinate differentials dX,dY. -/
def formsTransport (eta : Forms R (G R F w)) : Forms R F :=
  (PlaneSmoothResidue.formsBasis R F).equivFun.symm
    (fun i => q R F w ((PlaneSmoothResidue.formsBasis R (G R F w)).equivFun eta i))

theorem formsTransport_repr (eta : Forms R (G R F w)) (i : Fin 2) :
    (PlaneSmoothResidue.formsBasis R F).repr (formsTransport R F w eta) i =
      q R F w ((PlaneSmoothResidue.formsBasis R (G R F w)).repr eta i) := by
  simpa only [Module.Basis.equivFun_apply] using
    congrArg (fun f : Fin 2 → Aold R F => f i)
      ((PlaneSmoothResidue.formsBasis R F).equivFun.apply_symm_apply
        (fun j => q R F w ((PlaneSmoothResidue.formsBasis R (G R F w)).equivFun eta j)))

/-- The ORIGINAL ambient top exterior transport is determined by its
already constructed exterior frame, not supplied as a generic comparison. -/
def determinantTransport (t : Dnew R F w) : Dold R F :=
  (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)).symm
    (q R F w
      (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R (G R F w)) t))

theorem determinantTransport_frame (t : Dnew R F w) :
    ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)
      (determinantTransport R F w t) =
    q R F w
      (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R (G R F w)) t) := by
  simp only [determinantTransport, LinearEquiv.apply_symm_apply]

/-- Actual exterior products, not just a chosen top-wedge generator,
are transported by the wedge of the coordinate-induced ambient-forms map. -/
theorem determinantTransport_wedge
    (eta xi : Forms R (G R F w)) :
    determinantTransport R F w
        (exteriorPower.ιMulti (Anew R F w) 2 ![eta, xi]) =
      exteriorPower.ιMulti (Aold R F) 2
        ![formsTransport R F w eta, formsTransport R F w xi] := by
  apply (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)).injective
  rw [determinantTransport_frame]
  rw [ArithCoh.RelativeCanonical.determinantFrame_ιMulti,
      ArithCoh.RelativeCanonical.determinantFrame_ιMulti]
  simp only [Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    formsTransport_repr, map_sub, map_mul]

/-- Every conormal class in the original principal I/I² has a coordinate
in its already-proved genuine conormalFrame; no abstract rank-one line. -/
private theorem conormal_eval_frame (H : Ambient R)
    (hH : H ∈ nonZeroDivisors (Ambient R))
    (k : (EquationIdeal H).Cotangent)
    (phi : Module.Dual (PlaneRing R H) (EquationIdeal H).Cotangent) :
    phi k = (conormalFrame H hH).symm k * normalFrame H hH phi := by
  have hk : k = (conormalFrame H hH).symm k • equationClass H := by
    calc
      k = conormalFrame H hH ((conormalFrame H hH).symm k) :=
        ((conormalFrame H hH).apply_symm_apply k).symm
      _ = (conormalFrame H hH).symm k • conormalFrame H hH 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [conormalFrame_one]
  conv_lhs => rw [hk]
  rw [map_smul, normalFrame_apply, smul_eq_mul]

/-- The original conormal map between separately presented principal
quotients is fixed by the actual equation relation [wF] -> w[F]. -/
def conormalTransport
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (k : (EquationIdeal (G R F w)).Cotangent) :
    (EquationIdeal F).Cotangent :=
  conormalFrame F hF
    ((quotientUnit R F w : Aold R F) *
      q R F w ((conormalFrame (G R F w) (rescaledRegular R F w hF)).symm k))

theorem conormalTransport_frame (hF : F ∈ nonZeroDivisors (Ambient R))
    (k : (EquationIdeal (G R F w)).Cotangent) :
    (conormalFrame F hF).symm (conormalTransport R F w hF k) =
      (quotientUnit R F w : Aold R F) *
        q R F w ((conormalFrame (G R F w)
          (rescaledRegular R F w hF)).symm k) := by
  simp only [conormalTransport, LinearEquiv.symm_apply_apply]

/-- The genuine equation class of wF is sent to the ACTUAL rescaled
conormal equation class in the original F-presentation. -/
theorem conormalTransport_equationClass
    (hF : F ∈ nonZeroDivisors (Ambient R)) :
    conormalTransport R F w hF
      (equationClass (G R F w)) = rescaledEquationClass R F w := by
  -- The target equality is already in the cotangent (codomain), so
  -- `conormalFrame.injective` is inapplicable: injectivity proves
  -- equality of quotient-ring *inputs*.  Compare these conormal elements
  -- directly using the original linear frame and its generator instead.
  rw [conormalTransport, rescaledEquationClass_eq]
  have hclass :
      (conormalFrame (G R F w) (rescaledRegular R F w hF)).symm
          (equationClass (G R F w)) = 1 := by
    rw [← conormalFrame_one (G R F w) (rescaledRegular R F w hF),
        LinearEquiv.symm_apply_apply]
  rw [hclass, map_one, mul_one]
  have hcl : PlaneResidueNaturality.equationClass R F = conormalFrame F hF 1 := by
    rw [conormalFrame_one]; rfl
  rw [hcl, ← map_smul, smul_eq_mul, mul_one]

/-- The contravariant normal-dual transport is forced by evaluation against
this conormal map: the scalar must be the inverse of the equation unit. -/
def normalTransport (hF : F ∈ nonZeroDivisors (Ambient R))
    (phi : Module.Dual (Anew R F w) (EquationIdeal (G R F w)).Cotangent) :
    Module.Dual (Aold R F) (EquationIdeal F).Cotangent :=
  (normalFrame F hF).symm
    (((((quotientUnit R F w)⁻¹ : (Aold R F)ˣ) : Aold R F) *
      q R F w (normalFrame (G R F w)
        (rescaledRegular R F w hF) phi)))

theorem normalTransport_frame (hF : F ∈ nonZeroDivisors (Ambient R))
    (phi : Module.Dual (Anew R F w) (EquationIdeal (G R F w)).Cotangent) :
    normalFrame F hF (normalTransport R F w hF phi) =
      (((quotientUnit R F w)⁻¹ : (Aold R F)ˣ) : Aold R F) *
      q R F w (normalFrame (G R F w)
        (rescaledRegular R F w hF) phi) := by
  simp only [normalTransport, LinearEquiv.apply_symm_apply]

/-- **Intrinsic full pairing**: for EVERY original conormal class k and
EVERY original normal functional phi, evaluation commutes with the
canonical separate-presentation quotient map. Not just class or generator. -/
theorem normalTransport_evaluation
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (k : (EquationIdeal (G R F w)).Cotangent)
    (phi : Module.Dual (Anew R F w) (EquationIdeal (G R F w)).Cotangent) :
    (normalTransport R F w hF phi) (conormalTransport R F w hF k) =
      q R F w (phi k) := by
  rw [conormal_eval_frame R F hF,
      conormalTransport_frame,
      normalTransport_frame,
      conormal_eval_frame R (G R F w) (rescaledRegular R F w hF)]
  rw [map_mul]
  have hunit :
      (quotientUnit R F w : Aold R F) *
        (((quotientUnit R F w)⁻¹ : (Aold R F)ˣ) : Aold R F) = 1 := by
    exact (quotientUnit R F w).mul_inv
  calc
    _ = ((quotientUnit R F w : Aold R F) *
          (((quotientUnit R F w)⁻¹ : (Aold R F)ˣ) : Aold R F)) *
        (q R F w ((conormalFrame (G R F w)
          (rescaledRegular R F w hF)).symm k) *
         q R F w (normalFrame (G R F w)
          (rescaledRegular R F w hF) phi)) := by ring
    _ = _ := by rw [hunit, one_mul]

/-- **Full separate-presentation adjunction comparison on all original
pure tensors.** This uses the genuine quotient-algebra map, original
ambient top wedge, actual conormal dual pairing, and the established
universal Kahler/residue naturality (not a new target-shaped hypothesis). -/
theorem adjunctionTransport_tmul
    (hF : F ∈ nonZeroDivisors (Ambient R))
    (hDer : IsUnit (partialCoordinate R F 1))
    (t : Dnew R F w)
    (phi : Module.Dual (Anew R F w) (EquationIdeal (G R F w)).Cotangent) :
    kaehlerIdentification R F w
      (PlaneAdjunctionIsomorphism.adjunctionEquiv R (G R F w)
        (rescaledRegular R F w hF)
        (partial_isUnit_of_old R F w hDer)
        (t ⊗ₜ phi)) =
    PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
      ((determinantTransport R F w t) ⊗ₜ (normalTransport R F w hF phi)) := by
  let rho := rescaledResidueEquiv R F w hDer
  apply rho.injective
  have hnew :
      rho (kaehlerIdentification R F w
        (PlaneAdjunctionIsomorphism.adjunctionEquiv R (G R F w)
          (rescaledRegular R F w hF)
          (partial_isUnit_of_old R F w hDer) (t ⊗ₜ phi))) =
      q R F w
        (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R (G R F w)) t *
          normalFrame (G R F w) (rescaledRegular R F w hF) phi) := by
    change rescaledResidueEquiv R F w hDer _ = _
    rw [residue_equiv_identification R F w hDer]
    rw [PlaneAdjunctionIsomorphism.adjunctionEquiv_tmul,
        map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul]
    rw [normalFrame_apply, mul_one]
    rfl
  have hold :
      rho (PlaneAdjunctionIsomorphism.adjunctionEquiv R F hF hDer
        ((determinantTransport R F w t) ⊗ₜ (normalTransport R F w hF phi))) =
      (quotientUnit R F w : Aold R F) *
        (q R F w
          (ArithCoh.RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R (G R F w)) t) *
         (((quotientUnit R F w)⁻¹ : (Aold R F)ˣ) : Aold R F) *
          q R F w (normalFrame (G R F w)
            (rescaledRegular R F w hF) phi)) := by
    change rescaledResidueEquiv R F w hDer _ = _
    have hres : residueMap R F ((residueEquiv hDer).symm 1) = 1 :=
      (residueEquiv hDer).apply_symm_apply 1
    rw [rescaledResidueEquiv_apply, rescaledResidue_eq, LinearMap.smul_apply,
        PlaneAdjunctionIsomorphism.adjunctionEquiv_tmul,
        map_smul, hres, smul_eq_mul, smul_eq_mul, mul_one]
    rw [show PlaneResidueNaturality.equationClass R F =
        PrincipalConormalFrame.equationClass F from rfl]
    rw [← normalFrame_apply F hF, determinantTransport_frame,
        normalTransport_frame]
    ring
  refine hnew.trans (Eq.trans ?_ hold.symm)
  rw [map_mul]
  have key : ∀ (a b : Aold R F) (U : (Aold R F)ˣ),
      a * b = (U : Aold R F) * (a * ((U⁻¹ : (Aold R F)ˣ) : Aold R F) * b) := by
    intro a b U
    linear_combination (-(a * b)) * U.mul_inv
  exact key _ _ _

end ArithCoh.Mumford.PlaneSeparateAdjunctionTransport
