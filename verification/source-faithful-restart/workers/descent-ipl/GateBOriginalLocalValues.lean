import GateBOriginalLocalCover

/-! The realized ORIGINAL local cover preserves the SAME generic-coordinate
values in the SAME original source closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBOriginalLocalValues
open AffOrbicurve Iut.Anabelian GateBOriginalLocalCover

/-- Literal coordinate-value embedding of the realized original orbicurve. -/
def realizeValue {k : Type u} [Field k] [CharZero k] (X : Orbicurve k) :
    (Genuine.realize X.E X.level X.M X.pm).A →ₐ[k] Genuine.Ω X.E := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact { coordRingVal (Genuine.xG E) with commutes' := fun _ => rfl }

theorem realizeValue_injective {k : Type u} [Field k] [CharZero k] (X : Orbicurve k) :
    Function.Injective (realizeValue X) := by
  classical
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact coordRingVal_injective (Genuine.xG E)

def closureEquiv {k : Type u} [Field k] {E E' : WeierstrassCurve k} (h : E = E') :
    Genuine.Ω E ≃ₐ[k] Genuine.Ω E' := by
  subst E'
  exact AlgEquiv.refl

private theorem closureEquiv_cancel {k : Type u} [Field k]
    {E E' : WeierstrassCurve k} (h : E = E') (x : Genuine.Ω E') :
    closureEquiv h (closureEquiv h.symm x) = x := by
  subst E'
  rfl

/-- No independent source embedding or commuting square is assumed. -/
theorem realizeCover_value {k : Type u} [Field k] [CharZero k]
    {X Y : Orbicurve k} (c : Orbicurve.Cover X Y)
    (a : (Genuine.realize Y.E Y.level Y.M Y.pm).A) :
    closureEquiv c.E_eq (realizeValue X ((realizeCover c).f a)) = realizeValue Y a := by
  classical
  cases X with | @mk E hE l M pm =>
  cases Y with | @mk E' hE' l' M' pm' =>
  have he : E = E' := c.E_eq
  subst E'
  cases pm <;> cases pm'
  · rfl
  · rfl
  · exact False.elim (Bool.false_ne_true (c.pm_le rfl))
  · rfl

open NumberField ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyOriginalFunctionClosure
open LocalSourceAssemblyNativeCoreBaseChange GateBCompletedCoreNormalization
variable (h27 : CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27

private theorem completedCoreValue_native (a : LocalCoreRing D w) :
    completedCoreValue h27 D S w a =
      originalClosureEquiv h27 D w (realizeValue (originalLocalCore D w) a) := by
  simp only [completedCoreValue, GateBLocalNormalization.completedValue,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  rfl

/-- The completed source-to-core Hom preserves the original core values. -/
theorem originalLocalHom_value (a : LocalCoreRing D w) :
    realizeValue (localCurve h27 D w) ((originalLocalHom h27 D w).f a) =
      completedCoreValue h27 D S w a := by
  have h := realizeCover_value (originalLocalCover h27 D w) a
  apply (closureEquiv (originalLocalCover h27 D w).E_eq).injective
  apply h.trans
  change realizeValue (originalLocalCore D w) a = _
  rw [completedCoreValue_native h27 D S w]
  have he : (originalLocalCover h27 D w).E_eq = originalCurve_eq h27 D w := Subsingleton.elim _ _
  rw [he]
  change _ = (closureEquiv (originalCurve_eq h27 D w))
    (closureEquiv (originalCurve_eq h27 D w).symm _)
  exact (closureEquiv_cancel (originalCurve_eq h27 D w) _).symm

end Iut.SourceFaithful.GateBOriginalLocalValues
#print axioms Iut.SourceFaithful.GateBOriginalLocalValues.realizeCover_value
#print axioms Iut.SourceFaithful.GateBOriginalLocalValues.originalLocalHom_value
