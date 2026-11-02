import RequestProject.Faltings.OriginalSupportedQuotientFlagIdealFrame

/-! Exact determinant-image recurrence for the actual coordinate flag. The
terminal frame is pulled back from the SAME retained bQ, rather than replaced
by a new independent generic basis. Intermediate frames are fixed explicitly. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Classical
local macro "flagDetActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private theorem originalQuotientCoordinateFlag_full :
    originalQuotientCoordinateFlag C E N hN
      (originalSupportedQDetData C E N hN).rank = ⊤ := by
  apply top_unique
  intro x _ i hi
  exact False.elim (Nat.not_le_of_lt i.isLt hi)

/-- Terminal flag inclusion onto Q, with its literal underlying map. -/
def originalQuotientFlagFullEquiv :
    originalQuotientCoordinateFlag C E N hN (originalSupportedQDetData C E N hN).rank ≃ₗ[𝓞 K]
      HR (baseHom C.f) (restrictQuot E.ι N) 0 :=
  (LinearEquiv.ofEq _ _ (originalQuotientCoordinateFlag_full C E N hN)).trans
    Submodule.topEquiv

def originalQuotientFlagFullGenericEquiv :=
  baseChangeEquiv (K := K) (originalQuotientFlagFullEquiv C E N hN)

/-- Only intermediate flag frames use canBasis. The final one is exactly bQ
pulled through the original terminal inclusion. -/
def originalQuotientFlagDetData (n : ℕ) :
    IntegralDeterminantData (𝓞 K) K (originalQuotientCoordinateFlag C E N hN n) := by
  letI := (flagDetActual% actualMiddleQ_finite) C E N hN
  by_cases hn : n = (originalSupportedQDetData C E N hN).rank
  · subst n
    exact IntegralDeterminantData.ofBasis (𝓞 K) K _
      ((originalSupportedQDetData C E N hN).basis.map
        (originalQuotientFlagFullGenericEquiv C E N hN).symm)
  · exact IntegralDeterminantData.ofBasis (𝓞 K) K _
      ((canBasis (𝓞 K) K (originalQuotientCoordinateFlag C E N hN n)).reindex
        (Fintype.equivFin _))

def originalQuotientFlagDetScalar
    (i : Fin (originalSupportedQDetData C E N hN).rank) : K :=
  rowScalar (originalQuotientFlagDetData C E N hN i.val)
    (originalQuotientFlagDetData C E N hN (i.val + 1))
    (originalQuotientFlagIdealDetData C E N hN i)
    (originalQuotientFlagRow C E N hN i) (originalQuotientFlagSection C E N hN i)

theorem originalQuotientFlagDetScalar_ne_zero
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    originalQuotientFlagDetScalar C E N hN i ≠ 0 :=
  rowScalar_ne_zero _ _ _ _ _

/-- Actual rowScalar_lattices application, with the same normalized ideal
coordinate whose plain Haar covolume has already been evaluated. -/
theorem originalQuotientFlagDetData_step
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ((originalQuotientFlagDetData C E N hN (i.val + 1)).lattice : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {originalQuotientFlagDetScalar C E N hN i} *
        (((originalQuotientFlagDetData C E N hN i.val).lattice : Submodule (𝓞 K) K) *
          originalQuotientFlagIdeal C E N hN i) := by
  have h := rowScalar_lattices (originalQuotientFlagDetData C E N hN i.val)
    (originalQuotientFlagDetData C E N hN (i.val + 1))
    (originalQuotientFlagIdealDetData C E N hN i)
    (originalQuotientFlagRow C E N hN i) (originalQuotientFlagSection C E N hN i)
  simpa only [originalQuotientFlagDetScalar, originalQuotientFlagIdealDetData,
    originalQuotientFlagIdealUnit, IsUnit.unit_spec] using h

#print axioms originalQuotientFlagFullEquiv
#print axioms originalQuotientFlagDetData_step
#print axioms originalQuotientFlagDetScalar_ne_zero
end ArithCoh.Faltings.RiemannRochConstruction
