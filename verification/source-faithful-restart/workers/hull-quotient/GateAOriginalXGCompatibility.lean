import ActualOriginalThetaDivisionChartIso

/-! SOURCE ONLY. Exact ORIGINAL xG compatibility for any actual constructed
QFieldX map. The effective level and original division polynomials remain
literal; equality with geometric u^(2ell) is a later source application. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAOriginalXGCompatibility
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open AffOrbicurve IntermediateField.algebraAdjoinAdjoin
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIso
open ActualOriginalThetaDivisionChartXFormula
universe u
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- Literal generic base coordinate inside the existing QFieldX. -/
def baseX : QFieldX E n :=
  algebraMap (A₀ k (xG E)) (QFieldX E n)
    ⟨xG E,Algebra.self_mem_adjoin_singleton k (xG E)⟩

theorem baseX_division_formula :
    baseX E n = aeval (divisionX E n) (E.Φ (effLevel n : ℤ)) /
      aeval (divisionX E n) (E.ΨSq (effLevel n : ℤ)) := by
  let i := (QFieldX E n).val.restrictScalars k
  apply i.injective
  rw [map_div₀]
  change xG E = ((aeval (divisionX E n) (E.Φ (effLevel n : ℤ)) : QFieldX E n) : Ω E) /
    ((aeval (divisionX E n) (E.ΨSq (effLevel n : ℤ)) : QFieldX E n) : Ω E)
  rw [val_aeval_divisionX,val_aeval_divisionX]
  exact xG_eq_Φ_div_ΨSq E n

/-- Base image under the actual field map, with no prescribed scalar-image
premise or inferred equality of original/native coordinate models. -/
theorem mapped_baseX {F : Type*} [Field F] [Algebra k F]
    (φ : QFieldX E n →ₐ[k] F) :
    φ (baseX E n) = aeval (φ (divisionX E n)) (E.Φ (effLevel n : ℤ)) /
      aeval (φ (divisionX E n)) (E.ΨSq (effLevel n : ℤ)) := by
  rw [baseX_division_formula,map_div₀,← aeval_algHom_apply,← aeval_algHom_apply]

/-- The exact original multiplication denominator stays nonzero under this
field map; no extra arbitrary divisor or cancellation is assumed. -/
theorem mapped_divisionDenom_ne_zero {F : Type*} [Field F] [Algebra k F]
    (φ : QFieldX E n →ₐ[k] F) :
    aeval (φ (divisionX E n)) (E.ΨSq (effLevel n : ℤ)) ≠ 0 := by
  have hd : (aeval (divisionX E n) (E.ΨSq (effLevel n : ℤ)) : QFieldX E n) ≠ 0 :=
    denom_ne_zero E n
  simpa only [← aeval_algHom_apply] using φ.injective.ne hd

end Iut.SourceFaithful.GateAOriginalXGCompatibility
#print axioms Iut.SourceFaithful.GateAOriginalXGCompatibility.baseX_division_formula
#print axioms Iut.SourceFaithful.GateAOriginalXGCompatibility.mapped_baseX
#print axioms Iut.SourceFaithful.GateAOriginalXGCompatibility.mapped_divisionDenom_ne_zero
