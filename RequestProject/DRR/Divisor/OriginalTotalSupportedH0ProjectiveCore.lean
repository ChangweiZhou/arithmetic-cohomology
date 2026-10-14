module

public import RequestProject.DRR.Divisor.OriginalSupportedH0FiniteCore
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0RowCore
public import RequestProject.DRR.InsertionMaps.ExactRowSplitCore

/-! Exact original total-H0 statements and proof bodies extracted from the existing
OriginalDoubleSupportedH0Projective donor with its checked narrow prerequisites. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.InsertionMaps
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- FINITENESS of total original double-supported H0 follows from the
actual global exact H0 row between its TWO finite-flat supports,
over the original Noetherian Dedekind ring O_K. -/
theorem originalDoubleSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalInnerSupportedH0_finite C E F N hN
  haveI := originalOuterSupportedH0_finite C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  exact Module.Finite.of_exact row.exact row.surjective

/-- PROJECTIVITY of total H0: its actual exact cohomology row splits
because the last finite-flat support H0 is projective. Since BOTH
endpoint H0 modules are projective, the direct product and hence the
original total cohomology H0 are projective. -/
theorem originalDoubleSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K)
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalInnerSupportedH0_projective C E F N hN
  haveI := originalOuterSupportedH0_projective C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  haveI : Module.Projective (𝓞 K)
      ((HR (baseHom C.f)
        (restrictQuot E.ι (twistDown F.ι N)) 0) ×
       (HR (baseHom C.f) (restrictQuot F.ι N) 0)) := inferInstance
  exact Module.Projective.of_equiv (row.split row.chooseSection)

end ArithCoh.DRR.Divisor
