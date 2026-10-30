import FaltingsRRActualResidueArithmeticSpan

/-! Actual finite trace determinant normalization. The two arithmetic lattices
are the ORIGINAL order and image of LITERAL residue H0,not separately supplied
models. Consumed by SAME native determinant DB/DW norm/product in intrinsic
arithmetic-surface Faltings–Riemann–Roch. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module Submodule
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Faltings.ResidueDuality
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- Produce paired trace bases for the SAME actual arithmetic order and
LITERAL original residue H0 image. Their actual trace Gram determinant is ONE. -/
def actualHorizontalResidueH0Image_traceDeterminant
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] := by
  let A := Localization.AtPrime P
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  letI : IsDiscreteValuationRing A := actualHorizontalLocalBase_isDVR P hP
  letI : IsFractionRing A K := actualHorizontalLocalBase_fractionField P
  letI : Module.Finite A B := actualHorizontalLocalTraceOrder_finite C.toProjectiveFlatRelativeCurve E P
  letI := isLattice_one (K := K) B (actualHorizontalLocalTraceOrder_span C.toProjectiveFlatRelativeCurve E P)
  have result : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Module.Basis ι K L),
      (1 : Submodule B L).restrictScalars A = Submodule.span A (Set.range b) ∧
      Submodule.span A (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) =
        Submodule.span A (Set.range b.traceDual) ∧
      (fun i j : ι => Algebra.trace K L (b i * b.traceDual j)) = (1 : Matrix ι ι K) ∧
      Matrix.det (fun i j : ι => Algebra.trace K L (b i * b.traceDual j)) = 1 := by
    obtain ⟨ι,hfin,hdec,b,hb⟩ := exists_basis_of_isLattice (A := A) (K := K) (1 : Submodule B L)
    letI := hfin
    letI := hdec
    have hdual : Submodule.span A (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) =
        Submodule.span A (Set.range b.traceDual) :=
      (actualHorizontalResidueH0Image_arithmetic_traceDual C E P hP k V hV hj ha).trans
        (Submodule.traceDual_span_of_basis A (1 : Submodule B L) b hb)
    have hgram : (fun i j : ι => Algebra.trace K L (b i * b.traceDual j)) = (1 : Matrix ι ι K) := by
      ext i j
      simp only [Module.Basis.trace_mul_traceDual,Matrix.one_apply]
    exact ⟨ι,hfin,hdec,b,hb,hdual,hgram,by rw [hgram,Matrix.det_one]⟩
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
