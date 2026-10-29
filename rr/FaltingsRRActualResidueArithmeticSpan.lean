import FaltingsRRActualResidueCoverDescent

/-! Match the ORIGINAL arithmetic-base residue span with the whole coordinate
order span. Immediate consumer: actual finite trace-dual A_P-lattice identity
and its minimal determinant norm in intrinsic arithmetic-surface Faltings–RR. -/
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueArithmeticSpan

private theorem mul_mem_span {A B L : Type} [CommRing A] [CommRing B] [CommRing L]
    [Algebra A L] [Algebra B L] (M : Submodule B L) (b : B) (x : L)
    (hx : x ∈ Submodule.span A (M : Set L)) :
    algebraMap B L b * x ∈ Submodule.span A (M : Set L) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    simpa only [Algebra.smul_def] using
      (Submodule.subset_span (R := A) (s := (M : Set L)) (M.smul_mem b hx))
  | zero => simpa only [mul_zero] using (Submodule.span A (M : Set L)).zero_mem
  | add x y hx hy ihx ihy => simpa only [mul_add] using (Submodule.span A (M : Set L)).add_mem ihx ihy
  | smul a x hx ih =>
    simpa only [Algebra.smul_def,mul_left_comm] using (Submodule.span A (M : Set L)).smul_mem a ih

private theorem tensor_span {R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
    [Algebra R A] [Algebra R B] [Algebra A L] [Algebra B L]
    [Algebra (A ⊗[R] B) L] [IsScalarTower A (A ⊗[R] B) L]
    (M : Submodule B L)
    (hφ : ∀ a b,algebraMap (A ⊗[R] B) L (a ⊗ₜ[R] b) = algebraMap A L a * algebraMap B L b) :
    (Submodule.span (A ⊗[R] B) (M : Set L)).restrictScalars A = Submodule.span A (M : Set L) := by
  let W := Submodule.span A (M : Set L)
  let T : Submodule (A ⊗[R] B) L :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := fun n x hx => by
        simp only [Algebra.smul_def]
        change algebraMap (A ⊗[R] B) L n * x ∈ W
        induction n using TensorProduct.induction_on with
        | zero => simpa only [map_zero,zero_mul] using W.zero_mem
        | tmul a b =>
          rw [hφ,mul_assoc]
          simpa only [Algebra.smul_def] using W.smul_mem a (mul_mem_span M b x hx)
        | add n m hn hm => simpa only [map_add,add_mul] using W.add_mem hn hm }
  have hT : Submodule.span (A ⊗[R] B) (M : Set L) ≤ T :=
    Submodule.span_le.mpr (fun _ hx => Submodule.subset_span hx)
  apply le_antisymm
  · intro x hx
    exact hT hx
  · exact Submodule.span_le.mpr (fun _ hx => Submodule.subset_span hx)

end ResidueArithmeticSpan

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : Algebra Γ(E.D,⊤) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra
attribute [local irreducible] actualHorizontalResidueH0Image actualHorizontalResidueH0ToGeneric
  actualHorizontalGlobalJacobianResidue

/-- The literal original native residue H0 image has SAME arithmetic A_P
span as its whole localized coordinate-order span. Original B0-linearity
produces closure;no scalar-closure or alternate-lattice premise supplied. -/
def actualHorizontalResidueH0Image_arithmetic_span
    (P : Ideal (𝓞 K)) [P.IsPrime]
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] := by
  let A := Localization.AtPrime P
  let B := Γ(E.D,⊤)
  let N := A ⊗[𝓞 K] B
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let η := actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N L := η.toRingHom.toAlgebra
  letI : IsScalarTower A N L := IsScalarTower.of_algebraMap_eq (fun x => (η.commutes x).symm)
  let M : Submodule B L := (actualHorizontalGlobalJacobianResidueLinear C E k V hV hj ha).range
  have hM : (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) = (M : Set L) :=
    actualHorizontalResidueH0Image_coe_eq_global C E k V hV hj ha
  have result : (Submodule.span N (actualHorizontalResidueH0Image C E k V hV hj ha : Set L)).restrictScalars A =
      Submodule.span A (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) := by
    rw [hM]
    apply ResidueArithmeticSpan.tensor_span M
    intro a b
    change actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P (a ⊗ₜ[𝓞 K] b) = _
    simp [actualHorizontalLocalCoordinateMap]
    rw [IsScalarTower.algebraMap_apply A K L,Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.right_algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul]
    simp only [mul_one,one_mul,Algebra.algebraMap_self_apply]
    rfl
  exact result


/-- The ARITHMETIC A_P-span of LITERAL original native residue H0 equals
the ARITHMETIC restriction of the ORIGINAL finite-order trace dual. All
geometric chart covariance,cover descent and coordinate closure are produced. -/
def actualHorizontalResidueH0Image_arithmetic_traceDual
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] := by
  let A := Localization.AtPrime P
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let η := actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N L := η.toRingHom.toAlgebra
  letI : IsScalarTower A N L := IsScalarTower.of_algebraMap_eq (fun x => (η.commutes x).symm)
  let e := actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P
  letI : Algebra N B := e.toRingHom.toAlgebra
  letI : IsScalarTower N B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA := actualHorizontalResidueH0Image_arithmetic_span C E P k V hV hj ha
  have hD := actualHorizontalResidueH0Image_localOrder_traceDual C E P hP k V hV hj ha
  have result : Submodule.span A (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) =
      (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A := by
    calc
      _ = (Submodule.span N (actualHorizontalResidueH0Image C E k V hV hj ha : Set L)).restrictScalars A :=
        hA.symm
      _ = ((Submodule.traceDual A K (1 : Submodule B L)).restrictScalars N).restrictScalars A :=
        congrArg (fun T : Submodule N L => T.restrictScalars A) hD
      _ = _ := SetLike.coe_injective rfl
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
