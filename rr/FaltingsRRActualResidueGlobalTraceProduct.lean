import FaltingsRRActualResidueTraceProduct
import FaltingsRRActualResidueNativeDetCoordinates
import Mathlib.RingTheory.LocalProperties.Submodule

/-! Global finite product on the SAME original horizontal order/residue image.
Immediate final consumer: native DB/DW/c-prime norm in arithmetic-surface FRR. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueGlobalTraceProduct
open ArithCoh.DRR
section ScalarExtension
variable {R A K V : Type*} [CommRing R] [CommRing A] [Field K]
  [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
  [AddCommGroup V] [Module K V] [Module R V] [Module A V]
  [IsScalarTower R K V] [IsScalarTower A K V] [IsScalarTower R A V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsScalarTower R A V] in
private theorem detIdeal_span_tower (b : Module.Basis ι K V) (Λ : Submodule R V) :
    Submodule.span A (detIdeal b Λ : Set K) =
      detIdeal b (Submodule.span A (Λ : Set V)) := by
  calc
    _ = Submodule.span A (Submodule.span R
      {x : K | ∃ w : ι → V,(∀ j,w j ∈ Λ) ∧ b.det w = x} : Set K) := by
        apply congrArg (fun I : Submodule R K => Submodule.span A (I : Set K))
        simpa only [Submodule.span_eq] using detIdeal_span (R := R) b (Λ : Set V)
    _ = Submodule.span A {x : K | ∃ w : ι → V,(∀ j,w j ∈ Λ) ∧ b.det w = x} :=
      Submodule.span_span_of_tower R A _
    _ = _ := (detIdeal_span b (Λ : Set V)).symm

private theorem span_mul_tower (I J : Submodule R K) :
    Submodule.span A (I * J : Set K) =
      Submodule.span A (I : Set K) * Submodule.span A (J : Set K) := by
  rw [Submodule.mul_def,Submodule.span_span_of_tower,Submodule.span_mul_span]

end ScalarExtension
end ResidueGlobalTraceProduct

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance globalProductGenericField : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

omit [IsIntegral E.D] in
/-- The localized ORIGINAL order is precisely arithmetic scalar extension of
its SAME global coordinate image,not an independently chosen finite lattice. -/
theorem actualHorizontalTraceOrder_local_span
    (P : Ideal (𝓞 K)) [P.IsPrime] :
    ((actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P).toSubmodule) =
      Submodule.span (Localization.AtPrime P)
        ((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule :
          Set (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  let A := Localization.AtPrime P
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let W := Submodule.span A
    ((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule : Set L)
  apply le_antisymm
  · rintro x ⟨n,rfl⟩
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hb : (Algebra.TensorProduct.includeRight b : L) ∈ W :=
        Submodule.subset_span ⟨b,rfl⟩
      have he : actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
          (a ⊗ₜ[𝓞 K] b) = a • (Algebra.TensorProduct.includeRight b : L) := by
        simp [actualHorizontalLocalCoordinateMap,Algebra.smul_def]
      change actualHorizontalLocalCoordinateMap C.toProjectiveFlatRelativeCurve E P
        (a ⊗ₜ[𝓞 K] b) ∈ W
      rw [he]
      exact W.smul_mem a hb
    | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
  · apply Submodule.span_le.mpr
    rintro x ⟨b,rfl⟩
    exact ⟨1 ⊗ₜ[𝓞 K] b,by simp [actualHorizontalLocalCoordinateMap]⟩

omit [IsIntegral E.D] in
/-- The `1`-lattice over the actual local order is SAME scalar extension of
original Γ(E,O),with the coefficient algebra map fixed. -/
theorem actualHorizontalTraceOrder_one_local_span
    (P : Ideal (𝓞 K)) [P.IsPrime] :
    (1 : Submodule (actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P)
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)).restrictScalars
        (Localization.AtPrime P) =
      Submodule.span (Localization.AtPrime P)
        ((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule :
          Set (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  rw [← actualHorizontalTraceOrder_local_span C E P]
  ext x
  change (x ∈ (1 : Submodule
    (actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P) _)) ↔ _
  rw [Submodule.mem_one]
  constructor
  · rintro ⟨b,rfl⟩
    exact b.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

/-- Minimal global finite trace product on the SAME original horizontal
order/residue image. Every arithmetic localization is discharged by the
actual local trace-dual theorem; no global duality or pairing premise. -/
def actualHorizontalResidueH0Image_globalTraceProduct
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : Module.Basis ι K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  let R := 𝓞 K
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let I := (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule
  let J := actualHorizontalResidueH0Image C E k V hV hj ha
  let T : L ≃ₗ[K] Module.Dual K L :=
    (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  let c' := determinantScalar s r.dualBasis T
  let f : ∀ (P : Ideal R) [P.IsMaximal],K →ₗ[R] K := fun _ _ => LinearMap.id
  have result : Submodule.span R {c'} * (detIdeal r I * detIdeal s J) = 1 := by
    refine @Submodule.eq_of_localization_maximal R K _ _ _
      (fun P _ => Localization.AtPrime P) _ _ _ (fun _ _ => K) _ _ _ _
      f (fun P _ => isLocalizedModule_id P.primeCompl K (Localization.AtPrime P)) _ _ ?_
    intro P hP
    let A := Localization.AtPrime P
    have hPne : P ≠ ⊥ := (P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
    have hloc := actualHorizontalResidueH0Image_traceProduct C E P hPne k V hV hj ha r s
    have hI := actualHorizontalTraceOrder_one_local_span C E P
    have h1 : Submodule.span A ((1 : Submodule R K) : Set K) = 1 := by
      rw [Submodule.one_eq_span,Submodule.span_span_of_tower,← Submodule.one_eq_span]
    simp only [Submodule.localized'_eq_span,f,LinearMap.id_coe,Set.image_id]
    rw [ResidueGlobalTraceProduct.span_mul_tower,
      ResidueGlobalTraceProduct.span_mul_tower,Submodule.span_span_of_tower,
      ResidueGlobalTraceProduct.detIdeal_span_tower,
      ResidueGlobalTraceProduct.detIdeal_span_tower,h1]
    rw [← hI]
    exact hloc
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
