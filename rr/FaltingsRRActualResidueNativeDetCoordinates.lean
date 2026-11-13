import FaltingsRRActualResidueArithmeticSpan
import Mathlib.RingTheory.Localization.BaseChange

/-! SAME native unit/residue H0 generic determinant coordinates. No trace,
duality,Picard representative or scalar premise supplied. Immediate consumer:
actual native DB/DW finite trace determinant c-prime/product in intrinsic FRR.
Private reuse of checked b461 DRR.Chart.isBaseChange_of_chart only;the broad
ModuleDet/Chart import closure is not imported or migrated. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueNativeDetCoordinates
section Chart

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {M V : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]

omit [IsDedekindDomain R] in
/-- A chart exhibits `V` as the base change `K ⊗[R] M`. -/
private theorem isBaseChange_of_chart (j : M →ₗ[R] V) (hinj : Function.Injective j)
    (hspan : Submodule.span K (LinearMap.range j : Set V) = ⊤) : IsBaseChange K j := by
  rw [← isLocalizedModule_iff_isBaseChange R⁰ K j]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs : algebraMap R K (s : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      have hxy' : algebraMap R K (s : R) • x = algebraMap R K (s : R) • y := by
        simpa [algebraMap_smul] using hxy
      exact smul_right_injective V hs hxy'
    · intro y
      refine ⟨(algebraMap R K (s : R))⁻¹ • y, ?_⟩
      show (s : R) • ((algebraMap R K (s : R))⁻¹ • y) = y
      rw [← algebraMap_smul K (s : R), smul_smul, mul_inv_cancel₀ hs, one_smul]
  · intro y
    let W : Submodule K V :=
      { carrier := {y | ∃ (m : M) (s : R⁰), s • y = j m}
        zero_mem' := ⟨0, 1, by simp⟩
        add_mem' := by
          rintro y₁ y₂ ⟨m₁, s₁, h₁⟩ ⟨m₂, s₂, h₂⟩
          refine ⟨s₂ • m₁ + s₁ • m₂, s₁ * s₂, ?_⟩
          have e₁ : ((s₁ : R⁰) : R) • y₁ = j m₁ := h₁
          have e₂ : ((s₂ : R⁰) : R) • y₂ = j m₂ := h₂
          show ((s₁ * s₂ : R⁰) : R) • (y₁ + y₂) = j (((s₂ : R⁰) : R) • m₁ + ((s₁ : R⁰) : R) • m₂)
          rw [map_add, map_smul, map_smul, ← e₁, ← e₂, Submonoid.coe_mul, smul_add, mul_smul,
            mul_smul, smul_comm ((s₁ : R⁰) : R) ((s₂ : R⁰) : R) y₁]
        smul_mem' := by
          rintro c y ⟨m, s, h⟩
          obtain ⟨r, t, ht, hc⟩ := IsFractionRing.div_surjective (A := R) c
          have htne : algebraMap R K t ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
          refine ⟨r • m, ⟨t, ht⟩ * s, ?_⟩
          have e : ((s : R⁰) : R) • y = j m := h
          show (((⟨t, ht⟩ * s : R⁰)) : R) • (c • y) = j (r • m)
          rw [map_smul, ← e, Submonoid.coe_mul, ← algebraMap_smul K (t * (s : R⁰)),
            ← algebraMap_smul K r, map_mul, smul_comm, ← mul_smul, ← hc, ← algebraMap_smul K (s : R)]
          rw [smul_smul]
          congr 1
          field_simp }
    have hW : W = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨m, 1, by simp⟩
    have : y ∈ W := by rw [hW]; trivial
    obtain ⟨m, s, h⟩ := this
    exact ⟨(m, s), h⟩
  · intro x₁ x₂ h
    exact ⟨1, by simp [hinj h]⟩


end Chart

end ResidueNativeDetCoordinates
open AlgebraicGeometry CategoryTheory NumberField Module Submodule
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.DRR ArithCoh.SerreLambda ArithCoh.SheafCoh
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance nativeDetGenericField : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

variable (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- The literal original residue H0 map supplies its ACTUAL K-base change. -/
def actualHorizontalResidueH0_isBaseChange :
    IsBaseChange K (actualHorizontalResidueH0ToGeneric C E k V hV hj ha) :=
  ResidueNativeDetCoordinates.isBaseChange_of_chart _
    (actualHorizontalResidueH0ToGeneric_injective C E k V hV hj ha)
    (actualHorizontalResidueH0Image_isLattice C E k V hV hj ha).span_eq_top

/-- Native K-tensor H0 is identified with SAME original generic field by
its concrete geometric coefficient/J map,not an unrelated field isomorphism. -/
def actualHorizontalResidueH0GenericEquiv :
    (K ⊗[𝓞 K] actualHorizontalResidueH0 C E) ≃ₗ[K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  (actualHorizontalResidueH0_isBaseChange C E k V hV hj ha).equiv

/-- Exact whole-map normalization on every literal native H0 tensor. -/
theorem actualHorizontalResidueH0GenericEquiv_tmul (a : K) (w : actualHorizontalResidueH0 C E) :
    actualHorizontalResidueH0GenericEquiv C E k V hV hj ha (a ⊗ₜ[𝓞 K] w) =
      a • actualHorizontalResidueH0ToGeneric C E k V hV hj ha w :=
  IsBaseChange.equiv_tmul _ a w

/-- The original canonical native determinant carrier is mapped to the
LITERAL original residue H0 image,with no frame scalar. -/
theorem actualHorizontalResidueH0GenericEquiv_canLattice :
    (canLattice (𝓞 K) K (actualHorizontalResidueH0 C E)).map
      ((actualHorizontalResidueH0GenericEquiv C E k V hV hj ha).toLinearMap.restrictScalars (𝓞 K)) =
      actualHorizontalResidueH0Image C E k V hV hj ha := by
  unfold actualHorizontalResidueH0Image
  ext z
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,by simpa only [one_smul] using
      (actualHorizontalResidueH0GenericEquiv_tmul C E k V hV hj ha 1 w).symm⟩
  · rintro ⟨w,rfl⟩
    refine ⟨1 ⊗ₜ[𝓞 K] w,⟨w,rfl⟩,?_⟩
    simpa only [one_smul] using actualHorizontalResidueH0GenericEquiv_tmul C E k V hV hj ha 1 w

abbrev actualHorizontalUnitH0 :=
  HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0

omit [IsIntegral E.D] in
private theorem actualUnitLine : LocallyRankOne (SheafOfModules.unit E.D.ringCatSheaf) :=
  fun _ => ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : E.D.Opens).ι⟩⟩

omit [IsIntegral E.D] in
/-- Finiteness of actual native unit H0 uses ONLY finite Cartier support. -/
theorem actualHorizontalUnitH0_finite : Module.Finite (𝓞 K) (actualHorizontalUnitH0 C E) :=
  cartierLineH0_finite E _ (actualUnitLine C E)

/-- Literal original unit H0-to-Γ(E,O),with SAME arithmetic scalar action. -/
def actualHorizontalUnitH0SectionsEquiv : actualHorizontalUnitH0 C E ≃ₗ[𝓞 K] Γ(E.D,⊤) := by
  letI := (baseHom (E.ι ≫ C.f)).toAlgebra
  exact (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    (SheafOfModules.unit E.D.ringCatSheaf)).trans
      (((rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf,⊤)).trans
        ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl)).restrictScalars (𝓞 K))

/-- The original native unit determinant recipe,with finite-support
finiteness produced directly. It retains the original possibly nontrivial lattice. -/
def actualHorizontalUnitH0DetData : IntegralDeterminantData (𝓞 K) K (actualHorizontalUnitH0 C E) := by
  letI := actualHorizontalUnitH0_finite C E
  exact acyclicDeterminantData K _

/-- Actual unit H0 K-base change,normalized through literal H0 sections. -/
def actualHorizontalUnitH0GenericEquiv :
    (K ⊗[𝓞 K] actualHorizontalUnitH0 C E) ≃ₗ[K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E := by
  letI := actualHorizontalUnitH0_finite C E
  exact baseChangeEquiv (K := K) (actualHorizontalUnitH0SectionsEquiv C E)

omit [IsIntegral E.D] in
/-- Whole-map unit normalization on every native tensor. -/
theorem actualHorizontalUnitH0GenericEquiv_tmul (a : K) (w : actualHorizontalUnitH0 C E) :
    actualHorizontalUnitH0GenericEquiv C E (a ⊗ₜ[𝓞 K] w) =
      a ⊗ₜ[𝓞 K] actualHorizontalUnitH0SectionsEquiv C E w := by
  simp [actualHorizontalUnitH0GenericEquiv,baseChangeEquiv]

omit [IsIntegral E.D] in
/-- Literal original unit determinant carrier becomes SAME global original
coordinate-order image in the original generic field. -/
theorem actualHorizontalUnitH0GenericEquiv_canLattice :
    (canLattice (𝓞 K) K (actualHorizontalUnitH0 C E)).map
      ((actualHorizontalUnitH0GenericEquiv C E).toLinearMap.restrictScalars (𝓞 K)) =
    (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule := by
  change _ = canLattice (𝓞 K) K Γ(E.D,⊤)
  exact canLattice_map_baseChangeEquiv (actualHorizontalUnitH0SectionsEquiv C E)

/-- SAME native residue determinant lattice in its actual geometric generic frame. -/
theorem actualHorizontalResidueH0DetData_coordinates :
    detIdeal ((actualHorizontalResidueH0DetData C E).basis.map
      (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha))
      (actualHorizontalResidueH0Image C E k V hV hj ha) =
        ((actualHorizontalResidueH0DetData C E).lattice : Submodule (𝓞 K) K) := by
  rw [← actualHorizontalResidueH0GenericEquiv_canLattice C E k V hV hj ha,
    detIdeal_map_basis, ← (actualHorizontalResidueH0DetData C E).lattice_eq]

omit [IsIntegral E.D] in
/-- SAME native unit determinant lattice in the actual original order frame. -/
theorem actualHorizontalUnitH0DetData_coordinates :
    detIdeal ((actualHorizontalUnitH0DetData C E).basis.map
      (actualHorizontalUnitH0GenericEquiv C E))
      (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule =
        ((actualHorizontalUnitH0DetData C E).lattice : Submodule (𝓞 K) K) := by
  rw [← actualHorizontalUnitH0GenericEquiv_canLattice C E,
    detIdeal_map_basis, ← (actualHorizontalUnitH0DetData C E).lattice_eq]

end ArithCoh.Faltings.RiemannRochConstruction
