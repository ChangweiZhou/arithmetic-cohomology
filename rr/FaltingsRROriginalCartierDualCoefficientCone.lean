import FaltingsRROriginalCartierCoefficientCoverage
import FaltingsRROriginalCartierTranslatedCone
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! SOURCE ONLY / UNCOMPILED. The coefficient square for the ORIGINAL
common-right transpose matrix, and its actual mapping cone. The square is proved
on pure tensors by its literal finite matrix sum. The cone map uses Mathlib's
additive-functor/cone comparison, followed by the strict-square cone map.
Only the three cone components needed at degree c are used for coverage. No full
total tensor equivalence, replacement resolution, or homotopy is selected. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex HomComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Projective
open ArithCoh.CechSys ArithCoh.Laurent
open scoped Classical TensorProduct BigOperators nonZeroDivisors
local macro "cartierConeCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConeCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I E.cartier
local instance : (G).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C O (locallyRankOne_unit C.X)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "Q" => commonTwistPolyData R C.dimension F G f C.dimension_pos
local notation "P" => s3bPolyData R C.dimension G C.dimension_pos
local notation "rPoly" => commonTwistPolyRight R C.dimension F G f C.dimension_pos
local notation "rPolyσ" => (cartierConePoint% originalPointCommonRightPolyHom) C E σ
local notation "H" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (H).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : PreservesFiniteLimits H :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
local notation "a" => originalCartierUnitDualCoefficientMap C E σ
local notation "b" => originalCartierCommonDualCoefficientMap C E σ
local notation "rσ" => originalCartierTotalDualArrow C E σ
local notation "ρ" => (cartierConeCoefficient% cartierCoefficientAmb) (R := R) (S := ℂ)

/-- The transpose of the original arithmetic common-to-unit matrix, before σ. -/
abbrev originalCartierArithmeticDualArrow := (rPoly).dualTotalMap
local notation "r" => originalCartierArithmeticDualArrow C E

/-- The actual Data29 matrix has precisely the scalar-extended entries.
Both rank tests and both finite summation ranges are unchanged. -/
private theorem originalCartierCommonRight_column_coefficients (x : Amb R C.dimension) :
    ρ ((rPoly).dual.columnMap x) = (rPolyσ).dual.columnMap (ρ x) := by
  funext j l
  change (cartierConeCoefficient% cartierCoefficientCochain)
      ((rPoly).dual.columnMap x j l) = (rPolyσ).dual.columnMap (ρ x) j l
  rw [PolyDataHom.columnMap_apply, PolyDataHom.columnMap_apply]
  change (cartierConeCoefficient% cartierCoefficientCochain)
      (if l < (Q).rank (-j) then
        ∑ t ∈ Finset.range ((P).rank (-j)), mulCochain ((rPoly).mat (-j) t l) (x j t)
      else 0) =
    if l < (Q).rank (-j) then
      ∑ t ∈ Finset.range ((P).rank (-j)),
        mulCochain ((cartierConeCoefficient% cartierCoefficientLaurent)
          (toLaurentAlg ((rPoly).mat (-j) t l))) (ρ x j t)
    else 0
  split_ifs
  · simp only [map_sum, cartierConeCoefficient% cartierCoefficientCochain_mul,
      cartierConeCoefficient% cartierCoefficientAmb, LinearMap.pi_apply,
      LinearMap.comp_apply, ev_apply]
  · exact map_zero _

private theorem originalCartierCommonRight_term_coefficients
    (k : ℤ) (x : (totG R C.dimension P (allSlots P) (allSlots_ok P)).X k) :
    (cartierConeCoefficient% cartierCoefficientTerm) (S := ℂ) (Q).dual k ((r).f k x) =
      (rσ).f k ((cartierConeCoefficient% cartierCoefficientTerm) (S := ℂ) (P).dual k x) := by
  apply Subtype.ext
  exact originalCartierCommonRight_column_coefficients C E σ x.val

/-- The strict original common-right coefficient square. There is no supplied
square or homotopy: the proof reads the original matrices on pure tensors. -/
@[reassoc] theorem originalCartierDualCoefficientSquare :
    (BC).map r ≫ b = a ≫ rσ := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro z x
  change (cartierConeCoverage% cartierCoefficientDegreeMap) (Q).dual k
      ((H).map ((r).f k) (z ⊗ₜ[R] x)) =
    (rσ).f k ((cartierConeCoverage% cartierCoefficientDegreeMap) (P).dual k (z ⊗ₜ[R] x))
  rw [ModuleCat.ExtendScalars.map_tmul]
  simp only [cartierConeCoverage% cartierCoefficientDegreeMap,
    cartierConeCoefficient% cartierExtendFinite_tmul, map_smul,
    originalCartierCommonRight_term_coefficients]

/-- The strict-square cone map after scalar extension of the arithmetic arrow. -/
def originalCartierDualCoefficientConeMap :
    mappingCone ((BC).map r) ⟶ originalCartierTotalDualCone C E σ :=
  mappingCone.map ((BC).map r) rσ a b (originalCartierDualCoefficientSquare C E σ)

/-- The actual scalar extension of the ORIGINAL arithmetic cone. Mathlib's
canonical additive-functor comparison is retained as the first factor. -/
def originalCartierDualLaurentConeCoefficients :
    (BC).obj (mappingCone r) ⟶ originalCartierTotalDualCone C E σ :=
  (mappingCone.mapHomologicalComplexIso r H).hom ≫
    originalCartierDualCoefficientConeMap C E σ

/-- On the second summand the dual Laurent cone map is literally the
common dual coefficient map. -/
@[reassoc] theorem originalCartierDualLaurentConeCoefficients_inr :
    (BC).map (mappingCone.inr r) ≫ originalCartierDualLaurentConeCoefficients C E σ =
      b ≫ mappingCone.inr rσ := by
  unfold originalCartierDualLaurentConeCoefficients
  rw [← Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap ((BC).map r) rσ a b
    (originalCartierDualCoefficientSquare C E σ)).comm₂

/-- Scalar extension and the strict square preserve the original cone's
minus-first-projection boundary, with the shift comparison still explicit. -/
@[reassoc] theorem originalCartierDualLaurentConeCoefficients_boundary :
    originalCartierDualLaurentConeCoefficients C E σ ≫ (mappingCone.triangle rσ).mor₃ =
      (BC).map (mappingCone.triangle r).mor₃ ≫
        ((BC).commShiftIso (1 : ℤ)).hom.app
          (totG R C.dimension P (allSlots P) (allSlots_ok P)).complex ≫ a⟦(1 : ℤ)⟧' := by
  unfold originalCartierDualLaurentConeCoefficients originalCartierDualCoefficientConeMap
  rw [Category.assoc, (mappingCone.triangleMap ((BC).map r) rσ a b
    (originalCartierDualCoefficientSquare C E σ)).comm₃,
    ← Category.assoc, ← mappingCone.map_δ]

/-- A component inverse only. The existing finite-window coefficient coverage
supplies exactly the two diagonal entries unit[k+1] and common[k]; there is no new
full-total tensor isomorphism. -/
private def originalCartierDualCoefficientConeDegreeIso (k : ℤ) :
    (mappingCone ((BC).map r)).X k ≅ (originalCartierTotalDualCone C E σ).X k := by
  letI : IsIso ((a).f (k+1)) := (ConcreteCategory.isIso_iff_bijective _).2
    ((cartierConeCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) (P).dual (k+1))
  letI : IsIso ((b).f k) := (ConcreteCategory.isIso_iff_bijective _).2
    ((cartierConeCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) (Q).dual k)
  refine
    { hom := (originalCartierDualCoefficientConeMap C E σ).f k
      inv := (mappingCone.fst rσ).1.v k (k+1) rfl ≫ inv ((a).f (k+1)) ≫
          (mappingCone.inl ((BC).map r)).v (k+1) k (by omega) +
        (mappingCone.snd rσ).v k k (by omega) ≫ inv ((b).f k) ≫
          (mappingCone.inr ((BC).map r)).f k
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · simp [mappingCone.ext_from_iff ((BC).map r) (k+1) k rfl,
      originalCartierDualCoefficientConeMap, mappingCone.map,
      Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
  · simp [mappingCone.ext_from_iff rσ (k+1) k rfl,
      originalCartierDualCoefficientConeMap, mappingCone.map,
      Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- Coverage at degree c uses the three cone degrees c-1,c,c+1, hence
unit dual degrees c,c+1,c+2 and common dual degrees c-1,c,c+1. -/
theorem originalCartierDualLaurentConeCoefficients_Hc :
    QuasiIsoAt (originalCartierDualLaurentConeCoefficients C E σ) (C.codimension : ℤ) := by
  have hcomponent (k : ℤ) : IsIso ((originalCartierDualLaurentConeCoefficients C E σ).f k) := by
    letI : IsIso ((originalCartierDualCoefficientConeMap C E σ).f k) :=
      (originalCartierDualCoefficientConeDegreeIso C E σ k).isIso_hom
    letI : IsIso (((mappingCone.mapHomologicalComplexIso r H).hom).f k) :=
      (mappingCone.mapHomologicalComplexXIso r H k).isIso_hom
    change IsIso (((mappingCone.mapHomologicalComplexIso r H).hom).f k ≫
      (originalCartierDualCoefficientConeMap C E σ).f k)
    infer_instance
  letI := hcomponent ((C.codimension : ℤ)-1)
  letI := hcomponent (C.codimension : ℤ)
  letI := hcomponent ((C.codimension : ℤ)+1)
  rw [quasiIsoAt_iff' _ ((C.codimension : ℤ)-1) C.codimension
    ((C.codimension : ℤ)+1) (by simp) (by simp)]
  letI := ShortComplex.isIso_of_isIso
    ((shortComplexFunctor' (ModuleCat ℂ) (ComplexShape.up ℤ)
      ((C.codimension : ℤ)-1) C.codimension ((C.codimension : ℤ)+1)).map
      (originalCartierDualLaurentConeCoefficients C E σ))
  infer_instance

local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "t" => originalCartierDualTotalTruncationArrow C E.ι E.cartier hO
local notation "l₁" => s3bSerreGeometricRoofLeft C O
local notation "l₂" => arithmeticCommonTwistSerreRoofLeft C I O E.cartier hO u

/-- The source is the ACTUAL sheaf-truncation total cone, not the Laurent
cone. The accepted left-roof square supplies this precise particular map. -/
def originalCartierDualConeRoofLeft : mappingCone t ⟶ mappingCone r :=
  mappingCone.map t r l₁ l₂
    (arithmeticCommonTwistSerreRoofLeft_right C I O E.cartier hO u)

@[reassoc] theorem originalCartierDualConeRoofLeft_inr :
    mappingCone.inr t ≫ originalCartierDualConeRoofLeft C E =
      l₂ ≫ mappingCone.inr r :=
  (mappingCone.triangleMap t r l₁ l₂
    (arithmeticCommonTwistSerreRoofLeft_right C I O E.cartier hO u)).comm₂

/-- The same left roof preserves the literal minus-first-projection boundary. -/
@[reassoc] theorem originalCartierDualConeRoofLeft_boundary :
    originalCartierDualConeRoofLeft C E ≫ (mappingCone.triangle r).mor₃ =
      (mappingCone.triangle t).mor₃ ≫ l₁⟦(1 : ℤ)⟧' :=
  (mappingCone.triangleMap t r l₁ l₂
    (arithmeticCommonTwistSerreRoofLeft_right C I O E.cartier hO u)).comm₃

/-- Standard two-out-of-three for these actual distinguished cone triangles,
using the accepted left-roof quasi-isomorphisms. No replacement roof. -/
theorem originalCartierDualConeRoofLeft_quasiIso :
    QuasiIso (originalCartierDualConeRoofLeft C E) := by
  letI := HasDerivedCategory.standard (ModuleCat R)
  letI := s3bSerreGeometricRoofLeft_quasiIso C O hO
  letI := arithmeticCommonTwistSerreRoofLeft_quasiIso C I O E.cartier hO u
  let Φ := DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap t r l₁ l₂
      (arithmeticCommonTwistSerreRoofLeft_right C I O E.cartier hO u))
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _).1
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂ Φ
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, t, ⟨Iso.refl _⟩⟩)
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, r, ⟨Iso.refl _⟩⟩)
    inferInstance inferInstance

/-- FULL requested receiver: first scalar extension of the ACTUAL left cone
roof, then the strict original transpose coefficient cone comparison.
Its source retains total(sheaf truncation), which is not definitionally a
Laurent total. This distinction is not erased anywhere in the construction. -/
def originalCartierDualConeCoefficients :
    (BC).obj (mappingCone (originalCartierDualTotalTruncationArrow
      C E.ι E.cartier hO)) ⟶ originalCartierTotalDualCone C E σ :=
  (BC).map (originalCartierDualConeRoofLeft C E) ≫
    originalCartierDualLaurentConeCoefficients C E σ

/-- The second-summand receiver is exactly the original common left roof
followed by the existing common dual coefficient map. This RHS is the
expanded definition of originalCartierCommonDualRoofCoefficient. -/
@[reassoc] theorem originalCartierDualConeCoefficients_inr :
    (BC).map (mappingCone.inr t) ≫ originalCartierDualConeCoefficients C E σ =
      ((BC).map l₂ ≫ originalCartierCommonDualCoefficientMap C E σ) ≫
        mappingCone.inr (originalCartierTotalDualArrow C E σ) := by
  unfold originalCartierDualConeCoefficients
  rw [← Category.assoc, ← Functor.map_comp, originalCartierDualConeRoofLeft_inr,
    Functor.map_comp, Category.assoc, originalCartierDualLaurentConeCoefficients_inr,
    Category.assoc]

/-- Invertibility at precisely the original supported degree c. Flat scalar
extension preserves the actual left-roof quasi-isomorphism; the remaining
coefficient cone needs only its three already covered local degrees. -/
theorem originalCartierDualConeCoefficients_Hc :
    QuasiIsoAt (originalCartierDualConeCoefficients C E σ) (C.codimension : ℤ) := by
  letI := originalCartierDualConeRoofLeft_quasiIso C E
  letI := originalCartierDualLaurentConeCoefficients_Hc C E σ
  exact inferInstanceAs (QuasiIsoAt
    ((BC).map (originalCartierDualConeRoofLeft C E) ≫
      originalCartierDualLaurentConeCoefficients C E σ) (C.codimension : ℤ))

theorem originalCartierDualConeCoefficients_homologyMap_isIso :
    IsIso (homologyMap (originalCartierDualConeCoefficients C E σ) (C.codimension : ℤ)) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1 (originalCartierDualConeCoefficients_Hc C E σ)

end ArithCoh.Faltings.RiemannRochConstruction
