import FaltingsRROriginalCartierCoefficientCoverage
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! SOURCE ONLY / UNCOMPILED. The coefficient square for the ORIGINAL
common-right primal matrix, and its actual mapping cone. The square is proved
on pure tensors by its literal finite matrix sum. The cone map uses Mathlib's
additive-functor/cone comparison, followed by the strict-square cone map.
Only the three cone components needed for H0 are used for coverage. No full
total tensor equivalence, replacement resolution, or homotopy is selected. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex HomComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Projective
open ArithCoh.CechSys ArithCoh.Laurent
open scoped Classical TensorProduct BigOperators
local macro "cartierConeCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConeCoverage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientCoverage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cartierConePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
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
local notation "a" => originalCartierCommonPrimalCoefficientMap C E σ
local notation "b" => originalCartierUnitPrimalCoefficientMap C E σ
local notation "rσ" => originalCartierTotalPrimalArrow C E σ
local notation "ρ" => (cartierConeCoefficient% cartierCoefficientAmb) (R := R) (S := ℂ)

/-- The original arithmetic common-to-unit matrix, before applying σ. -/
abbrev originalCartierArithmeticPrimalArrow := (rPoly).primalTotalMap
local notation "r" => originalCartierArithmeticPrimalArrow C E

/-- The actual Data29 matrix has precisely the scalar-extended entries.
Both rank tests and both finite summation ranges are unchanged. -/
private theorem originalCartierCommonRight_column_coefficients (x : Amb R C.dimension) :
    ρ ((rPoly).columnMap x) = (rPolyσ).columnMap (ρ x) := by
  funext j l
  change (cartierConeCoefficient% cartierCoefficientCochain)
      ((rPoly).columnMap x j l) = (rPolyσ).columnMap (ρ x) j l
  rw [PolyDataHom.columnMap_apply, PolyDataHom.columnMap_apply]
  change (cartierConeCoefficient% cartierCoefficientCochain)
      (if l < (P).rank j then
        ∑ t ∈ Finset.range ((Q).rank j), mulCochain ((rPoly).mat j l t) (x j t)
      else 0) =
    if l < (P).rank j then
      ∑ t ∈ Finset.range ((Q).rank j),
        mulCochain ((cartierConeCoefficient% cartierCoefficientLaurent)
          (toLaurentAlg ((rPoly).mat j l t))) (ρ x j t)
    else 0
  split_ifs
  · simp only [map_sum, cartierConeCoefficient% cartierCoefficientCochain_mul,
      cartierConeCoefficient% cartierCoefficientAmb, LinearMap.pi_apply,
      LinearMap.comp_apply, ev_apply]
  · exact map_zero _

private theorem originalCartierCommonRight_term_coefficients
    (k : ℤ) (x : (totT R C.dimension Q (allSlots Q) (allSlots_ok Q)).X k) :
    (cartierConeCoefficient% cartierCoefficientTerm) (S := ℂ) P k ((r).f k x) =
      (rσ).f k ((cartierConeCoefficient% cartierCoefficientTerm) (S := ℂ) Q k x) := by
  apply Subtype.ext
  exact originalCartierCommonRight_column_coefficients C E σ x.val

/-- The strict original common-right coefficient square. There is no supplied
square or homotopy: the proof reads the original matrices on pure tensors. -/
@[reassoc] theorem originalCartierPrimalCoefficientSquare :
    (BC).map r ≫ b = a ≫ rσ := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro z x
  change (cartierConeCoverage% cartierCoefficientDegreeMap) P k
      ((H).map ((r).f k) (z ⊗ₜ[R] x)) =
    (rσ).f k ((cartierConeCoverage% cartierCoefficientDegreeMap) Q k (z ⊗ₜ[R] x))
  rw [ModuleCat.ExtendScalars.map_tmul]
  simp only [cartierConeCoverage% cartierCoefficientDegreeMap,
    cartierConeCoefficient% cartierExtendFinite_tmul, map_smul,
    originalCartierCommonRight_term_coefficients]

/-- The strict-square cone map after scalar extension of the arithmetic arrow. -/
def originalCartierPrimalCoefficientConeMap :
    mappingCone ((BC).map r) ⟶ originalCartierTotalPrimalCone C E σ :=
  mappingCone.map ((BC).map r) rσ a b (originalCartierPrimalCoefficientSquare C E σ)

/-- The actual scalar extension of the ORIGINAL arithmetic cone. Mathlib's
canonical additive-functor comparison is retained as the first factor. -/
def originalCartierPrimalConeCoefficients :
    (BC).obj (mappingCone r) ⟶ originalCartierTotalPrimalCone C E σ :=
  (mappingCone.mapHomologicalComplexIso r H).hom ≫
    originalCartierPrimalCoefficientConeMap C E σ

/-- On the original augmentation's second summand, the cone map is literally
the unit coefficient map. This is the strict input needed by the quotient. -/
@[reassoc] theorem originalCartierPrimalConeCoefficients_inr :
    (BC).map (mappingCone.inr r) ≫ originalCartierPrimalConeCoefficients C E σ =
      b ≫ mappingCone.inr rσ := by
  unfold originalCartierPrimalConeCoefficients
  rw [← Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap ((BC).map r) rσ a b
    (originalCartierPrimalCoefficientSquare C E σ)).comm₂

/-- Scalar extension and the strict square preserve the original cone's
minus-first-projection boundary, with the shift comparison still explicit. -/
@[reassoc] theorem originalCartierPrimalConeCoefficients_boundary :
    originalCartierPrimalConeCoefficients C E σ ≫ (mappingCone.triangle rσ).mor₃ =
      (BC).map (mappingCone.triangle r).mor₃ ≫
        ((BC).commShiftIso (1 : ℤ)).hom.app
          (totT R C.dimension Q (allSlots Q) (allSlots_ok Q)).complex ≫ a⟦(1 : ℤ)⟧' := by
  unfold originalCartierPrimalConeCoefficients originalCartierPrimalCoefficientConeMap
  rw [Category.assoc, (mappingCone.triangleMap ((BC).map r) rσ a b
    (originalCartierPrimalCoefficientSquare C E σ)).comm₃,
    ← Category.assoc, ← mappingCone.map_δ]

/-- A component inverse only. The existing finite-window coefficient coverage
supplies exactly the two diagonal entries a[k+1] and b[k]; there is no new
full-total tensor isomorphism. -/
private def originalCartierPrimalCoefficientConeDegreeIso (k : ℤ) :
    (mappingCone ((BC).map r)).X k ≅ (originalCartierTotalPrimalCone C E σ).X k := by
  letI : IsIso ((a).f (k+1)) := (ConcreteCategory.isIso_iff_bijective _).2
    ((cartierConeCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) Q (k+1))
  letI : IsIso ((b).f k) := (ConcreteCategory.isIso_iff_bijective _).2
    ((cartierConeCoverage% cartierCoefficientDegreeMap_bijective) (S := ℂ) P k)
  refine
    { hom := (originalCartierPrimalCoefficientConeMap C E σ).f k
      inv := (mappingCone.fst rσ).1.v k (k+1) rfl ≫ inv ((a).f (k+1)) ≫
          (mappingCone.inl ((BC).map r)).v (k+1) k (by omega) +
        (mappingCone.snd rσ).v k k (by omega) ≫ inv ((b).f k) ≫
          (mappingCone.inr ((BC).map r)).f k
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · simp [mappingCone.ext_from_iff ((BC).map r) (k+1) k rfl,
      originalCartierPrimalCoefficientConeMap, mappingCone.map,
      Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
  · simp [mappingCone.ext_from_iff rσ (k+1) k rfl,
      originalCartierPrimalCoefficientConeMap, mappingCone.map,
      Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

/-- Coverage at H0 uses only the cone degrees -1,0,1, hence common degrees
0,1,2 and unit degrees -1,0,1 from the already proved coefficient coverage. -/
theorem originalCartierPrimalConeCoefficients_H0 :
    QuasiIsoAt (originalCartierPrimalConeCoefficients C E σ) 0 := by
  have hcomponent (k : ℤ) : IsIso ((originalCartierPrimalConeCoefficients C E σ).f k) := by
    letI : IsIso ((originalCartierPrimalCoefficientConeMap C E σ).f k) :=
      (originalCartierPrimalCoefficientConeDegreeIso C E σ k).isIso_hom
    letI : IsIso (((mappingCone.mapHomologicalComplexIso r H).hom).f k) :=
      (mappingCone.mapHomologicalComplexXIso r H k).isIso_hom
    change IsIso (((mappingCone.mapHomologicalComplexIso r H).hom).f k ≫
      (originalCartierPrimalCoefficientConeMap C E σ).f k)
    infer_instance
  letI := hcomponent (-1)
  letI := hcomponent 0
  letI := hcomponent 1
  rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  letI := ShortComplex.isIso_of_isIso
    ((shortComplexFunctor' (ModuleCat ℂ) (ComplexShape.up ℤ) (-1) 0 1).map
      (originalCartierPrimalConeCoefficients C E σ))
  infer_instance

/-- The actual H0 map is invertible, so subsequent quotient receivers may
pull back arbitrary literal complex cone classes, not only finite lifts. -/
theorem originalCartierPrimalConeCoefficients_homologyMap_isIso :
    IsIso (homologyMap (originalCartierPrimalConeCoefficients C E σ) 0) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1
    (originalCartierPrimalConeCoefficients_H0 C E σ)

end ArithCoh.Faltings.RiemannRochConstruction
