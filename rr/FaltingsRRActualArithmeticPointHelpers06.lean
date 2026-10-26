import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.SerreLambda.ArithmeticLambdaLineData
import FaltingsRRActualIntegralConeExterior
import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualIntegralPointCohomology

/-! CHECKED COMPONENT SOURCE ASSEMBLY. Actual original arithmetic lambda
to original complex HR determinant. The auxiliary cochain inner products
below only select splittings for the EXISTING basis-independent cohomology
determinant map. They are never used as Faltings norms or Haar densities. -/
noncomputable section
set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "ARITHMETIC_POINT before originalFiniteCoordinateCore"

private def originalFiniteCoordinateCore {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) : InnerProductSpace.Core ℂ V := by
  let e := b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  exact {
    inner := fun x y => inner ℂ (e x) (e y)
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y z => by rw [map_smul,inner_smul_left]
    definite := fun x hx => e.injective ((inner_self_eq_zero.mp hx).trans (map_zero e).symm) }

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "M" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
set_option quotPrecheck false in
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
set_option quotPrecheck false in
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
set_option quotPrecheck false in
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
set_option quotPrecheck false in
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
set_option quotPrecheck false in
local notation "d" => complexDifferential (K := K) (M).d
local notation "e₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "e₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "H₀" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 0
local notation "H₁" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 1

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointH0Basis"

private def originalArithmeticPointH0Basis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    Module.Basis (Fin (Module.finrank ℂ H₀)) ℂ (H0 d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  exact
    (Module.finBasis ℂ H₀).map (e₀).symm

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointH1Basis"

private def originalArithmeticPointH1Basis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    Module.Basis (Fin (Module.finrank ℂ H₁)) ℂ (H1 d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  exact
    (Module.finBasis ℂ H₁).map ((e₁).symm.trans (cokernelHarmonicEquiv d))

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointABasis"

private def originalArithmeticPointABasis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    Module.Basis (Fin (Module.finrank ℂ (A d))) ℂ (A d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  exact Module.finBasis ℂ (A d)

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointBBasis"

private def originalArithmeticPointBBasis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    Module.Basis (Fin (Module.finrank ℂ (A d))) ℂ (B d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  exact
    (originalArithmeticPointABasis C L hL σ).map (dA d)

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointRank0"

private theorem originalArithmeticPointRank0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    (p₀).rank = Module.finrank ℂ H₀ + Module.finrank ℂ (A d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  have he := Fintype.card_congr ((complexTermBasis p₀).indexEquiv
    (originalInsertionAdaptedBasis0 d (originalArithmeticPointH0Basis C L hL σ)
      (originalArithmeticPointABasis C L hL σ)))
  simpa only [Fintype.card_fin] using he

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointRank1"

private theorem originalArithmeticPointRank1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    (p₁).rank = Module.finrank ℂ H₁ + Module.finrank ℂ (A d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  have he := Fintype.card_congr ((complexTermBasis p₁).indexEquiv
    (originalInsertionAdaptedBasis1 d (originalArithmeticPointH1Basis C L hL σ)
      (originalArithmeticPointBBasis C L hL σ)))
  simpa only [Fintype.card_fin] using he

#eval IO.eprintln "ARITHMETIC_POINT helper prefix declarations returned"

end ArithCoh.Faltings.RiemannRochConstruction
