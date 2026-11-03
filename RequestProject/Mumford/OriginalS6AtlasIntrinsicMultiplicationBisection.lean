module

public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicSectionGroupoid
public import RequestProject.Mumford.OriginalS6DivisorFiniteProjectiveNormModules

/-!
# G1.9 — original Cartier multiplication with ONE intrinsic coefficient source

A change of original affine atlas does not change the actual sheaf
  L = (E.ι)^*(omega_C)
or its true tensor square L². The original finite Cartier algebra
B=Gamma(E,O_E) is also fixed.

For every original omega atlas a, the preceding module constructed
ACTUAL B-linear isomorphisms
   i_a : Gamma(E,L)  ≃_B P(a)
   j_a : Gamma(E,L²) ≃_B T(a)
from the original sheaf, while the original geometric chart producer
built the actual B-linear section multiplication
   m_a : P(a) tensor_B P(a) ≃_B T(a).

This file constructs the GENUINE multiplication on INTRINSIC
ORIGINAL sections induced by those source maps:
  μ_a := (i_a tensor i_a) ; m_a ; j_a^(-1)
   : Gamma(E,L) tensor_B Gamma(E,L) ≃_B Gamma(E,L²).

Unlike an arbitrary comparison map, μ_a is the exact existing
chart multiplication transported through the original sheaf isos.

The crucial **bisection** is that the full arbitrary-atlas outer
multiplication square is equivalent to the *single precise equality*
    μ_a = μ_b
of B-linear maps on the SAME original intrinsic modules.
This is proved by cancelling the actual i,j equivalences; no
Picard-class or norm-line comparison enters.

The same equivalence applies to the two genuine OUTER arrows of
the common refinement a→mixed(a,b) and swapped-mixed(a,b)→b.

A later theorem must prove μ_a=μ_b from the naturality of the actual
sheaf tensor product and `chartTensorIso` under restriction/
common refinement (the maps are built using actual sheafification
and `chartSecMul_res`). Do NOT mistake the present exact reduction
for that still-missing geometric proof.

NO Lean compilation, Lake, Actions, or axiom audit. Source candidate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section GeometricMultiplicationComparison

variable {B P T P' T' P₀ T₀ : Type*}
  [CommRing B]
  [AddCommGroup P] [Module B P]
  [AddCommGroup T] [Module B T]
  [AddCommGroup P'] [Module B P']
  [AddCommGroup T'] [Module B T']
  [AddCommGroup P₀] [Module B P₀]
  [AddCommGroup T₀] [Module B T₀]

/-- The exact multiplication transported from a genuine chart
into one intrinsic coefficient model; the map is NOT a
postulated intrinsic multiplication of the sheaf. -/
noncomputable def intrinsicMultiplicationOfChart
    (i : P₀ ≃ₗ[B] P) (j : T₀ ≃ₗ[B] T)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    P₀ ⊗[B] P₀ ≃ₗ[B] T₀ :=
  ((TensorProduct.congr i i).trans m).trans j.symm

/-- The actual chart multiplication can be recovered EXACTLY
from its intrinsic-coefficient version. This is conjugacy,
not an identity of a determinant class. -/
theorem intrinsicMultiplicationOfChart_recover
    (i : P₀ ≃ₗ[B] P) (j : T₀ ≃ₗ[B] T)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    ((TensorProduct.congr i.symm i.symm).trans
      (intrinsicMultiplicationOfChart i j m)).trans j = m := by
  simp only [intrinsicMultiplicationOfChart, ← LinearEquiv.trans_assoc,
    ← TensorProduct.congr_trans]
  simp

/-- EXACT naturality-to-intrinsic-equation direction. If the
genuine chart multiplication square commutes for the two
original sheaf presentations, then their induced multiplication
on the SAME intrinsic section module is equal as B-linear maps. -/
theorem intrinsicMultiplicationOfChart_eq_of_square
    (i : P₀ ≃ₗ[B] P) (j : T₀ ≃ₗ[B] T)
    (i' : P₀ ≃ₗ[B] P') (j' : T₀ ≃ₗ[B] T')
    (m : P ⊗[B] P ≃ₗ[B] T)
    (m' : P' ⊗[B] P' ≃ₗ[B] T')
    (h : m.trans (j.symm.trans j') =
      (TensorProduct.congr (i.symm.trans i') (i.symm.trans i')).trans m') :
    intrinsicMultiplicationOfChart i j m =
      intrinsicMultiplicationOfChart i' j' m' := by
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun h
    ((TensorProduct.congr i i) x)
  simp only [LinearEquiv.trans_apply] at hx
  have hcomp :
      (TensorProduct.congr (i.symm.trans i')
        (i.symm.trans i')) ((TensorProduct.congr i i) x) =
        (TensorProduct.congr i' i') x := by
    rw [← TensorProduct.congr_trans, ← TensorProduct.congr_trans]
    simp
  rw [hcomp] at hx
  apply j'.injective
  simpa only [intrinsicMultiplicationOfChart,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hx

/-- Conversely, if the ACTUAL original section multiplications
obtained through the two chart presentations agree intrinsically,
then the complete original chart multiplication square commutes.
This is the required G1.9 OUTER arrow, not a weaker class equality. -/
theorem intrinsicMultiplicationOfChart_square_of_eq
    (i : P₀ ≃ₗ[B] P) (j : T₀ ≃ₗ[B] T)
    (i' : P₀ ≃ₗ[B] P') (j' : T₀ ≃ₗ[B] T')
    (m : P ⊗[B] P ≃ₗ[B] T)
    (m' : P' ⊗[B] P' ≃ₗ[B] T')
    (h : intrinsicMultiplicationOfChart i j m =
      intrinsicMultiplicationOfChart i' j' m') :
    m.trans (j.symm.trans j') =
      (TensorProduct.congr (i.symm.trans i')
        (i.symm.trans i')).trans m' := by
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun h
    ((TensorProduct.congr i.symm i.symm) x)
  simp only [intrinsicMultiplicationOfChart,
    LinearEquiv.trans_apply] at hx
  have hcomp :
      (TensorProduct.congr i i)
        ((TensorProduct.congr i.symm i.symm) x) = x := by
    rw [← TensorProduct.congr_trans, ← TensorProduct.congr_trans]
    simp
  rw [hcomp] at hx
  have hcomp' :
      (TensorProduct.congr i' i')
        ((TensorProduct.congr i.symm i.symm) x) =
      (TensorProduct.congr (i.symm.trans i')
        (i.symm.trans i')) x := by
    rw [← TensorProduct.congr_trans, ← TensorProduct.congr_trans]
    rfl
  rw [hcomp'] at hx
  apply j'.injective
  simpa only [LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using hx

end GeometricMultiplicationComparison

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The ACTUAL original geometric multiplication transferred to
the ONE fixed intrinsic sheaf-section module on E. All three
maps come from the original Cartier divisor and original omega
dualizing sheaf. -/
noncomputable def originalIntrinsicOmegaMultiplicationByAtlas :
    (originalIntrinsicOmegaSections C E ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSections C E) ≃ₗ[Γ(E.D, ⊤)]
        originalIntrinsicOmegaSquaredSections C E :=
  intrinsicMultiplicationOfChart
    (originalIntrinsicOmegaChartEquiv C E a)
    (originalIntrinsicOmegaSquaredChartEquiv C E a)
    (originalOmegaCoefficientMultiplication C E a)

/-- G1.9 OUTER multiplication square is equivalent to equality
of those TWO actual original intrinsic sheaf multiplications.
No lemma equating their Picard classes would suffice. -/
theorem originalOmegaAtlasMultiplicationSquare_iff_intrinsic :
    (originalOmegaCoefficientMultiplication C E a).trans
        ((originalIntrinsicOmegaSquaredChartEquiv C E a).symm.trans
          (originalIntrinsicOmegaSquaredChartEquiv C E b)) =
      (TensorProduct.congr
        ((originalIntrinsicOmegaChartEquiv C E a).symm.trans
          (originalIntrinsicOmegaChartEquiv C E b))
        ((originalIntrinsicOmegaChartEquiv C E a).symm.trans
          (originalIntrinsicOmegaChartEquiv C E b))).trans
        (originalOmegaCoefficientMultiplication C E b) ↔
      originalIntrinsicOmegaMultiplicationByAtlas C E a =
        originalIntrinsicOmegaMultiplicationByAtlas C E b := by
  constructor
  · exact intrinsicMultiplicationOfChart_eq_of_square
      (originalIntrinsicOmegaChartEquiv C E a)
      (originalIntrinsicOmegaSquaredChartEquiv C E a)
      (originalIntrinsicOmegaChartEquiv C E b)
      (originalIntrinsicOmegaSquaredChartEquiv C E b)
      (originalOmegaCoefficientMultiplication C E a)
      (originalOmegaCoefficientMultiplication C E b)
  · exact intrinsicMultiplicationOfChart_square_of_eq
      (originalIntrinsicOmegaChartEquiv C E a)
      (originalIntrinsicOmegaSquaredChartEquiv C E a)
      (originalIntrinsicOmegaChartEquiv C E b)
      (originalIntrinsicOmegaSquaredChartEquiv C E b)
      (originalOmegaCoefficientMultiplication C E a)
      (originalOmegaCoefficientMultiplication C E b)

/-- In the ACTUAL original a->b chart section notation,
the last theorem is exactly the required B-linear
geometric multiplication naturality obligation. -/
theorem originalOmegaAtlasMultiplicationSquare_iff_fixedSheaf :
    (originalOmegaCoefficientMultiplication C E a).trans
        (originalOmegaSquaredAtlasSectionChange C E a b) =
      (TensorProduct.congr
        (originalOmegaAtlasSectionChange C E a b)
        (originalOmegaAtlasSectionChange C E a b)).trans
        (originalOmegaCoefficientMultiplication C E b) ↔
      originalIntrinsicOmegaMultiplicationByAtlas C E a =
        originalIntrinsicOmegaMultiplicationByAtlas C E b := by
  rw [originalOmegaAtlasSectionChange_eq_intrinsic C E a b,
      originalOmegaSquaredAtlasSectionChange_eq_intrinsic C E a b]
  exact originalOmegaAtlasMultiplicationSquare_iff_intrinsic C E a b

end ArithCoh.Mumford.OriginalS6Divisor
