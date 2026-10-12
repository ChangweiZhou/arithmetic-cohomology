import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInsertion
import RequestProject.DRR.InsertionMaps.SubmoduleFiltration

/-!
# Original universal ordered double divisor: both affine exact filtrations

The actual complex-fibre family has base B = X_C × X_C and total
T = X_C × B.  Its two tautological closed sections s1,s2 : B ⟶ T
produce the genuine global ideal-sheaf product

    I_D = ker(s1) * ker(s2).

This file specializes the existing generic determinant-filtration
exact-row machinery to the ORIGINAL affine section rings Gamma(U,O_T),
using the actual ideals of those two geometric sections.  On EVERY
affine open U of the real total scheme T, including opens meeting the
diagonal, the intermediate ideal flags are

    I1(U) I2(U) ⊆ I1(U) ⊆ Gamma(U,O_T)
    I1(U) I2(U) ⊆ I2(U) ⊆ Gamma(U,O_T).

Consequently the four exact rows and the commuting filtration square
exist in either insertion order.  The middle exact quotient row is
precisely the original affine

    0 → I1/(I1 I2) → O_T/(I1 I2) → O_T/I1 → 0

(and its reversal).  No independent abstract ideals or arbitrary
exactness hypotheses are introduced; the input ideals are those of
the ACTUAL original ordered complex-curve family.

IMPORTANT FRONTIER: these are exact rows of modules over each
Gamma(U,O_T).  To deduce D→B is finite flat of degree two, the
next work must identify I1/(I1 I2) with (s2)_*(s2^* I1),
prove I1 invertible from smooth relative Cartier-section geometry,
push forward along the finite map, then locally split the line
extension over O_B.  No finite-flatness or global determinant
isometry is claimed here.

Source-only mathematical iteration, no Lean compilation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The REAL first tautological section ideal on a chosen genuine
affine open of the original relative total curve T. -/
abbrev complexFibreOriginalOrderedAffineFirstIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U

/-- The REAL second tautological section ideal on the same
original relative total-space affine open. -/
abbrev complexFibreOriginalOrderedAffineSecondIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U

/-- The REAL global doubled-point ideal sheaf evaluated on an
actual affine open of T, not a synthetic quadratic coordinate ring. -/
abbrev complexFibreOriginalOrderedAffineDoubleIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleIdeal C σ).ideal U

/-- The source-defined global ideal really is the product of the
actual two section ideals on each original affine open. -/
theorem complexFibreOriginalOrderedAffineDouble_eq_mul
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ U =
      complexFibreOriginalOrderedAffineFirstIdeal C σ U *
        complexFibreOriginalOrderedAffineSecondIdeal C σ U :=
  complexFibreOriginalOrderedDoubleIdeal_affine C σ U

/-- Genuine first intermediate inclusion I1 I2 ⊆ I1, without any
disjointness hypothesis (hence still valid on the diagonal). -/
theorem complexFibreOriginalOrderedAffineDouble_le_first
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ U ≤
      complexFibreOriginalOrderedAffineFirstIdeal C σ U := by
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul]
  exact Ideal.mul_le_right

/-- Genuine second intermediate inclusion I1 I2 ⊆ I2. -/
theorem complexFibreOriginalOrderedAffineDouble_le_second
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ U ≤
      complexFibreOriginalOrderedAffineSecondIdeal C σ U := by
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul]
  exact Ideal.mul_le_left

/-- Both filtration orders have the SAME actual total ideal,
because the original global doubled-point scheme was defined
by the product of genuine section ideals. -/
theorem complexFibreOriginalOrderedAffineDouble_eq_mul_swap
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ U =
      complexFibreOriginalOrderedAffineSecondIdeal C σ U *
        complexFibreOriginalOrderedAffineFirstIdeal C σ U := by
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul, mul_comm]

/-- The ORIGINAL first quotient row:
I1/(I1 I2) ↪ O_T/(I1 I2) → O_T/I1,
with the maps and exactness constructed by the existing
submodule-quotient theorem. -/
noncomputable def complexFibreOriginalOrderedAffineFirstQuotientRow
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    let A : Submodule R R :=
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U
    let B : Submodule R R :=
      complexFibreOriginalOrderedAffineFirstIdeal C σ U
    ExactRow R (B ⧸ SubmoduleFiltration.inside A B) (R ⧸ A) (R ⧸ B) :=
  SubmoduleFiltration.quotientRow
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_first C σ U)

/-- The ORIGINAL reverse quotient row:
I2/(I1 I2) ↪ O_T/(I1 I2) → O_T/I2. -/
noncomputable def complexFibreOriginalOrderedAffineSecondQuotientRow
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    let A : Submodule R R :=
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U
    let B : Submodule R R :=
      complexFibreOriginalOrderedAffineSecondIdeal C σ U
    ExactRow R (B ⧸ SubmoduleFiltration.inside A B) (R ⧸ A) (R ⧸ B) :=
  SubmoduleFiltration.quotientRow
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_second C σ U)

/-- Four actual affine exact rows form the full original
FIRST-order filtration square, including the cokernel row.
No determinant-coherence identity is used as an assumption. -/
noncomputable def complexFibreOriginalOrderedAffineFirstFiltrationSquare
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    let A : Submodule R R :=
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U
    let B : Submodule R R :=
      complexFibreOriginalOrderedAffineFirstIdeal C σ U
    let h : A ≤ B :=
      complexFibreOriginalOrderedAffineDouble_le_first C σ U
    FiltrationSquare
      (SubmoduleFiltration.smallRow A B h)
      (submoduleExactRow B)
      (SubmoduleFiltration.quotientRow A B h)
      (submoduleExactRow A) :=
  SubmoduleFiltration.square
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_first C σ U)

/-- The same actual original universal divisor supplies the
reverse-order exact filtration square, including collision. -/
noncomputable def complexFibreOriginalOrderedAffineSecondFiltrationSquare
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    let A : Submodule R R :=
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U
    let B : Submodule R R :=
      complexFibreOriginalOrderedAffineSecondIdeal C σ U
    let h : A ≤ B :=
      complexFibreOriginalOrderedAffineDouble_le_second C σ U
    FiltrationSquare
      (SubmoduleFiltration.smallRow A B h)
      (submoduleExactRow B)
      (SubmoduleFiltration.quotientRow A B h)
      (submoduleExactRow A) :=
  SubmoduleFiltration.square
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_second C σ U)

end ArithCoh.Archimedean
