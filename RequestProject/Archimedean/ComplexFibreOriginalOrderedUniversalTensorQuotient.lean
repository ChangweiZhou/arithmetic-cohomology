import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineRestrictionSquares
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Canonical frame-independent tensor quotient of the ORIGINAL universal double point

The actual original ordered relative divisor on T=X_C×B is V(I1 I2);
I1 and I2 are the genuine tautological SECTION ideal sheaves and
B is the true ordered base X_C×X_C.

The desired intermediate quotient is
  I1/(I1 I2) ≅ I1 ⊗ (O_T/I2).
Earlier local work uses a regular Cartier equation t for I1,
requiring transition units. The stronger canonical construction
below has no chosen generator.

Pinned Mathlib constructs the linear equivalence
  TensorProduct.tensorQuotEquivQuotSMul:
  M ⊗[R] (R/J) ≃ M/(J • top).
The exact nontrivial identification for an IDEAL I is
  J • (top : Submodule R I) = (I*J).comap I.subtype.
Both inclusions are proved from real ideal multiplication
and the actual subtype embedding I→R, not assumed.

Specializing to I1,I2 on each genuine affine U of T gives
the first- and second-order insertion-quotient equivalences
without a coordinate choice. This is a frame-independent
AFFINE geometric producer and a key step towards actual
sheafification. The remaining task is to carry this
canonical equivalence through the genuine restriction
morphisms, identify the pulled-back section line, and
prove the finite d_*O_D is locally free rank two on B.

Source draft only; NO Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.Archimedean

/-- The ideal product pulled back into the ideal's own
subtype module is exactly its scalar ideal-times-top submodule.
The proof uses the real product-ideal spanning property. -/
theorem idealTimesTop_eq_insideProduct
    (R : Type*) [CommRing R] (I J : Ideal R) :
    J • (⊤ : Submodule R I) =
      SubmoduleFiltration.inside (I * J) I := by
  apply le_antisymm
  · refine Submodule.set_smul_le (J : Set R)
      (⊤ : Submodule R I)
      (SubmoduleFiltration.inside (I * J) I) ?_
    intro j x hj _
    change j * (x : R) ∈ I * J
    exact Ideal.mul_mem_mul_rev x.property hj
  · have hRange :
        I * J ≤
          (J • (⊤ : Submodule R I)).map I.subtype := by
      apply Ideal.mul_le.mpr
      intro r hr s hs
      refine ⟨s • (⟨r, hr⟩ : I), ?_, ?_⟩
      · exact Submodule.mem_set_smul_of_mem_mem
          hs (Submodule.mem_top)
      · change s * r = r * s
        exact mul_comm _ _
    intro x hx
    obtain ⟨y, hy, heq⟩ := hRange hx
    have hxy : x = y := by
      apply Subtype.ext
      exact heq.symm
    rw [hxy]
    exact hy

/-- Canonical frame-independent affine quotient formula,
I ⊗_R (R/J) ≅ I/(I J). Its last quotient is the SAME
inside quotient used by the existing original exact rows. -/
noncomputable def idealTensorQuotientEquivProduct
    (R : Type*) [CommRing R] (I J : Ideal R) :
    (I ⊗[R] (R ⧸ J)) ≃ₗ[R]
      (I ⧸ SubmoduleFiltration.inside (I * J) I) :=
  (TensorProduct.tensorQuotEquivQuotSMul I J).trans
    (Submodule.quotEquivOfEq
      (J • (⊤ : Submodule R I))
      (SubmoduleFiltration.inside (I * J) I)
      (idealTimesTop_eq_insideProduct R I J))

/-- Literal tensor multiplication: the canonical comparison
sends x ⊗ [r] to [r*x], with no Cartier frame. -/
theorem idealTensorQuotientEquivProduct_tmul
    (R : Type*) [CommRing R] (I J : Ideal R)
    (x : I) (r : R) :
    idealTensorQuotientEquivProduct R I J
      (x ⊗ₜ[R] Ideal.Quotient.mk J r) =
      (SubmoduleFiltration.inside (I * J) I).mkQ (r • x) := by
  simp [idealTensorQuotientEquivProduct]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Canonical original FIRST universal intermediate quotient,
with ACTUAL affine section ideals of the two original sections.
It is valid on diagonal and off diagonal with no local generator. -/
noncomputable def complexFibreOriginalOrderedAffineFirstTensorQuotient
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⊗[R]
      (R ⧸ complexFibreOriginalOrderedAffineSecondIdeal C σ U)) ≃ₗ[R]
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) := by
  dsimp only
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul]
  exact idealTensorQuotientEquivProduct
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)

/-- Canonical original SECOND universal intermediate quotient,
also at repeated points, using the same actual product ideal. -/
noncomputable def complexFibreOriginalOrderedAffineSecondTensorQuotient
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let R := Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⊗[R]
      (R ⧸ complexFibreOriginalOrderedAffineFirstIdeal C σ U)) ≃ₗ[R]
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) := by
  dsimp only
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul_swap]
  exact idealTensorQuotientEquivProduct
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)

end ArithCoh.Archimedean
