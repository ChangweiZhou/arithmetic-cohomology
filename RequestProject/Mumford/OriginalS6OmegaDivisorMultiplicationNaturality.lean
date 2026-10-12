module

public import RequestProject.Mumford.OriginalS6OmegaDivisorProductCocycle

/-!
# Original S6 finite-divisor omega multiplication: SAME-COVER B-linear naturality

This is a single concrete geometric input to the existing
`FiniteNormGeometricNaturality.localNormSquareAlongMultiplication_natural`.
There are NO abstract line comparisons or arbitrary Mumford maps in
the hypotheses.

Let E be the actual finite-flat Cartier divisor of the original lci
arithmetic curve C. The genuine dualizing-sheaf common atlas a has TWO
frame families A and B for the SAME sheaf. Swapping the frames keeps
the actual open cover fixed and gives two TRUE coefficient sheaf
presentations of omega|E and omega²|E.

The preceding modules constructed the actual gauge:
  u : P_B ~= P_A,
  w : T_B ~= T_A,
where P is H0(E,omega|E) in chart-section coordinates, T is
H0(E,omega²|E), and the scalar on T is the SQUARE of that on P.

The equality proved here is the FULL ORIGINAL multiplication square:

       P_B tensor_B P_B --m_B--> T_B
              |                    |
            u⊗u                    w
              |                    |
       P_A tensor_B P_A --m_A--> T_A

where `m_A,m_B` are the separately constructed, actual
`originalOmegaChartMultiplication` maps, NOT an artificially
transported multiplication operation.

The proof uses the normalized original chart product-on-pure-tensors
formula and the true whole-section gauge multiplication equality.
It then upgrades equality on pure tensors to an equality of the
ACTUAL B-linear maps. This is exactly the compatible-multiplication
input needed for the LOCAL finite norm determinant comparison.

The full global norm is NOT claimed: this covers only two frames
of the same finite affine cover. Comparing unrelated covers requires
common-refinement naturality; comparing their exterior determinants
to ORIGINAL S6 integral quotient lines and descending the map over
the Dedekind base also remains. Mumford-13 and metric normalization
are separate.

SOURCE-ONLY candidate, no Lean/Lake compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.OriginalFrameSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

private noncomputable def originalMultiplierAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalMultiplierAlgebra C E

/-- A TRUE B-linear isomorphism of the two original omega|E
chart-section coefficient modules. The scalar is exactly the
original geometric sheaf-frame gauge pulled back to E. -/
noncomputable def originalOmegaS6FrameChange :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E
        (swapOriginalOmegaFrames C a))
        (originalOmegaCocycle C E
          (swapOriginalOmegaFrames C a)), ⊤)
      ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤) := by
  exact (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).trans
    ((pullbackFrameChartGaugeEquiv E.ι a.U a.A a.B ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).symm)

/-- The TWO original omega² divisor chart modules change by the
square of the SAME omega unit; the squared cocycles were proved
literally equal to the product cocycles, not only class-equivalent. -/
noncomputable def originalOmegaSquaredS6FrameChange :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E
        (swapOriginalOmegaFrames C a))
        (originalOmegaSquaredCocycle C E
          (swapOriginalOmegaFrames C a)), ⊤)
      ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a), ⊤) := by
  rw [originalOmegaSquaredCocycle_eq_product C E
      (swapOriginalOmegaFrames C a),
    originalOmegaSquaredCocycle_eq_product C E a]
  exact (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).trans
    ((pullbackFrameSquareChartGaugeEquiv E.ι a.U a.A a.B ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) _).symm)

/-- The SAME actual B-linear multiplication of original omega
finite-divisor chart sections commutes with the actual original
frame-gauge change, on a pair of real input sections.

Both multiplication maps were constructed independently from
`originalOmegaChartMultiplication` and the actual pulled-back
dualizing-sheaf cocycles. The equation follows from the whole
compatible-section multiplication square. -/
theorem originalOmegaS6FrameChange_mul
    (s t : RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E
        (swapOriginalOmegaFrames C a))
        (originalOmegaCocycle C E
          (swapOriginalOmegaFrames C a)), ⊤)) :
    originalOmegaSquaredS6FrameChange C E a
      (originalOmegaChartMultiplication C E
        (swapOriginalOmegaFrames C a)
        (s ⊗ₜ[Γ(E.D, ⊤)] t)) =
      originalOmegaChartMultiplication C E a
        (originalOmegaS6FrameChange C E a s ⊗ₜ[Γ(E.D, ⊤)]
          originalOmegaS6FrameChange C E a t) := by
  rw [originalOmegaChartMultiplication_tmul C E
      (swapOriginalOmegaFrames C a) s t,
    originalOmegaChartMultiplication_tmul C E a
      (originalOmegaS6FrameChange C E a s)
      (originalOmegaS6FrameChange C E a t)]
  exact pullbackFrameChartGaugeEquiv_mul E.ι a.U a.A a.B ⊤ s t

/-- The FULL original B-linear multiplication diagram, proved
from equality on all pure chart-section tensors. This is the actual
`hMult` required by the pre-existing normalized local norm-square
naturality theorem, for the SAME-COVER frame-change instance. -/
theorem originalOmegaS6FrameChange_multiplication_square :
    (originalOmegaChartMultiplication C E
      (swapOriginalOmegaFrames C a)).trans
        (originalOmegaSquaredS6FrameChange C E a) =
    (TensorProduct.congr
        (originalOmegaS6FrameChange C E a)
        (originalOmegaS6FrameChange C E a)).trans
          (originalOmegaChartMultiplication C E a) := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul s t =>
      exact originalOmegaS6FrameChange_mul C E a s t

end ArithCoh.Mumford.OriginalS6Divisor
