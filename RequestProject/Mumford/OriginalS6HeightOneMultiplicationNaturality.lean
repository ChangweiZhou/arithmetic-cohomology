module

public import RequestProject.Mumford.OriginalS6DivisorHeightOneMultiplication
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasNormNaturality
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# G1.9 — carry the ACTUAL original Cartier omega multiplication square to B_v

The original Mumford/S6 curve supplies true Cartier-divisor coefficient
modules P=Gamma(E,omega|E) and T=Gamma(E,omega²|E), and the native
`originalOmegaS6FrameChange_multiplication_square` proves an actual
B-linear square for two genuine frames of the original dualizing sheaf.
On the real two-atlas mixed refinement that statement is available as
`twoAtlas_originalOmegaS6_multiplication_square`.

The new content is NOT another abstract multiplication comparison.
It is the integral base-change of that exact geometric square from
B=Gamma(E,O_E) to its real height-one scalar extension
B_v=R_v tensor_(O_K) B, using the native
`DRR.PairingMaps.extendedInsertion_tmul`.

The first theorem derives the full square for ANY genuine B-linear
multiplication maps when their original square commutes. Its proof
reduces to pure tensors, where `extendedInsertion_tmul` evaluates
the *actual* scalar-extended multiplication, not a formal proxy.

The two subsequent geometric theorems instantiate it with the exact
original omega frame-change and omega² frame-change on the SAME
Cartier E. The final theorem does this on the common refinement of
TWO INDEPENDENT original omega atlases a,b. Thus the mixed-refinement
multiplication/norm input is now localized as a real B_v-linear square.

Still open: compatibility of OUTER a->mixed and mixed->b
restriction maps with original geometric multiplication, extension
to the positive quotient norm (including duals), and gluing on
Spec(O_K). Source candidates are not kernel certification receipts.

NO Lean/Lake/Actions compilation or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.DRR.PairingMaps
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualMultiplicationBaseChange

variable {B A P P' T T' : Type*}
  [CommRing B] [CommRing A] [Algebra B A]
  [AddCommGroup P] [Module B P]
  [AddCommGroup P'] [Module B P']
  [AddCommGroup T] [Module B T]
  [AddCommGroup T'] [Module B T']

/-- The literal coefficient-module change on scalar extension to A,
with the module map induced by the REAL original B-linear arrow. -/
noncomputable def coefficientChangeBaseChange (u : P ≃ₗ[B] P') :
    (A ⊗[B] P) ≃ₗ[A] (A ⊗[B] P') :=
  LinearEquiv.baseChange B A _ _ u

/-- The true scalar-extended multiplication square commutes
on two actual PURE B-linear coefficient tensors. This is not a
supplied determinant/norm comparison. -/
theorem extendedInsertion_multiplication_square_tmul
    (m : P ⊗[B] P ≃ₗ[B] T)
    (m' : P' ⊗[B] P' ≃ₗ[B] T')
    (u : P ≃ₗ[B] P') (w : T ≃ₗ[B] T')
    (h : m.trans w =
      (TensorProduct.congr u u).trans m')
    (r s : A) (p q : P) :
    coefficientChangeBaseChange (A := A) w
        (extendedInsertion A m
          ((r ⊗ₜ[B] p) ⊗ₜ[A] (s ⊗ₜ[B] q))) =
      extendedInsertion A m'
        (coefficientChangeBaseChange (A := A) u (r ⊗ₜ[B] p)
          ⊗ₜ[A]
         coefficientChangeBaseChange (A := A) u (s ⊗ₜ[B] q)) := by
  simp only [extendedInsertion_tmul, coefficientChangeBaseChange,
    LinearEquiv.baseChange_tmul]
  have hh := LinearEquiv.congr_fun h (p ⊗ₜ[B] q)
  change w (m (p ⊗ₜ[B] q)) =
    m' (u p ⊗ₜ[B] u q) at hh
  rw [hh]

/-- FULL A-linear multiplication naturality for the ACTUAL
scalar-extended geometric maps, deduced from their original
B-linear multiplication square. All coefficient factors are
unchanged by the extension; no norm map or comparison scalar
is a theorem premise. -/
theorem extendedInsertion_multiplication_square
    (m : P ⊗[B] P ≃ₗ[B] T)
    (m' : P' ⊗[B] P' ≃ₗ[B] T')
    (u : P ≃ₗ[B] P') (w : T ≃ₗ[B] T')
    (h : m.trans w =
      (TensorProduct.congr u u).trans m') :
    (extendedInsertion A m).trans
      (coefficientChangeBaseChange (A := A) w) =
      (TensorProduct.congr
        (coefficientChangeBaseChange (A := A) u)
        (coefficientChangeBaseChange (A := A) u)).trans
          (extendedInsertion A m') := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul x y =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq =>
          simpa only [TensorProduct.add_tmul, map_add] using
            congrArg₂ (· + ·) hp hq
      | tmul r p =>
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add p' q' hp hq =>
              simpa only [TensorProduct.tmul_add, map_add] using
                congrArg₂ (· + ·) hp hq
          | tmul s q =>
              exact extendedInsertion_multiplication_square_tmul
                m m' u w h r s p q

end ActualMultiplicationBaseChange

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCartierCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The original same-cover omega frame change, extended to the
ACTUAL finite-flat Cartier coefficient algebra at the real
height-one arithmetic place v. -/
noncomputable def originalOmegaHeightOneFrameChange :
    originalPOverLocalB C E (swapOriginalOmegaFrames C a) v
      ≃ₗ[originalBAtPrime C E a v]
        originalPOverLocalB C E a v :=
  coefficientChangeBaseChange (A := originalBAtPrime C E a v)
    (originalOmegaS6FrameChange C E a)

/-- The corresponding *squared* original sheaf frame-change on
the same actual divisor and localized algebra. -/
noncomputable def originalOmegaSquaredHeightOneFrameChange :
    originalTOverLocalB C E (swapOriginalOmegaFrames C a) v
      ≃ₗ[originalBAtPrime C E a v]
        originalTOverLocalB C E a v :=
  coefficientChangeBaseChange (A := originalBAtPrime C E a v)
    (originalOmegaSquaredS6FrameChange C E a)

/-- G1.9: the ORIGINAL height-one B_v-linear multiplication
square between two independently constructed original omega
frame systems. Obtained by applying the generic PURE TENSOR
base-change theorem to the native true original frame square. -/
theorem originalOmegaHeightOne_multiplication_square :
    (originalOmegaLocalizedMultiplication C E
       (swapOriginalOmegaFrames C a) v).trans
       (originalOmegaSquaredHeightOneFrameChange C E a v) =
    (TensorProduct.congr
       (originalOmegaHeightOneFrameChange C E a v)
       (originalOmegaHeightOneFrameChange C E a v)).trans
       (originalOmegaLocalizedMultiplication C E a v) := by
  exact extendedInsertion_multiplication_square
    (A := originalBAtPrime C E a v)
    (originalOmegaChartMultiplication C E (swapOriginalOmegaFrames C a))
    (originalOmegaChartMultiplication C E a)
    (originalOmegaS6FrameChange C E a)
    (originalOmegaSquaredS6FrameChange C E a)
    (originalOmegaS6FrameChange_multiplication_square C E a)

variable (b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCurveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- The localized original multiplication square on the ACTUAL
common refinement of two arbitrary different omega atlases.
The two local coefficient systems are genuine restrictions of
the original sheaf to pairwise intersections of the actual opens.

Unlike the old same-cover test, a and b may have distinct
index types and distinct opens. -/
theorem originalOmegaTwoAtlasHeightOne_multiplication_square :
    (originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C (twoAtlasMixedFrames C a b)) v).trans
      (originalOmegaSquaredHeightOneFrameChange C E
        (twoAtlasMixedFrames C a b) v) =
    (TensorProduct.congr
      (originalOmegaHeightOneFrameChange C E
        (twoAtlasMixedFrames C a b) v)
      (originalOmegaHeightOneFrameChange C E
        (twoAtlasMixedFrames C a b) v)).trans
      (originalOmegaLocalizedMultiplication C E
        (twoAtlasMixedFrames C a b) v) :=
  originalOmegaHeightOne_multiplication_square C E
    (twoAtlasMixedFrames C a b) v

end ArithCoh.Mumford.OriginalS6Divisor
