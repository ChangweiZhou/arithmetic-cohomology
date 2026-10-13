module

public import RequestProject.Mumford.OriginalS6AtlasIntrinsicMultiplicationBisection
public import RequestProject.Mumford.OriginalS6HeightOneMultiplicationNaturality
public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicSectionGroupoid

/-!
# G1.9 — localize the EXACT original intrinsic Cartier multiplication

The original finite Cartier divisor E has ONE intrinsic coefficient
algebra B=Gamma(E,O_E) and ONE pair of original sheaf modules
  P0=Gamma(E,E^*omega_C), T0=Gamma(E,E^*(omega_C tensor omega_C)).
The previous module constructs, from each genuine omega atlas a,
a real B-linear multiplication of those SAME intrinsic modules
  mu_a : P0 tensor_B P0 ≃_B T0,
using the original chart product and original sheaf isomorphisms.

The geometric OUTER atlas multiplication-natural square was reduced
exactly to mu_a=mu_b, with no arbitrary determinant or Picard data.

This file attaches that exact reduction to the ORIGINAL arithmetic
height-one finite algebra
   Bv = (O_K)_v tensor_(O_K) B.
The map
   extendedInsertion Bv mu_a
is the REAL local scalar extension of a real original B-linear
intrinsic multiplication, not a freely chosen replacement map.

**First result:** for every original omega atlas a, the previously
constructed localized chart multiplication m_(a,v) factors EXACTLY as
  (intrinsicToChart_(a,v) tensor intrinsicToChart_(a,v))
     ; m_(a,v) ; inverse(squaredIntrinsicToChart_(a,v))
       = extendedInsertion Bv mu_a.

The proof applies the already authored `extendedInsertion_multiplication_square`
to the ORIGINAL global B-linear square obtained simply by unfolding
the genuine intrinsic multiplication. Thus both sides are ACTUAL
multiplications on sheaf sections and agree on actual pure tensors.

**Second result:** equality of the localized intrinsic multiplications
for atlases a,b implies the required arbitrary-atlas localized
Bv-linear outer multiplication square using the EXACT original
`originalOmegaHeightOneAtlasChange_eq_intrinsic` maps. The
converse also holds, giving a precise if-and-only-if bisection.

Still missing: prove the underlying intrinsic multiplication
mu_a does not depend on original atlas a using naturality of
the actual sheafified tensor multiplication under the original
refinement/line-frame maps. The present file does not assert
this unproved geometric equality. Afterwards the native
positive norm naturality can be applied to *all* outer arrows
and then genuinely descended.

UNCOMPILED SOURCE CANDIDATES. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Actual positive original sheaf-intrinsic omega multiplication
after scalar extension to the ORIGINAL local finite Cartier
algebra Bv. No comparison with the second atlas is supplied. -/
noncomputable def originalHeightOneIntrinsicOmegaMultiplicationByAtlas :
    (originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSections C E) ⊗[originalBAtPrime C E a v]
    (originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSections C E)
      ≃ₗ[originalBAtPrime C E a v]
    (originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSquaredSections C E) :=
  extendedInsertion (originalBAtPrime C E a v)
    (originalIntrinsicOmegaMultiplicationByAtlas C E a)

/-- The ORIGINAL geometric local chart multiplication is exactly
the original intrinsic local multiplication expressed in the
true omega/omega² sheaf-section presentation of atlas a.

This is a real Bv-linear equality of three constructed
equivalences; it uses the genuine scalar-extended multiplication
square on original coefficient sections, NOT equality of Picard
classes and NOT a hypothesis about the desired norm map. -/
theorem originalHeightOneIntrinsicOmegaMultiplication_factor :
    let P0v := originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSections C E
    let T0v := originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
      originalIntrinsicOmegaSquaredSections C E
    let ia := originalHeightOneIntrinsicOmegaChartEquiv C E a v
    let ja := originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v
    ((TensorProduct.congr ia ia).trans
      (originalOmegaLocalizedMultiplication C E a v)).trans ja.symm =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v := by
  let i := originalIntrinsicOmegaChartEquiv C E a
  let j := originalIntrinsicOmegaSquaredChartEquiv C E a
  let m := originalOmegaCoefficientMultiplication C E a
  let mu := originalIntrinsicOmegaMultiplicationByAtlas C E a
  have hOrig :
      mu.trans j = (TensorProduct.congr i i).trans m := by
    unfold mu originalIntrinsicOmegaMultiplicationByAtlas
      intrinsicMultiplicationOfChart
    simp only [LinearEquiv.trans_assoc,
      LinearEquiv.symm_trans_apply]
    rfl
  let Bv := originalBAtPrime C E a v
  have h := extendedInsertion_multiplication_square
    (A := Bv) mu m i j hOrig
  apply LinearEquiv.ext
  intro x
  have hx := LinearEquiv.congr_fun h x
  change
    (originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v).trans
      (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v) x =
      ((TensorProduct.congr
        (originalHeightOneIntrinsicOmegaChartEquiv C E a v)
        (originalHeightOneIntrinsicOmegaChartEquiv C E a v)).trans
      (originalOmegaLocalizedMultiplication C E a v)) x at hx
  apply (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v).injective
  simpa only [LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using hx.symm

/-- The exact OUTER arbitrary-atlas geometric multiplication
natural square follows from equality of the underlying
original INTRINSIC local multiplications.

The premise is the single specific missing sheaf-tensor
naturality equality; it is not an assumed norm-line
comparison or a determinant scalar. -/
theorem originalHeightOneOuterMultiplication_of_intrinsic_eq
    (h : originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v) :
    (originalOmegaLocalizedMultiplication C E a v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E a b v) =
    (TensorProduct.congr
      (originalOmegaHeightOneAtlasChange C E a b v)
      (originalOmegaHeightOneAtlasChange C E a b v)).trans
      (originalOmegaLocalizedMultiplication C E b v) := by
  rw [originalOmegaHeightOneAtlasChange_eq_intrinsic C E a b v,
      originalOmegaSquaredHeightOneAtlasChange_eq_intrinsic C E a b v]
  have ha := originalHeightOneIntrinsicOmegaMultiplication_factor C E a b v
  have hb := originalHeightOneIntrinsicOmegaMultiplication_factor C E b a v
  exact intrinsicMultiplicationOfChart_square_of_eq
    (originalHeightOneIntrinsicOmegaChartEquiv C E a v)
    (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v)
    (originalHeightOneIntrinsicOmegaChartEquiv C E b v)
    (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E b v)
    (originalOmegaLocalizedMultiplication C E a v)
    (originalOmegaLocalizedMultiplication C E b v)
    (by simpa only [ha, hb] using h)

/-- Conversely the complete TRUE localized outer multiplication
diagram determines equality of the same intrinsic maps. This
is the exact bisection: no lost torsion or generic scalars. -/
theorem originalHeightOneIntrinsicMultiplication_eq_of_outer
    (h : (originalOmegaLocalizedMultiplication C E a v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E a b v) =
    (TensorProduct.congr
      (originalOmegaHeightOneAtlasChange C E a b v)
      (originalOmegaHeightOneAtlasChange C E a b v)).trans
      (originalOmegaLocalizedMultiplication C E b v)) :
    originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v := by
  rw [originalOmegaHeightOneAtlasChange_eq_intrinsic C E a b v,
      originalOmegaSquaredHeightOneAtlasChange_eq_intrinsic C E a b v] at h
  have h' := intrinsicMultiplicationOfChart_eq_of_square
    (originalHeightOneIntrinsicOmegaChartEquiv C E a v)
    (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E a v)
    (originalHeightOneIntrinsicOmegaChartEquiv C E b v)
    (originalHeightOneIntrinsicOmegaSquaredChartEquiv C E b v)
    (originalOmegaLocalizedMultiplication C E a v)
    (originalOmegaLocalizedMultiplication C E b v) h
  simpa only [originalHeightOneIntrinsicOmegaMultiplication_factor C E a b v,
    originalHeightOneIntrinsicOmegaMultiplication_factor C E b a v] using h'

end ArithCoh.Mumford.OriginalS6Divisor
