module

public import RequestProject.Mumford.OriginalS6H0IntrinsicAtlasNaturality
public import RequestProject.Mumford.AlgebraModuleBaseChange
public import RequestProject.Mumford.OriginalS6HeightOneAtlasChangeGroupoid

/-!
# H12: genuine algebra-module tensor cancellation is natural in original sections

The semilinear determinant bridge must compare actual LOCAL
coefficient modules P_v(a),P_v(b) and T_v(a),T_v(b), while
the original S6 generic H0 spaces stay FIXED.

The genuine coefficient modules have two nested tensor products:
   N_v(a) = (R_v tensor_(O_K) B) tensor_B P(a).

The existing `algebraModuleBaseChange` cancels this to
   R_v tensor_(O_K) P(a).
The original S6 atlas maps are the actual B-linear
section isomorphisms `originalOmegaAtlasSectionChange`,
not supplied norm-line maps.

This module proves a reusable NATURALITY statement for the
actual nested-tensor cancellation:

   (baseChange_B u); cancel_Q
        = cancel_P; (baseChange_R (u.restrictScalars R)),

where u:P ≃_B Q is a genuine integral B-linear map. Proof
is by nested tensor induction and the exact pure-tensor
formula `algebraModuleBaseChange_tmul`; no determinant
coordinates or arbitrary comparison scalar are involved.

We then apply it to the ORIGINAL finite-flat Cartier divisor,
using `originalOmegaIntrinsicH0AtlasMap_natural` and the
squared analogue. This produces actual R_v-linear
commuting squares on

   R_v tensor_(O_K) H0(E,omega)
              --> N_v(a) --> N_v(b),

and analogously omega². The underlying original H0 source
and the original Cartier algebra B are literally unchanged.

What remains is to prove that this intrinsic-H0 presentation
equals the native original S6 `quotientH0ToChartSections`
adapter used by `originalS6LocalIntegralBasisInK`.
After that identification, base-changing the present
commuting diagram to F_v and applying the native semilinear
F_v→K equivalence will produce the exact basis-coherence
premise for `semilinearTwoBasisTransition`.

SOURCE ONLY; no Lean/Lake/CI or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section ActualAlgebraModuleCancellationNaturality

variable {R S B P Q : Type*}
  [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- This equality is on the ACTUAL scalar-extended coefficient
module, not on an abstract tensor-product Picard line.
Both sides take the literal generator ((s tensor b) tensor p)
to s tensor u(b*p). -/
theorem algebraModuleBaseChange_natural
    (u : P ≃ₗ[B] Q) :
    ((coefficientChangeBaseChange (A := S ⊗[R] B) u).restrictScalars S).trans
      (algebraModuleBaseChange (R := R) (S := S) (B := B) (P := Q)) =
    (algebraModuleBaseChange (R := R) (S := S) (B := B) (P := P)).trans
      (LinearEquiv.baseChange R S _ _ (u.restrictScalars R)) := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul sb p =>
      induction sb using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
          simpa only [TensorProduct.add_tmul, map_add] using
            congrArg₂ (· + ·) hx hy
      | tmul s b =>
          simp only [LinearEquiv.trans_apply,
            coefficientChangeBaseChange,
            LinearEquiv.baseChange_tmul,
            algebraModuleBaseChange_tmul]
          rw [map_smul]

end ActualAlgebraModuleCancellationNaturality

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev S := Localization.AtPrime v.asIdeal

/-- ORIGINAL H0(E,omega|E) to true localized Cartier omega
coefficient sections. This adapter is built from the actual
intrinsic section map and the NATIVE algebraModuleBaseChange
tensor cancellation, never from an arbitrary determinant map. -/
noncomputable def originalOmegaIntrinsicH0ToLocalCoefficients :
    (S v ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
      ≃ₗ[S v] originalPOverLocalB C E a v :=
  (LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaIntrinsicH0AtlasMap C E a)).trans
      (algebraModuleBaseChange (R := 𝓞 K) (S := S v)
        (B := Γ(E.D, ⊤))
        (P := originalOmegaCoefficientModule C E a)).symm

/-- The corresponding ORIGINAL omega² H0-to-local coefficient
equivalence, using the intrinsic squared sheaf and its
genuine original product-chart presentation. -/
noncomputable def originalOmegaSquaredIntrinsicH0ToLocalCoefficients :
    (S v ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
      ≃ₗ[S v] originalTOverLocalB C E a v :=
  (LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaSquaredIntrinsicH0AtlasMap C E a)).trans
      (algebraModuleBaseChange (R := 𝓞 K) (S := S v)
        (B := Γ(E.D, ⊤))
        (P := originalOmegaSquaredCoefficientModule C E a)).symm

/-- GENUINE local H0 naturality for the ORIGINAL omega sheaf,
at EVERY original height-one arithmetic prime. Both maps
start from the SAME actual original H0(E,omega|E) and no
reference basis or local norm line enters the statement. -/
theorem originalOmegaIntrinsicH0ToLocalCoefficients_natural :
    (originalOmegaIntrinsicH0ToLocalCoefficients v C E a).trans
      (originalOmegaHeightOneAtlasChange C E a b v) =
      originalOmegaIntrinsicH0ToLocalCoefficients v C E b := by
  let Qa := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaIntrinsicH0AtlasMap C E a)
  let Qb := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaIntrinsicH0AtlasMap C E b)
  let Ca := algebraModuleBaseChange (R := 𝓞 K) (S := S v)
    (B := Γ(E.D, ⊤)) (P := originalOmegaCoefficientModule C E a)
  let Cb := algebraModuleBaseChange (R := 𝓞 K) (S := S v)
    (B := Γ(E.D, ⊤)) (P := originalOmegaCoefficientModule C E b)
  let Ur := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    ((originalOmegaAtlasSectionChange C E a b).restrictScalars (𝓞 K))
  let U := originalOmegaHeightOneAtlasChange C E a b v
  have hCancel : U.trans Cb = Ca.trans Ur :=
    algebraModuleBaseChange_natural
      (R := 𝓞 K) (S := S v) (B := Γ(E.D, ⊤))
      (originalOmegaAtlasSectionChange C E a b)
  have hQ : Qa.trans Ur = Qb := by
    simpa only [Qa, Qb, Ur, LinearEquiv.baseChange_trans]
      using congrArg
        (fun f => LinearEquiv.baseChange (𝓞 K) (S v) _ _ f)
        (originalOmegaIntrinsicH0AtlasMap_natural C E a b)
  apply LinearEquiv.ext
  intro x
  apply Cb.injective
  change Cb (U (Ca.symm (Qa x))) = Cb (Cb.symm (Qb x))
  have hc := LinearEquiv.congr_fun hCancel (Ca.symm (Qa x))
  have hq := LinearEquiv.congr_fun hQ x
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    using hc.trans hq

/-- The SAME original H0 localization/naturality statement for
actual omega² coefficient sections of the same Cartier E,
with squared sheaf tensor normalization unchanged. -/
theorem originalOmegaSquaredIntrinsicH0ToLocalCoefficients_natural :
    (originalOmegaSquaredIntrinsicH0ToLocalCoefficients v C E a).trans
      (originalOmegaSquaredHeightOneAtlasChange C E a b v) =
      originalOmegaSquaredIntrinsicH0ToLocalCoefficients v C E b := by
  let Qa := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaSquaredIntrinsicH0AtlasMap C E a)
  let Qb := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    (originalOmegaSquaredIntrinsicH0AtlasMap C E b)
  let Ca := algebraModuleBaseChange (R := 𝓞 K) (S := S v)
    (B := Γ(E.D, ⊤)) (P := originalOmegaSquaredCoefficientModule C E a)
  let Cb := algebraModuleBaseChange (R := 𝓞 K) (S := S v)
    (B := Γ(E.D, ⊤)) (P := originalOmegaSquaredCoefficientModule C E b)
  let Ur := LinearEquiv.baseChange (𝓞 K) (S v) _ _
    ((originalOmegaSquaredAtlasSectionChange C E a b).restrictScalars (𝓞 K))
  let U := originalOmegaSquaredHeightOneAtlasChange C E a b v
  have hCancel : U.trans Cb = Ca.trans Ur :=
    algebraModuleBaseChange_natural
      (R := 𝓞 K) (S := S v) (B := Γ(E.D, ⊤))
      (originalOmegaSquaredAtlasSectionChange C E a b)
  have hQ : Qa.trans Ur = Qb := by
    simpa only [Qa, Qb, Ur, LinearEquiv.baseChange_trans]
      using congrArg
        (fun f => LinearEquiv.baseChange (𝓞 K) (S v) _ _ f)
        (originalOmegaSquaredIntrinsicH0AtlasMap_natural C E a b)
  apply LinearEquiv.ext
  intro x
  apply Cb.injective
  change Cb (U (Ca.symm (Qa x))) = Cb (Cb.symm (Qb x))
  have hc := LinearEquiv.congr_fun hCancel (Ca.symm (Qa x))
  have hq := LinearEquiv.congr_fun hQ x
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    using hc.trans hq

end ArithCoh.Mumford.OriginalS6Divisor
