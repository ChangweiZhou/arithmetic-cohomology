module

public import RequestProject.Mumford.OriginalS6DivisorHeightOneFractionField
public import RequestProject.DRR.FractionFieldCanonicalLattice
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Original S6 generic H0 from the TRUE height-one localized Cartier modules

The prior two source-level modules now supply:

* the actual arithmetic DVR S = (O_K)_v and canonical O_K-algebra
  field equivalence e_v : Frac(S) ~= K;
* genuine S-linear equivalences identifying localization of
  ORIGINAL S6 H0(E,omega) and H0(E,omega²) with the actual
  local Cartier-algebra coefficient modules P'_v and T'_v;
* actual B_v-linear multiplication P'_v tensor_Bv P'_v ~= T'_v.

The missing GENERIC H0 comparison is not an arbitrary field
basis selection. It has the canonical form, for EVERY original
O_K-module M,

  Frac(S) tensor_S (S tensor_(O_K) M)
      ~=_(O_K) K tensor_(O_K) M.

Here we CONSTRUCT this exact map as

  TensorProduct.AlgebraTensorModule.cancelBaseChange
      followed by
  DRR.FractionFieldCanonicalLattice.genericTensorEquiv M e_v.

The first map is the ordinary associated tensor cancellation;
the second changes the field using the actual O_K-algebra
equivalence, so the WHOLE comparison preserves the original
arithmetic base action. It takes each literal original generator
  1 tensor (1 tensor m)  |->  1 tensor m.

We then instantiate this map for the SAME original global
S6 omega/omega² quotient H0 modules and compose with base
change of the actual original Cartier quotient-to-chart maps.
Consequently P'_v/T'_v generic fibres are connected directly
to ORIGINAL S6 H0 generic fibres by GENUINE maps, not Picard
class equalities or a supplied determinant isomorphism.

This closes the **generic coefficient-space identification** at
source level only. The harder G1.8 step still remains: prove
that applying top exterior/determinant coordinates to these
particular maps identifies the local determinant ideal with the
localization of the ORIGINAL S6 Q1/Q2 integral determinant
lattices and preserves the positive norm normalization.

No Mumford-13, gluing, or Quillen isometry is asserted.
Uncompiled source candidate; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance genericPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev Rv := Localization.AtPrime v.asIdeal
private abbrev Fv := FractionRing (Rv v)

/-- The genuine original S6 generic-fibre comparison: cancel
localization followed by the ACTUAL original O_K-compatible
fraction-field equivalence. It is O_K-LINEAR and makes no
choice of local frame or reference determinant basis. -/
noncomputable def originalHeightOneGenericTensorEquiv
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    ((Fv v) ⊗[Rv v] ((Rv v) ⊗[𝓞 K] M))
       ≃ₗ[𝓞 K] K ⊗[𝓞 K] M :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange
      (𝓞 K) (Rv v) (Fv v) (Fv v) M).restrictScalars (𝓞 K)).trans
    (ArithCoh.DRR.FractionFieldCanonicalLattice.genericTensorEquiv M
      (originalHeightOneFractionEquiv v))

/-- Literal normalization on the ORIGINAL global coefficient
generators: the original section m is not rescaled when moving
to the local generic fibre and back to K. -/
@[simp] theorem originalHeightOneGenericTensorEquiv_one
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (m : M) :
    originalHeightOneGenericTensorEquiv v M
      ((1 : Fv v) ⊗ₜ[Rv v]
        ((1 : Rv v) ⊗ₜ[𝓞 K] m)) =
          (1 : K) ⊗ₜ[𝓞 K] m := by
  simp only [originalHeightOneGenericTensorEquiv,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    ArithCoh.DRR.FractionFieldCanonicalLattice.genericTensorEquiv_tmul]
  simp

/-- The normalized generic-field comparison for the literal
ORIGINAL omega|E S6 H0 module. The original module, not
its Picard class or its rank, occurs in the type. -/
noncomputable def originalOmegaLocalH0GenericToOriginal
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    ((Fv v) ⊗[Rv v]
      ((Rv v) ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0))
      ≃ₗ[𝓞 K]
        K ⊗[𝓞 K]
          HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0 :=
  originalHeightOneGenericTensorEquiv v _

/-- The analogous original omega² S6 quotient H0 module. -/
noncomputable def originalOmegaSquaredLocalH0GenericToOriginal
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    ((Fv v) ⊗[Rv v]
      ((Rv v) ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0))
      ≃ₗ[𝓞 K]
        K ⊗[𝓞 K]
          HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0 :=
  originalHeightOneGenericTensorEquiv v _

variable (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance genericCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Identify the generic fibre of the TRUE local Cartier-algebra
omega coefficient module P'_v with the LITERAL original S6
global quotient H0 generic module.

The comparison is obtained by base-changing the PREVIOUSLY
CONSTRUCTED geometric H0-to-B_v module equivalence, then
applying the canonical generic tensor cancellation. There is
no arbitrary comparison isomorphism in the hypotheses. -/
noncomputable def originalOmegaLocalCoeffGenericToS6H0 :
    ((Fv v) ⊗[Rv v] (originalPOverLocalB C E a v))
       ≃ₗ[𝓞 K]
        K ⊗[𝓞 K]
          HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0 :=
  ((LinearEquiv.baseChange (Rv v) (Fv v) _ _
      (originalOmegaH0ToLocalAlgebraSections C E a v).symm).restrictScalars
       (𝓞 K)).trans
    (originalOmegaLocalH0GenericToOriginal v C E)

/-- Exactly the same original-S6 generic comparison for the true
omega-squared coefficient module T'_v, preserving the original
nonacyclic determinant-complex convention and its H0 source. -/
noncomputable def originalOmegaSquaredLocalCoeffGenericToS6H0 :
    ((Fv v) ⊗[Rv v] (originalTOverLocalB C E a v))
      ≃ₗ[𝓞 K]
        K ⊗[𝓞 K]
          HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0 :=
  ((LinearEquiv.baseChange (Rv v) (Fv v) _ _
      (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm).restrictScalars
       (𝓞 K)).trans
    (originalOmegaSquaredLocalH0GenericToOriginal v C E)

end ArithCoh.Mumford.OriginalS6Divisor
