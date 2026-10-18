module

public import RequestProject.Mumford.OriginalS6HeightOneSemilinearGenericEquiv
public import RequestProject.Mumford.OriginalS6DivisorHeightOnePositiveNorm
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# The ACTUAL original Cartier local free frames in fixed S6 K-generic spaces

G1.8 now has two independently geometrically constructed objects:

* the LOCAL finite algebra B_v and its true coefficient modules
  P'_v and T'_v, with their actual R_v-integral bases from
  `originalBAtPrime_basis`, `originalPOverLocalB_basis`,
  `originalTOverLocalB_basis`;
* the ORIGINAL GLOBAL S6 H0(E,omega|E), H0(E,omega²|E)
  K-vector spaces, with the unchanged determinant reference
  bases in `originalQuotientH0Data`.

The actual local generic transport is semilinear for the true
field equivalence sigma_v:F_v ~= K. Previous code proved the
semilinear identity and constructed a genuine K-linear map by
transporting the K-action on the local generic source.

This module now turns the actual local INTEGRAL R_v-bases into
K-bases on the ORIGINAL S6 generic spaces:

  b_(P,v)^K := KLinear_v((b_(P,v).baseChange F_v)
                                    .mapCoeffs sigma_v)
  b_(T,v)^K := KLinear_v((b_(T,v).baseChange F_v)
                                    .mapCoeffs sigma_v).

The corresponding B_v basis is transported in exactly the
same way. Neither a generic field basis nor a determinant scalar
is a theorem premise: both are made by the original section
geometry and the actual arithmetic localization.

The remaining normalized scalar is precisely
`determinantScalar b_(P,v)^K originalQ1.basis (refl K)`
(and analogous T/B), with a reindexing equivalence between
the finite index types explicitly recorded to retain its
orientation sign. The next file will identify the local
original determinant-ideal generator with this scalar and
assemble the positive norm ratio.

No claim of global descent, Mumford-13 or Quillen metric.
UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)
private noncomputable abbrev sigma :=
  (originalHeightOneLocalFractionAlgEquiv v).toRingEquiv

/-- The actual local S-integral basis of N, transported first
to the true local fraction field F_v, then semilinearly
to the original K, then along the ORIGINAL S6 geometric
H0 generic module equivalence.

The result is a genuine K-BASIS of the unchanged original
S6 generic H0 module and has a fixed ordered Fin n index. -/
noncomputable def originalS6LocalIntegralBasisInK
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N : Type*) [AddCommGroup N] [Module (S v) N]
    (e : N ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    {n : ℕ} (b : Module.Basis (Fin n) (S v) N) :
    Module.Basis (Fin n) K (K ⊗[𝓞 K] M) := by
  letI : Module K (F v ⊗[S v] N) :=
    Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
  have hAction : ∀ (x : F v) (z : F v ⊗[S v] N),
      sigma v x • z = x • z := by
    intro x z
    change (sigma v).symm (sigma v x) • z = x • z
    simp
  exact ((b.baseChange (F v)).mapCoeffs (sigma v) hAction).map
    (originalS6ActualLocalGenericKLinear v M N e)

variable (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Transport the actual original Cartier B_v integral basis to
the fixed K-generic module of the ORIGINAL global B=Gamma(E,O_E).
There is no auxiliary B determinant frame assumption. -/
noncomputable def originalBLocalBasisInS6K :
    Module.Basis
      (Fin (Module.finrank (S v) (originalBAtPrime C E a v)))
      K (K ⊗[𝓞 K] Γ(E.D, ⊤)) :=
  originalS6LocalIntegralBasisInK v
    Γ(E.D, ⊤) (originalBAtPrime C E a v)
    (LinearEquiv.refl (S v) (originalBAtPrime C E a v))
    (originalBAtPrime_basis C E a v)

/-- Transport the ACTUAL geometric local omega section basis to
the ORIGINAL S6 Q1 K-vector space, along the genuine geometric
H0-to-local-algebra equivalence and local field equivalence. -/
noncomputable def originalOmegaLocalBasisInS6K :
    Module.Basis
      (Fin (Module.finrank (S v) (originalBAtPrime C E a v)))
      K (K ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
  originalS6LocalIntegralBasisInK v _
    (originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v).symm
    (originalPOverLocalB_basis C E a v)

/-- Transport the ACTUAL geometric local omega² section basis
to the ORIGINAL S6 Q2 K-vector space, retaining the same
Cartier divisor, original H0 and original multiplication frames. -/
noncomputable def originalOmegaSquaredLocalBasisInS6K :
    Module.Basis
      (Fin (Module.finrank (S v) (originalBAtPrime C E a v)))
      K (K ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
  originalS6LocalIntegralBasisInK v _
    (originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm
    (originalTOverLocalB_basis C E a v)

end ArithCoh.Mumford.OriginalS6Divisor
