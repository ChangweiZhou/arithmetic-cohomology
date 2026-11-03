module

public import RequestProject.Mumford.OriginalS6NativeGenericKAtlasNaturality
public import RequestProject.Mumford.OriginalS6SemilinearExteriorFixedScalar
public import RequestProject.Mumford.OriginalS6HeightOneReferenceBases

/-!
# H13 — actual original S6 local determinant basis transitions = geometric frame scalars

H12 proved the general exact scalar formula for a genuine
R_v-coefficient-module change and two coherent F_v→K
semilinear maps to the SAME original K-vector space.

H13 has now closed the exact native H0-coefficient-map
compatibility, using the native PNCoh HR_linearEquiv_of_iso,
H0LinearEquiv, and the REAL original Cartier sheaf map.

This module specializes the abstract H12 determinant theorem
to the ORIGINAL semilinear generic basis producer
`originalS6LocalIntegralBasisInK`.

Let
  S=R_v, F=Frac(R_v), sigma:F≃K,
  e_a : N_a ≃_S S⊗_(O_K) M,
  e_b : N_b ≃_S S⊗_(O_K) M,
be the ACTUAL S6 H0-to-local-Cartier comparisons.
If an original atlas change u:N_a≃_S N_b satisfies the
genuinely geometric coefficient diagram
  e_a = u ; e_b,
then the TRUE local R_v-bases b_a,b_b induce actual
K-bases in the SAME original S6 generic H0 module, and

 determinantScalar(b_a^K,b_b^K,id_K) =
    (algebraMap R_v K)
      (frameTransitionScalar(detCoordinate b_a,
                             detCoordinate b_b,
                             exteriorMapEquiv u)).

This is equality of the precise ORIGINAL K-coordinate scalar,
not a Picard identity or a specified arbitrary determinant
comparison. The proof uses:
* H13's genuinely K-linear scalar-extended atlas arrow;
* native `semilinearBasis_det`;
* actual `basisTransition_scalarExtension`;
* actual `exteriorMapEquiv_detVector` and detCoordinate.

The next module applies this to the ORIGINAL omega/omega²
Q1/Q2 and finite Cartier B coefficient spaces, and uses
H11's original geometric quadratic relation to derive
cT*cB=cP² in the repaired fixed-S6 Fin reference convention.

No Lean/Lake/CI or axiom audit. SOURCE candidate only.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)
private noncomputable abbrev sigma :=
  (originalHeightOneLocalFractionAlgEquiv v).toRingEquiv

/-- The actual S6 reference determinant transition between
local geometric bases, computed in the ORIGINAL fixed
generic H0 coordinates, is exactly the image of its
R_v-geometric exterior-frame transition scalar.

The compatibility premise is the native original sheaf-H0
coefficient map square, independently proved for omega and
omega² in H13; no norm equality or scalar condition is
a theorem hypothesis. -/
theorem originalS6LocalIntegralBasisK_transition
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N N' : Type*) [AddCommGroup N] [Module (S v) N]
    [AddCommGroup N'] [Module (S v) N']
    (e : N ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    (e' : N' ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    (u : N ≃ₗ[S v] N')
    (he : e = u.trans e')
    {n : ℕ}
    (b : Module.Basis (Fin n) (S v) N)
    (c : Module.Basis (Fin n) (S v) N') :
    determinantScalar
      (originalS6LocalIntegralBasisInK v M N e b)
      (originalS6LocalIntegralBasisInK v M N' e' c)
      (LinearEquiv.refl K (K ⊗[𝓞 K] M)) =
    algebraMap (S v) K
      (frameTransitionScalar (detCoordinate b)
        (detCoordinate c) (exteriorMapEquiv n u)) := by
  letI : Module K (F v ⊗[S v] N) :=
    Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
  letI : Module K (F v ⊗[S v] N') :=
    Module.compHom (F v ⊗[S v] N') (sigma v).symm.toRingHom
  have hAction (x : F v) (z : F v ⊗[S v] N) :
      sigma v x • z = x • z := by
    change (sigma v).symm (sigma v x) • z = x • z
    simp
  have hAction' (x : F v) (z : F v ⊗[S v] N') :
      sigma v x • z = x • z := by
    change (sigma v).symm (sigma v x) • z = x • z
    simp
  have hσ (s : S v) :
      sigma v (algebraMap (S v) (F v) s) =
        algebraMap (S v) K s :=
    (originalHeightOneLocalFractionAlgEquiv v).commutes s
  have hK :=
    originalS6ActualLocalGenericKLinear_natural v M N N'
      e e' u he
  have hUnderlying (z : F v ⊗[S v] N) :
      originalS6ActualLocalAtlasChangeKLinear v N N' u z =
        (LinearEquiv.baseChange (S v) (F v) _ _ u) z :=
    originalS6ActualLocalAtlasChangeKLinear_apply v N N' u z
  have h := semilinearExteriorFrameTransition_toFixedK
    (sigma v) hσ hAction hAction'
    b c u
    (originalS6ActualLocalAtlasChangeKLinear v N N' u)
    hUnderlying
    (originalS6ActualLocalGenericKLinear v M N e)
    (originalS6ActualLocalGenericKLinear v M N' e') hK
  simpa only [originalS6LocalIntegralBasisInK] using h

end ArithCoh.Mumford.OriginalS6Divisor
