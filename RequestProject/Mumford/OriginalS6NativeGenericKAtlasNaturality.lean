module

public import RequestProject.Mumford.OriginalS6NativeH0LocalAtlasNaturality
public import RequestProject.Mumford.OriginalS6HeightOneSemilinearGenericEquiv
public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransition

/-!
# H13 — native S6 generic H0 maps form an ACTUAL Fv→K coherent atlas diagram

The prior H13 source proved that the ORIGINAL S6 H0-to-chart
producer `quotientH0ToChartSections` is precisely the geometric
intrinsic sheaf H0 map, and that its actual height-one extension
`originalOmegaH0ToLocalAlgebraSections` is natural in any atlas,
including the original squared differential.

The semilinear determinant transition theorem requires a more
specific fact: the ACTUAL generic Fv-vector spaces are compared
to one unchanged ORIGINAL K-vector space using the SAME
`originalS6ActualLocalGenericKLinear` maps as the reference
basis producer. It is invalid to infer K-linearity of an
Fv-linear atlas map unless the K-action was transported through
the same original field equivalence sigma_v:Fv≃K.

We therefore build the REAL K-linear version of the Fv-linear
scalar extension of the original Rv coefficient change. Its
underlying additive map is exactly
  LinearEquiv.baseChange Rv Fv ... u,
and K-scalar compatibility follows from the transported
action k•z := sigma_v.symm(k)•z.

For any two actual local modules N,N', their original fixed-S6
maps e:N→Rv⊗H0 and e':N'→Rv⊗H0, and their real Rv-linear
atlas change u:N→N', we prove directly

    (e = u ; e') ⇒ (genericK e = genericK u ; genericK e').

This is a genuine diagram of the ORIGINAL K-linear generic
vector spaces, not an equation of norm lines or Picard classes.

Finally, the same theorem is specialized to both original
omega and original omega² using H13's ACTUAL native H0
localization naturality. This is the exact hypothesis needed
to instantiate the H12 semilinear exterior determinant lemma
for the genuine original S6 reference bases.

No Lean/Lake/CI/axiom audit; source candidates only.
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

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)
private noncomputable abbrev sigma :=
  (originalHeightOneLocalFractionAlgEquiv v).toRingEquiv

/-- The TRUE original atlas coefficient change over Rv,
base-changed to Fv and viewed as K-linear ONLY after the
original sigma_v inverse has been used for both K-actions. -/
noncomputable def originalS6ActualLocalAtlasChangeKLinear
    (N N' : Type*) [AddCommGroup N] [Module (S v) N]
    [AddCommGroup N'] [Module (S v) N']
    (u : N ≃ₗ[S v] N') :
    letI : Module K (F v ⊗[S v] N) :=
      Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
    letI : Module K (F v ⊗[S v] N') :=
      Module.compHom (F v ⊗[S v] N') (sigma v).symm.toRingHom
    (F v ⊗[S v] N) ≃ₗ[K] (F v ⊗[S v] N') := by
  letI : Module K (F v ⊗[S v] N) :=
    Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
  letI : Module K (F v ⊗[S v] N') :=
    Module.compHom (F v ⊗[S v] N') (sigma v).symm.toRingHom
  let t := LinearEquiv.baseChange (S v) (F v) _ _ u
  exact {
    t.toAddEquiv with
    map_smul' := by
      intro k z
      change t ((sigma v).symm k • z) =
        (sigma v).symm k • t z
      exact t.map_smul ((sigma v).symm k) z
  }

/-- On EVERY true generic tensor section, the REAL
K-linear atlas change has exactly the original scalar-
extended coefficient change's underlying map. -/
@[simp] theorem originalS6ActualLocalAtlasChangeKLinear_apply
    (N N' : Type*) [AddCommGroup N] [Module (S v) N]
    [AddCommGroup N'] [Module (S v) N']
    (u : N ≃ₗ[S v] N')
    (z : F v ⊗[S v] N) :
    originalS6ActualLocalAtlasChangeKLinear v N N' u z =
      (LinearEquiv.baseChange (S v) (F v) _ _ u) z :=
  rfl

/-- The SAME original S6 K-generic vector-space identification
is preserved by any genuinely natural local H0 coefficient
change. Unlike a formal rank argument the conclusion is
an equality of ACTUAL K-linear equivalences. -/
theorem originalS6ActualLocalGenericKLinear_natural
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N N' : Type*) [AddCommGroup N] [Module (S v) N]
    [AddCommGroup N'] [Module (S v) N']
    (e : N ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    (e' : N' ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    (u : N ≃ₗ[S v] N')
    (h : e = u.trans e') :
    originalS6ActualLocalGenericKLinear v M N e =
      (originalS6ActualLocalAtlasChangeKLinear v N N' u).trans
        (originalS6ActualLocalGenericKLinear v M N' e') := by
  apply LinearEquiv.ext
  intro z
  change originalS6ActualLocalGenericEquiv v M N e z =
    originalS6ActualLocalGenericEquiv v M N' e'
      ((LinearEquiv.baseChange (S v) (F v) _ _ u) z)
  have hbase := congrArg
    (fun f => LinearEquiv.baseChange (S v) (F v) _ _ f) h
  rw [LinearEquiv.baseChange_trans] at hbase
  simpa only [originalS6ActualLocalGenericEquiv,
    LinearEquiv.trans_apply] using LinearEquiv.congr_fun hbase z

variable (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- REAL ORIGINAL S6 omega K-generic atlas map is the same
original H0(E,omega) identification in both presentations:
the local H0 map, not a separately selected generic isomorphism. -/
theorem originalOmegaNativeGenericKAtlas_natural :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
    originalS6ActualLocalGenericKLinear v M
      (originalPOverLocalB C E a v)
      (originalOmegaH0ToLocalAlgebraSections C E a v).symm =
    (originalS6ActualLocalAtlasChangeKLinear v
      (originalPOverLocalB C E a v)
      (originalPOverLocalB C E b v)
      (originalOmegaHeightOneAtlasChange C E a b v)).trans
      (originalS6ActualLocalGenericKLinear v M
        (originalPOverLocalB C E b v)
        (originalOmegaH0ToLocalAlgebraSections C E b v).symm) := by
  have hn := originalOmegaNativeH0Local_natural v C E a b
  have he :
      (originalOmegaH0ToLocalAlgebraSections C E a v).symm =
      (originalOmegaHeightOneAtlasChange C E a b v).trans
        (originalOmegaH0ToLocalAlgebraSections C E b v).symm := by
    apply LinearEquiv.ext
    intro z
    apply (originalOmegaH0ToLocalAlgebraSections C E b v).injective
    have hz := LinearEquiv.congr_fun hn
      ((originalOmegaH0ToLocalAlgebraSections C E a v).symm z)
    simpa only [LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using hz.symm
  exact originalS6ActualLocalGenericKLinear_natural v _
    (originalPOverLocalB C E a v)
    (originalPOverLocalB C E b v)
    (originalOmegaH0ToLocalAlgebraSections C E a v).symm
    (originalOmegaH0ToLocalAlgebraSections C E b v).symm
    (originalOmegaHeightOneAtlasChange C E a b v) he

/-- The corresponding REAL omega² K-generic atlas square,
with the same original S6 Q2 H0 space and the canonical
squared tensor sheaf multiplication frames preserved. -/
theorem originalOmegaSquaredNativeGenericKAtlas_natural :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
    originalS6ActualLocalGenericKLinear v M
      (originalTOverLocalB C E a v)
      (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm =
    (originalS6ActualLocalAtlasChangeKLinear v
      (originalTOverLocalB C E a v)
      (originalTOverLocalB C E b v)
      (originalOmegaSquaredHeightOneAtlasChange C E a b v)).trans
      (originalS6ActualLocalGenericKLinear v M
        (originalTOverLocalB C E b v)
        (originalOmegaSquaredH0ToLocalAlgebraSections C E b v).symm) := by
  have hn := originalOmegaSquaredNativeH0Local_natural v C E a b
  have he :
      (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm =
      (originalOmegaSquaredHeightOneAtlasChange C E a b v).trans
        (originalOmegaSquaredH0ToLocalAlgebraSections C E b v).symm := by
    apply LinearEquiv.ext
    intro z
    apply (originalOmegaSquaredH0ToLocalAlgebraSections C E b v).injective
    have hz := LinearEquiv.congr_fun hn
      ((originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm z)
    simpa only [LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using hz.symm
  exact originalS6ActualLocalGenericKLinear_natural v _
    (originalTOverLocalB C E a v)
    (originalTOverLocalB C E b v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm
    (originalOmegaSquaredH0ToLocalAlgebraSections C E b v).symm
    (originalOmegaSquaredHeightOneAtlasChange C E a b v) he

end ArithCoh.Mumford.OriginalS6Divisor
