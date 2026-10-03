# Actual two-term trace comparison: bounded status and exact stop

Recorded 2026-10-03T19:47:19.847824+00:00.
Base: published [5b18fec5afcf704370977cf3e25c2f902fce1af4](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/5b18fec5afcf704370977cf3e25c2f902fce1af4),
exact tree b33d6d907b45dd702bb12f6db8d65e909e869730. The isolated worktree has
this actual Git HEAD; all earlier AMP1/strict AMP2 and Claude sources are retained.
The new sources below form the requested bounded audit snapshot.

## Result

Two direct leaves passed focused Lean checks with unchanged source/import inputs:

1. `RequestProject/PNSerreDuality/S3BTwoTermCech.lean` constructs the actual
   S3B differential, actual induced Čech map, and its mapping-cone total.
2. `RequestProject/PNSerreDuality/TwistTraceNaturality.lean` proves the actual
   sheaf multiplication transpose square, its normalized cup/trace identity,
   and the explicit X₀ case from O(-3) to O(-2) on P¹.

The requested two-term derived duality quasi-isomorphism has NOT been constructed.
The X₀ result is a trace-transpose regression, not the requested full derived
regression. The torsion-producing [O --a→ O] derived regression remains unproved
and unrun. No bounded-complex extension, TAIL1, local Ext/gluing, Serre, or
new determinant conclusion is claimed.

## Exact actual input and proved square

Namespaces below are `ArithCoh.PNSerre`, with the existing S3B definitions in
`ArithCoh.TwistGeneration`. The input has only its genuine original hypotheses:

```lean
(R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
(F : (space R N).Modules) [F.IsFinitePresentation]
```

The constructed differential is literally:

```lean
def s3bTwistDifferential (j : ℕ) :
    resolutionTerm R N F (j+1) ⟶ resolutionTerm R N F j :=
  resolutionπ R N F (j+1) ≫
    eqToHom (resolutionKernel_succ R N F j) ≫ kernel.ι (resolutionπ R N F j)
```

`s3bTwistDifferential_comp_presentation` proves its composite with
`resolutionπ R N F j` is zero. `s3bTwistCechDifferential` applies the existing
`sheafCechComplexMap` to this actual sheaf morphism. It is extended by zero to
integer indices, and the actual total is:

```lean
def s3bTwoTermCech (j : ℕ) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (s3bTwistCechDifferentialZ R N F j)
```

The target sheaf term lies in horizontal degree 0, the preceding term in degree
-1. Both terms and the horizontal differential remain. This construction itself
makes no derived-global-section or duality quasi-isomorphism assertion.

The new normalized trace-transpose statement has no projectivity, supplied
comparison, or vanishing hypothesis. Its full parameter/output context is:

```lean
(R : Type) [CommRing R] (N : ℕ) (hN : 0 < N)
{a b d : ℤ} (hd : d + a = b)
(s : HR (pnBase R N) (PNTwist R N d) 0)
(x : HR (pnBase R N) (PNTwist R N a) 0)
(y : HR (pnBase R N) (PNTwist R N (-b-N-1)) N)
```

`serrePairingPN_mul_natural` proves

```lean
serrePairingPN R hN b (twistCup0 R N hd 0 s x) y =
  serrePairingPN R hN a x
    (twistCup0 R N (show d + (-b-N-1) = -a-N-1 by omega) N s y)
```

It follows from `globalSectionMul_transpose_square`, an equality of the actual
O-linear sheaf maps, and the existing H0/global-section and cohomology functor
identities. It imports `ActualMatrix.lean`; `serrePairingPN` is the existing
multiplication followed by the normalized Laurent trace. `p1X0Class` uses the
accepted monomial basis with exponents (1,0). `p1X0_trace_transpose` specializes
the square to X₀:O(-3)→O(-2), paired with O(0)→O(1).

## Exact remaining type/naturality mismatch

S5A's existing `serreDualityPN` (AllDegrees.lean:15–18) returns

```lean
HR (pnBase R N) (PNTwist R N (-n-N-1)) (N-q) ≃ₗ[R]
  Module.Dual R (HR (pnBase R N) (PNTwist R N n) q)
```

`serreCoefficientComparison` (AllDegreeCoefficients.lean:11–19) has the same
cohomology-level result for P⊗O(n), assuming P is a finite projective R-module.
Its naturality theorem varies a coefficient map `P →ₗ[R] Q` at one fixed twist.
Neither output has the `HomologicalComplex.Hom` type required as a map into a
mapping cone or a dual cochain complex. `ActualMatrix.serrePairingPN_matrix`
fixes the normalization of that cohomology pairing; it supplies no all-cochain
pairing or Leibniz/differential identity.

There are two precise unresolved applications:

- The actual `s3bTwistDifferential` is a sheaf morphism between separately
  constructed finite twist sums. The proved multiplication square takes a
  genuine global section s. An identification of every actual matrix entry
  with `globalSectionMul s`, and the corresponding actual transpose sheaf map,
  has not been constructed. It cannot be replaced with the fixed-twist
  `projectiveCoefficientMap` by a type cast.
- Even after that identification, the normalized term comparison must be
  realized on the actual Čech complexes (or through actual compatible
  finite-projective replacements), with the differential square proved.
  Equalities on cohomology alone are not that cochain map.

A precise smallest missing all-cochain interface can be written using the
existing objects. Set Cₙ to
`sheafCechComplex (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N)` and
Dₙ to the same actual complex for O(-n-N-1). One needs an actually constructed
base-linear pairing of type

```lean
τ : ∀ (p q : ℕ), p + q = N →
  (Cₙ.X p) →ₗ[R] (Dₙ.X q) →ₗ[R] R
```

with the chain identity, whenever p+q+1=N,

```text
τ_(p+1,q)(d_C x, y) + (-1)^p τ_(p,q+1)(x, d_D y) = 0,
```

and the actual varying-twist transpose identity
`τₙ(x, g(y)) = τₘ(f(x), y)` on all complementary cochain degrees, where f is
induced by the actual sheaf map and g by its actual dual map. The resulting
comparison must induce the existing S5A normalization and be proved a
quasi-isomorphism before invoking the ordinary cone construction. This is an
UNPROVED required target, not a new declaration that assumes the desired result.
A compatible map through verified finite-projective replacements would also
suffice if its actual maps and trace agreement are established.

The scalar regression must retain the complex and its derived torsion. For
example, over R=ℤ with a=2 and horizontal degrees -1,0, [R --2→ R] has cokernel
ℤ/2 in degree 0, while its derived dual has ℤ/2 in degree 1. Substituting only
the ordinary dual of that cokernel loses the required contribution. This is
mathematical guidance for the pending regression, not a new checked theorem.

Stop here at the requested first-consumer boundary. No conditional duality
wrapper, new broad duality library, or further prerequisite tranche is added.
The proposed later long-resolution cone-amplitude bounds remain unproved.

## Verification scope

Exact focused receipts:

- S3BTwoTermCech: `verification/s6-two-term-trace-20261003/S3BTwoTermCech-20261003T193956.json`, PASS at 2026-10-03T19:40:16.861154+00:00; source SHA256 `b869a6d357c099cf6c424860912b5dce5750b7bfbb0a105df49141d168150384`.
- TwistTraceNaturality: `verification/s6-two-term-trace-20261003/TwistTraceNaturality-20261003T194314.json`, PASS at 2026-10-03T19:43:45.010654+00:00; source SHA256 `5126e020dbb42df85c0aaba4986830d0c288eed805e679c0d8132b3707acf04a`.

The first trace attempt failed only at local elaboration and was repaired before
the passing retry; its failed receipt is retained. No compiler memory/admission
cap was changed. Lean 4.28.0, all nine external package heads and the unchanged
recursive sources were validated by `.verification/TWO_TERM_REQUIRED_CACHE_REUSE.json`.
No full-repository build or GitHub CI pass is claimed.

`S3BTwoTermTraceAudit.lean` passed at 2026-10-03T19:51:27.363978+00:00.
All ten named closures use only `propext`, `Classical.choice`, and `Quot.sound`.
Its exact output, receipt, and parsed gate are included with this snapshot.
