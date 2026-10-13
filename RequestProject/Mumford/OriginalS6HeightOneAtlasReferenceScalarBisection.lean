module

public import RequestProject.Mumford.OriginalS6HeightOneNormReferenceScalars
public import RequestProject.Mumford.OriginalS6HeightOneFullAtlasPositiveNorm
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# G1.9 H11 — EXACT change-of-atlas determinant scalars in ORIGINAL S6 bases

H10 produced the real positive finite-flat norm on the original
geometric local exterior/dual lines, natural under arbitrary original
omega atlases a,b. G1.8 transported that map to the unchanged original
S6 fractional Q2/Q1 and P/B ideals using actual local geometric bases
and nonzero normalized determinant scalars δT, δP, δB.

Those scalars depend on the LOCAL CHOICE OF FRAME, even though their
original fractional ideals do not. Equality of ideal SPANS alone does
not prove that the two resulting R_v-linear NORM MAPS coincide.

Here we compute exactly what still has to be checked.

(1) For any original S6 determinant datum p and ANY two genuine
K-bases b,c of its original generic H0 space, construct the
nonzero transition scalar
  g(b,c;p) := determinantScalar
    (localReferenceReindex p b) (localReferenceReindex p c) (refl K).
The pre-existing native determinantScalar_trans proves
  δ(b,p) = δ(c,p) * g(b,c;p).
This formula uses the original p.basis on BOTH sides, with the
same Fin p.rank index; no permutation sign is discarded.
The transition scalars form an actual three-basis cocycle.

(2) Specialize to the TRUE geometric local B/P/T bases transported
to the original S6 generic spaces at one height-one prime v, for
T = original omega² quotient Q2, P = omega quotient Q1 and B the
same original Cartier divisor algebra. Obtain concrete cT,cP,cB.

(3) For the ACTUAL change-of-basis scalars the positive local norm
coordinate changes by EXACTLY
       rho_v(a) = rho_v(b) * cP²/(cT*cB),
where
       rho_v = δP²/(δT*δB).
This is a field-level equality of specified normalized coordinates,
not a Picard-class statement or an asserted naturality of a norm line.

(4) Because rho_v(b), cT and cB are nonzero, the equality
       rho_v(a) = rho_v(b)
is equivalent to the precise quadratic determinant transition
       cP² = cT*cB.
The last equation must be derived from the ACTUAL original
multiplication m : P tensor_B P ~= T and its H10 atlas
naturality, not assumed merely because the ideals agree.

Thus the remaining G1.9 source-to-original-S6 transport
naturality is bisected to a specific, checkable quadratic
determinant equation on the real original local bases,
followed by a map-level identification in the fixed S6 ideals.
Do not mark global norm gluing or Mumford-13 as complete.

UNCOMPILED source candidates; NO Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section DeterminantReferenceTransition

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]
  {n m : ℕ}

/-- The normalized transition between TWO actual local generic
reference bases, both reindexed to the SAME original S6 p.rank.
The scalar is not defined using the desired norm map. -/
noncomputable def originalLocalReferenceChangeScalar
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) : K :=
  determinantScalar (localReferenceReindex p b)
    (localReferenceReindex p c)
      (LinearEquiv.refl K (K ⊗[R] M))

theorem originalLocalReferenceChangeScalar_ne_zero
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) :
    originalLocalReferenceChangeScalar p b c ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- EXACT determinant-coordinate transformation on the fixed
original S6 generic basis, including original Fin-index
reindexing and all determinant signs:

    δ(b,p) = δ(c,p) * g(b,c;p).

The proof is the NATIVE determinantScalar_trans theorem,
not an ideal-class or free-rank argument. -/
theorem originalLocalReferenceScalar_change
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) :
    originalLocalReferenceScalar p b =
      originalLocalReferenceScalar p c *
        originalLocalReferenceChangeScalar p b c := by
  simpa only [originalLocalReferenceScalar,
    originalLocalReferenceChangeScalar,
    LinearEquiv.refl_trans] using
    (determinantScalar_trans
      (localReferenceReindex p b)
      (localReferenceReindex p c)
      p.basis
      (LinearEquiv.refl K (K ⊗[R] M))
      (LinearEquiv.refl K (K ⊗[R] M)))

/-- The exact three-frame composition of the original S6
transition scalars. It preserves the total determinant sign
of the ordered original reference bases. -/
theorem originalLocalReferenceChangeScalar_trans
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M))
    {q : ℕ}
    (d : Module.Basis (Fin q) K (K ⊗[R] M)) :
    originalLocalReferenceChangeScalar p b d =
      originalLocalReferenceChangeScalar p c d *
        originalLocalReferenceChangeScalar p b c := by
  simpa only [originalLocalReferenceChangeScalar,
    LinearEquiv.refl_trans] using
    (determinantScalar_trans
      (localReferenceReindex p b)
      (localReferenceReindex p c)
      (localReferenceReindex p d)
      (LinearEquiv.refl K (K ⊗[R] M))
      (LinearEquiv.refl K (K ⊗[R] M)))

end DeterminantReferenceTransition

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

/-- Real local geometric omega/Q1 reference transition at the
same original height-one prime, in its FIXED global S6 p.basis. -/
noncomputable def originalOmegaQ1AtlasChangeScalar : K :=
  originalLocalReferenceChangeScalar
    (originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne)
    (originalOmegaLocalBasisInS6K v C E a)
    (originalOmegaLocalBasisInS6K v C E b)

/-- The true squared-sheaf/Q2 reference transition, using the
actual original squared differential coefficient bases from m. -/
noncomputable def originalOmegaSquaredQ2AtlasChangeScalar : K :=
  originalLocalReferenceChangeScalar
    (originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C))
    (originalOmegaSquaredLocalBasisInS6K v C E a)
    (originalOmegaSquaredLocalBasisInS6K v C E b)

/-- Finite original Cartier algebra determinant transition on the
SAME original B, not an arbitrary second reference space. -/
noncomputable def originalCartierBAtlasChangeScalar : K :=
  originalLocalReferenceChangeScalar
    (originalCartierBGlobalDetData C E)
    (originalBLocalBasisInS6K v C E a)
    (originalBLocalBasisInS6K v C E b)

theorem originalOmegaQ1AtlasChangeScalar_ne_zero :
    originalOmegaQ1AtlasChangeScalar v C E a b ≠ 0 :=
  originalLocalReferenceChangeScalar_ne_zero _ _ _

theorem originalOmegaSquaredQ2AtlasChangeScalar_ne_zero :
    originalOmegaSquaredQ2AtlasChangeScalar v C E a b ≠ 0 :=
  originalLocalReferenceChangeScalar_ne_zero _ _ _

theorem originalCartierBAtlasChangeScalar_ne_zero :
    originalCartierBAtlasChangeScalar v C E a b ≠ 0 :=
  originalLocalReferenceChangeScalar_ne_zero _ _ _

/-- EXACT original S6 Q1 normalized generator transition. -/
theorem originalOmegaQ1LocalScalar_atlasChange :
    originalOmegaQ1LocalScalar v C E a =
      originalOmegaQ1LocalScalar v C E b *
        originalOmegaQ1AtlasChangeScalar v C E a b :=
  originalLocalReferenceScalar_change _ _ _

/-- EXACT original S6 Q2 normalized generator transition. -/
theorem originalOmegaSquaredQ2LocalScalar_atlasChange :
    originalOmegaSquaredQ2LocalScalar v C E a =
      originalOmegaSquaredQ2LocalScalar v C E b *
        originalOmegaSquaredQ2AtlasChangeScalar v C E a b :=
  originalLocalReferenceScalar_change _ _ _

/-- Exact actual original Cartier B local determinant coordinate
transition, even if the local integral basis was constructed
noncomputably and differs between atlases. -/
theorem originalCartierBLocalScalar_atlasChange :
    originalCartierBLocalScalar v C E a =
      originalCartierBLocalScalar v C E b *
        originalCartierBAtlasChangeScalar v C E a b :=
  originalLocalReferenceScalar_change _ _ _

/-- Pure field algebra for the POSITIVE ratio; the orientation of
T, P and B follows the original determinant quotient
T/P -> P/B, including the squared P numerator. -/
private theorem positiveNormRatio_change
    (p t d cp ct cd : K)
    (ht : t ≠ 0) (hd : d ≠ 0)
    (hct : ct ≠ 0) (hcd : cd ≠ 0) :
    (p * cp)^2 / ((t * ct) * (d * cd)) =
      (p^2 / (t*d)) * (cp^2 / (ct*cd)) := by
  field_simp [ht, hd, hct, hcd]
  ring

/-- **G1.9 EXACT change-of-atlas positive scalar.**
Every term is computed from the TRUE original Cartier local
B/P/T bases and the SAME original S6 global reference bases:

  rho_v(a) = rho_v(b) * cP(a,b)^2/(cT(a,b)*cB(a,b)).

This equality does NOT posit atlas-independence; it exposes
the exact residual unit factor that must be killed. -/
theorem originalOmegaLocalPositiveNormScalar_atlasChange :
    originalOmegaLocalPositiveNormScalar v C E a =
      originalOmegaLocalPositiveNormScalar v C E b *
        ((originalOmegaQ1AtlasChangeScalar v C E a b)^2 /
          (originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
           originalCartierBAtlasChangeScalar v C E a b)) := by
  have hp := originalOmegaQ1LocalScalar_atlasChange v C E a b
  have ht := originalOmegaSquaredQ2LocalScalar_atlasChange v C E a b
  have hb := originalCartierBLocalScalar_atlasChange v C E a b
  have ht0 := originalOmegaSquaredQ2LocalScalar_ne_zero v C E b
  have hb0 := originalCartierBLocalScalar_ne_zero v C E b
  have hct := originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b
  have hcb := originalCartierBAtlasChangeScalar_ne_zero v C E a b
  unfold originalOmegaLocalPositiveNormScalar
  rw [hp, ht, hb]
  exact positiveNormRatio_change
    (originalOmegaQ1LocalScalar v C E b)
    (originalOmegaSquaredQ2LocalScalar v C E b)
    (originalCartierBLocalScalar v C E b)
    (originalOmegaQ1AtlasChangeScalar v C E a b)
    (originalOmegaSquaredQ2AtlasChangeScalar v C E a b)
    (originalCartierBAtlasChangeScalar v C E a b)
    ht0 hb0 hct hcb

/-- The exact remaining scalar equation in G1.9 is
cP^2 = cT*cB.  If geometric multiplication naturality
yields it, the ACTUAL original S6 rho-factor is independent
of the choice of original affine omega atlas. -/
theorem originalOmegaLocalPositiveNormScalar_atlasIndependent_of_square
    (hSquare :
      (originalOmegaQ1AtlasChangeScalar v C E a b)^2 =
        originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
          originalCartierBAtlasChangeScalar v C E a b) :
    originalOmegaLocalPositiveNormScalar v C E a =
      originalOmegaLocalPositiveNormScalar v C E b := by
  rw [originalOmegaLocalPositiveNormScalar_atlasChange v C E a b,
      hSquare, div_self (mul_ne_zero
        (originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b)
        (originalCartierBAtlasChangeScalar_ne_zero v C E a b)),
      mul_one]


/-- **EXACT remaining original-S6 normalization obstruction.**
The positive norm K-reference scalar is atlas-independent
IF AND ONLY IF the concrete determinant transitions of the
actual original local omega, omega² and finite Cartier
algebra frames satisfy

    cP(a,b)^2 = cT(a,b) * cB(a,b).

This is a genuine field equality, not an equality of
principal ideals modulo units. No norm naturality is used
to prove the equivalence; it follows from the preceding
explicit determinantScalar calculation and nonvanishing. -/
theorem originalOmegaLocalPositiveNormScalar_atlasIndependent_iff_square :
    (originalOmegaLocalPositiveNormScalar v C E a =
        originalOmegaLocalPositiveNormScalar v C E b) ↔
      (originalOmegaQ1AtlasChangeScalar v C E a b)^2 =
        originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
          originalCartierBAtlasChangeScalar v C E a b := by
  rw [originalOmegaLocalPositiveNormScalar_atlasChange v C E a b]
  have hNorm := originalOmegaLocalPositiveNormScalar_ne_zero v C E b
  have hDen : originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
      originalCartierBAtlasChangeScalar v C E a b ≠ 0 :=
    mul_ne_zero
      (originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b)
      (originalCartierBAtlasChangeScalar_ne_zero v C E a b)
  constructor
  · intro h
    have hFrac :
        (originalOmegaQ1AtlasChangeScalar v C E a b)^2 /
          (originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
            originalCartierBAtlasChangeScalar v C E a b) = 1 := by
      apply mul_left_cancel₀ hNorm
      simpa only [mul_one] using h
    have hProd := (div_eq_iff hDen).mp hFrac
    simpa only [one_mul] using hProd
  · intro h
    rw [h, div_self hDen, mul_one]

end ArithCoh.Mumford.OriginalS6Divisor
