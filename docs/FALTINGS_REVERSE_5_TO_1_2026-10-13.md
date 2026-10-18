# Faltings reverse bisection — gap 5, iteration 78 (2026-10-13)

Branch `codex/faltings-branch`. The requested work order is **5 → 4 → 3 → 2 → 1**.

## Gap 5 is split at the actual original theorem endpoints

F5-RR: Theorem 3 requires three geometric Euler-characteristic increments
(horizontal, vertical, infinite), true divisor generation and principal
invariance. It does not require Noether to supply its base χ(O).

F5-Noether: Theorems 6–7 require one global intrinsic Mumford section,
its exact finite-node orders and archimedean metric/δ/η normalization.
Existing standard-node length formulas are local only.

F5-zeta: Theorems 8–9 require the actual effective-divisor/section-unit
classification, original fixed-class Green series residue, uniform
Hodge/Jensen bounds and finite-cover geometry. The rank-one ideal-class
pole is not a substitute.

F5-degeneration: the separate 2021 paper requires an actual moving
semistable/plumbing family with global periods and Green/δ limits.

### Iteration 78 — concrete first RR leaf

The original finite horizontal Cartier `E.D` had its fibre kernel
established on `Γ(E.D,⊤)`, but the original local intersection length
is a stalk calculation. Rather than assuming its stalk kernel equality,
`RequestProject/Faltings/Calculus/ForwardVerticalAffineOpenKernel.lean`
now proves an exact **actual original scheme** kernel on **every affine
open** `U∈E.D.affineOpens` at a true number-field closed prime v, by
instantiating the already-established ring pushout theorem to the genuine
scheme pullback `U×_{Spec O_K} Spec κ(v)`. It constructs the actual
quotient/fibre-section ring equivalence.

The first remaining vertical leaf is the faithful compatibility of
these true affine-open kernel descriptions under their restriction to
neighbourhoods and stalk localization; then identify the **surface**
vertical ideal under the original horizontal immersion with that stalk
kernel (the previously isolated
`originalHorizontalVertical_kernelBaseChangeCondition`). This will
yield finite local length via existing `ForwardVerticalFibreStalkArtinian`.

### Gap ledger after iteration 78

| Order | Gap | State |
|---|---|---|
| **5** | Original affine-open vertical fibre kernel and quotient at every U | **U, new source** |
| **5** | Affine→original stalk kernel; actual horizontal/vertical increment | **M, immediate leaf** |
| **5** | Other RR increments; Noether; original divisor zeta; 2021 degeneration | **M** |
| 4 | Smooth Green O(p); H¹ determinant, theta metric insertion | **M** |
| 3 | Descended original universal degree-two Cartier divisor | **M** |
| 2 | Scheme-morphism gluing / categorical quotient | **M** |
| 1 | Sheaf descent on arbitrary quotient/target affine opens | **M** |

**Acceptance:** sources are uncompiled U, no new axiom or replacement
of the original surface geometry. No Lean/Lake/CI/kernel/axiom receipt
and no completed Faltings major theorem are claimed.


## Iteration 79 — gap 4 (reverse order): genuine pole coefficient uniqueness

After gap 5's original affine-open vertical-fibre kernel, proceed to the
earlier Faltings metric obstacle. The source already has:
- intrinsic original O(p) Green norm on all off-pole point fibres;
- a true positive smooth Cartesian-pole coefficient from the original
  global normalized Green regular part;
- agreement of the two norms for every vector on a punctured pole chart;
- same-principal equation-change coherence.

**New module:** `RequestProject/Archimedean/ComplexFibreOriginalGreenPoleCoefficientUniqueness.lean`.

**First bisection:** if two continuous Hermitian frame coefficients agree
on a punctured genuine complex chart around the pole, equality of
their pole values follows from limits through the punctured-neighborhood
filter. The new source establishes this uniqueness principle with the
pinned Hausdorff limit uniqueness theorem.

**Original specialization:** the second coefficient is not a chosen
scalar: it is `complexFibreOriginalGreenPointCoefficient` derived from
the global normalized Green. Its continuity at z=0 follows from
`complexFibreOriginalGreenCanonicalSection_smooth_near_pole`.
Consequently a second continuous coefficient agreeing with the
true off-pole Green coefficient cannot have a different pole value.

**Gap-4 remaining:** produce the entire genuine smooth Hermitian
line-bundle atlas, prove arbitrary Cartier-neighborhood overlap laws
on the actual original complex fibre, identify the chosen area with
Faltings's canonical Bergman/Hodge area, and attach the original
two-degree determinant insertion and theta descent. Pointwise Hermitian
cores and this pole uniqueness are not yet such an atlas.

**Gap-5 remaining:** original affine→stalk vertical kernel and all
the terminal RR/Noether/zeta/2021 hypotheses listed above.

**Next work order:** gap 3 (actual universal length-two Cartier descent),
then gap 2 (nonaffine scheme quotient gluing), then gap 1 (local
structure-sheaf descent). They remain open.

**Validation:** source-only U, no Lean/Lake/CI/kernel; no arbitrary
new metric or axiom was introduced.


## Iteration 80 — gap 3: the ACTUAL original universal double over Q

The existing geometry has the ORIGINAL ordered
`D₂=V(ker(s₁)ker(s₂)) ⊂ T=X_ℂ×B` for
`B=X_ℂ×_ℂ X_ℂ`, a genuine finite-flat degree-two
`d:D₂→B` (source U), the actual involution `τ_D`, and
its cartesian compatibility with the true base swap `τ_B`.
The existing glued quotient q:B→Q is finite, surjective and
swap invariant at source under the original smoothness.

**First reverse missing edge:** the original family must carry
a REAL, scheme-theoretic map to that same Q and be invariant
under the original involution. This is not supplied by the
topological orbit quotient alone.

New source
`ComplexFibreOriginalOrderedDoubleToSymmetric.lean`:
construct `h=d≫q:D₂→Q`, derive `τ_D≫h=h` as a literal
scheme-morphism equality from the original cartesian swap,
and derive `IsFinite h` from the actual two finite factors.
Both genuine tautological sections `j₁,j₂:B→D₂` are
proved to compose with h to the same q:B→Q, including collision.

**Gap-3 remaining:** this map D₂→Q is generally finite
of generic rank FOUR, not itself the descended universal
degree-two divisor. Construct the quotient of the actual
D₂ by τ_D over Q and its canonical closed immersion into
`X_ℂ×Q`, identify its inverse image under q with the original
product Cartier ideal scheme (including nilpotent diagonal),
and prove effective Cartier plus finite-flat RANK TWO on Q.
Do not incorrectly identify the four-to-one composite with
the desired descended rank-two map, and do not postulate
faithfully flat q without proof.

Gap 4's global metric atlas remains M; gap 5's terminal
theorems remain M. Next, gap 2: scheme-map coequalizer
gluing; then gap 1: local structure-sheaf descent.

**Validation:** source-only U; no Lean/Lake/CI/kernel.


## Iteration 81 — gap 2: real SCHEME quotient factor into one affine open of a nonaffine target

The prior global fixed-ring quotient theorem only handled targets
`Spec R` and provided true, not merely continuous, scheme morphisms.
Iterations 73–77 already descend the underlying topological map for
arbitrary scheme targets. We now solve the next **real scheme-morphism**
case rather than simply restating that continuous descent.

For any scheme `Y` (not assumed affine), actual affine open `V⊆Y`
and swap-invariant original `f:B→Y` with `f(B)⊆V`, the new
`ComplexFibreOriginalSymmetricTargetAffineOpenFactor.lean`:

1. Constructs the literal original restricted `f_V:B→V.toScheme`
   by the actual `IsOpenImmersion.lift`, with `f_V≫V.ι=f`.
2. Derives **scheme-level** swap invariance of `f_V` by monicity
   of the *same* original target open immersion.
3. Uses `V.toScheme.isoSpec` and the previous genuine global
   affine quotient factor to construct **an actual scheme morphism**
   `g:Q_glued→Y` with exact `q≫g=f`, whose image remains in V.
4. Proves uniqueness of this SCHEME morphism among factors landing
   in the same V, by lifting a competing factor through V.ι
   and applying the original affine quotient cancellation.

This is strictly stronger than a factorization of underlying continuous
maps. It does NOT prove the unrestricted nonaffine quotient when the
original image meets multiple target affine opens.

**Gap 2 next remaining leaf:** descend actual quotient-scheme
restrictions `q^{-1}(W)→W` for target chart preimages whose W⊆Q
need not be affine, with genuine fixed-ring section maps; then glue
the scheme factors on a finite/locally finite affine cover of Y.

**Gap 1 remains independently essential:** for these restrictions
prove the true local invariant sheaf comparison (including nested
quotient charts and arbitrary saturated opens). Reuse existing
`ComplexFibreOriginalSymmetricOriginalFixedLocalization` and
`ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement`.
Once 1 is produced, feed it back into 2; ordering is reverse dependency
selection, not a claim the mathematical dependencies can be inverted.

Earlier gap 3 remains missing actual degree-two Cartier descent;
gap 4 missing global Green smooth atlas/theta insertion; gap 5
missing original arithmetic RR/Noether/zeta/semistable major endpoints.

**Acceptance:** new source U, no Lean/Lake/CI/kernel verification.


## Iteration 82 — gap 1: ALL true original fixed-principal quotient opens

Bisection starts from the true desired local structure-sheaf equalizer
for `q:B→Q_glued`. On each original affine pair chart
`B_U=U×_ℂU`, the existing original invariant sheaf maps
were proved only for orbit-norm denominators `n=aτ(a)`.
But an arbitrary principal target open `D(s)` in the ACTUAL
fixed-ring quotient `Q_U=Spec(A_U^τ)` can be written as an
existing norm-open: for the **same original coefficient** `a=s`,
`τ(s)=s`, so `n=s²` and `D(s²)=D(s)`.

New source
`ComplexFibreOriginalSymmetricFixedPrincipalDescent.lean` constructs:

1. The exact fixed-coefficient identity `N_τ(s)=s²` on
   `Γ(B_U,O)^τ`, without reducedness or complex closed points.
2. Equality of the TRUE quotient principal `D_{Q_U}(s)` with
   the pre-existing orbit-norm target open and equality of its
   source with `D_{B_U}(s)`, via pinned prime-spectrum and
   scheme basic-open power formulas.
3. The honest scheme-theoretic Cartesian restriction square
   `D_B(s)→D_Q(s)` over the already constructed original q_U.
4. An exact `IsLocalization.Away s` result for the
   **original fixed Γ-sheaf** on the actual source D_B(s),
   using the existing original fixed-localization and an explicit
   square-denominator clearing lemma. This removes the former
   artificially norm-shaped restriction on the denominator.

**First remaining gap-1 leaf:** identify the resulting
`IsLocalization.Away s` universal map with the genuine
`(q_U|D(s)).appTop` on the SAME original quotient principal open
and prove restriction compatibility on arbitrary intersections.
Then glue the local sheaf maps over arbitrary quotient opens,
including intersections of different original U,V charts;
use this to close the missing gap-2 nonaffine multi-chart gluing.
The source does NOT claim all arbitrary sheaf equalizers or the
complete quotient theorem.

**Remaining earlier gaps:** gap 5 original arithmetic RR/
Noether/zeta/2021, gap 4 global Green metric/theta, gap 3 genuine
rank-two Cartier descent, gap 2 target multi-chart descent.

**Validation:** source-only U; Lean/Lake/kernel were not run.


## Iteration 83 — gap 1 bisection refinement: canonical fixed-principal Γ equivalence

The iteration-82 actual fixed-principal localization `IsLocalization.Away s T`
is now promoted to the **canonical algebra equivalence**
`Localization.Away s ≃ₐ[S] Γ(D_A(s),O)^(τ|D_A(s))` on the
SAME original sheaf, for EVERY original fixed s∈S=Γ(B_U,O)^τ.
The original source involution, restriction map and ℂ scalar
structure are retained: `ComplexFibreOriginalSymmetricFixedPrincipalSheafEquiv.lean`
builds the actual equiv via the pinned `IsLocalization.algEquiv`,
its full regular-section ring hom, and the literal original
restriction equation on all invariant coefficients.

This supplies an exact true-original local fixed-ring sheaf
equalizer on ALL affine-chart principal opens; not just on a
finite chosen orbit-norm cover. The homogeneous coefficient
normalization is derived from `AlgEquiv.commutes`, not added
as a compatibility axiom. A final ring hom extensionality
statement rules out independent rescalings on the localized
coefficient ring.

**First remaining sheaf gap:** compare the very same canonical
map with the *geometric* restriction
`(q_U∣D(s)).appTop` as a morphism of the original quotient
principal-ring sheaf, then prove naturality for all inclusions
and common refinements across distinct original quotient charts.
Only after the sheaf maps glue can gap 2's full nonaffine
scheme quotient be completed.

All five user-requested priorities have now been traversed
in exact order 5→4→3→2→1, with two extra bisections on gap 1.
The endpoint and acceptance boundaries for 5,4,3,2 remain
as recorded. This is source U, not a kernel-verified completion.


## Iteration 84 — reverse gap 5: original vertical ideal directly from the base prime

**Leaf closed at source:** `OriginalVerticalIdealFromBase.lean` gives the
actual identity `I(X_v/X) = I(Spec κ(v)/Spec O_K).comap C.f` and
the exact restriction `I_v.comap E.ι = I_base.comap (E.ι ≫ C.f)`.
It independently identifies the true meeting fibre immersion kernel
with that same pulled-back base ideal. These are **sheaf equalities**,
not hypothetical intersection-length coefficients; they reuse pinned
closed-immersion kernel/base-change and `IdealSheafData.comap_comp`.

**First missing leaf:** prove the stalk localization comparison
`ker(O_(E,e)→O_(E_v,z)) = image(I_v(x)→O_(E,e))` using the genuine
affine ring-pushout quotient of iteration 78 and actual stalk germs.
Then use the existing Artinian finite-length producer to obtain the
H×V finite contribution and original vertical Euler increment.

**Gap 5 status:** U-84 for the direct original sheaf producer; M for
the stalk/kernel, actual RR, Noether, zeta and 2021 endpoints.

**Acceptance:** no compiler, kernel, or axiom audit. Original
mathematical hypotheses and surface maps unchanged; no `sorry`.


## Iteration 85 — reverse gap 4: intrinsic O(p) off-pole Green norm is unique

The original dual ideal fibre `O(p)|_q` is a genuine sheaf-pullback
line for every original complex point q ≠ p. The previously constructed
`sectionCartierDualOffPoleCoordinate` takes the **actual canonical
section** to 1. The new module
`ComplexFibreOriginalGreenDualNormUniqueness.lean` proves that
every original dual fibre vector v is its intrinsic coordinate times
that same canonical section. Thus any scalar-homogeneous candidate
norm N satisfying `N(s_p(q))=G(p,q)` necessarily obeys
`N(v)=|coordinate(v)| G(p,q)` for **ALL** vectors.

This removes any possibility of an independent off-pole metric
normalization while retaining the genuine original global Green
function and original O(p) sheaf. The pole value itself is constrained
by iteration 79's punctured-continuation uniqueness.

**First missing gap-4 leaf:** show the smooth pole Cartier
coefficient and intrinsic off-pole family form a genuine global
smooth Hermitian metric on the original line sheaf under arbitrary
chart transitions. Then attach Faltings's actual canonical
Bergman/Hodge form and the original arithmetic determinant insertion
square/theta descent.

**Status:** U-85 source candidate. No new metric existence or
curvature theorem has been claimed; no Lean/kernel check.


## Iteration 86 — reverse gap 3: actual ℂ-base and symmetric relative incidence

The preceding iteration 80 constructed merely `D₂→Q`; this
was not sufficient even to STATE the universal divisor as a
closed subscheme of the original relative curve over Q.

New source `ComplexFibreOriginalSymmetricRelativeTotal.lean`
uses the genuine original global affine-target quotient property to
descend the ordered parameter's REAL structure map `B→Spec ℂ`
to a scheme morphism `Q→Spec ℂ`, with exact original
`q≫β_Q=β_B` normalization. Therefore the original relative
total scheme `X_ℂ×_(Spec ℂ)Q` is now concretely defined.

By the real pullback universal property the new source constructs
`X_ℂ×B→X_ℂ×Q`, identity on the original curve coordinate
and q on the ordered parameter. The original total-space
swap leaves this map invariant as an equality of scheme maps.
Composing the true original `D₂↪X_ℂ×B` produces an ACTUAL
scheme incidence map `D₂→X_ℂ×Q`, whose invariance under
the exact original doubled-subscheme swap is proved.
Its Q-coordinate is proved to equal the iteration-80 map.

**First remaining gap-3 leaf:** form the actual finite-group
quotient of `D₂` (or descend its ideal) within this
explicit original relative total, identify its pullback with
the original nonreduced product-ideal double, prove the
resulting ideal invertible and its family finite-flat
of degree two. No invalid generic-rank-four→rank-two inference
is made here.

**Status:** U-86 source candidate; no Lean/kernel verification.


## Iteration 87 — reverse gap 2: full SCHEME gluing from minimal original local producers

Previously the nonaffine argument ended at a continuous
`Q→Y` and an actual scheme-factor case when f(B)
lay in one affine open of Y. The true original quotient
`Q=colimit_U Spec Γ(B_U)^τ` already has a source-level
scheme colimit with strict nested transition maps.

New source `ComplexFibreOriginalSymmetricNonaffineCocone.lean`
takes ONLY the precise local-on-target scheme-morphism
producers for arbitrary target Y, on each original chart:
`g_U:Q_U→Y`, `q_U≫g_U=j_U≫f`, and left-cancellation
`q_U≫a=q_U≫b ⇒ a=b` for maps from Q_U to Y.
It then DERIVES the nested-chart cocycle
`t_UV≫g_V=g_U` by the ORIGINAL scheme q/r/t square
and the original source restriction. Thus the local
factors form an actual cocone of the preexisting
quotient scheme diagram, not a stipulated compatibility
system. The colimit.desc yields an actual `Q→Y` scheme map.
The same original ordered chart cover proves its full
scheme factorization `q≫g=f`; colimit.hom_ext and local
cancellation prove uniqueness.

**Status: C/U-87, conditional genuine mathematical gluing
consumer.** It does NOT take the final nonaffine coequalizer
or target transition cocycle as a premise. But the
genuine local factors and local nonaffine cancellation
remain M and cannot be inferred from surjectivity alone.
This is the exact first missing gap-2 interface to feed
the gap-1 arbitrary-open sheaf descent.

Gap 5 original vertical local length/RR etc M; gap 4
full smooth point metric/determinant/theta M; gap 3
universal Cartier descended scheme M.


## Iteration 88 — reverse gap 1: original geometric principal Γ map equals fixed-sheaf Γ map

Iteration 83 had a canonical fixed sheaf map from the full
`S[1/s]` to original `Γ(D_B(s),O)`, while the genuine
geometric `q_U` restriction was only normalized and
compared on the already constructed orbit-norm
localization `S[1/n]` for `n=aτ(a)`. Simply declaring
these carriers equal is invalid: the same target opens
`D(s)=D(s²)` do not mean `S[1/s]` and `S[1/s²]`
are definitionally the same rings.

**New `ComplexFibreOriginalSymmetricFixedPrincipalGeometricAgreement.lean`:**
construct the canonical `S`-algebra equivalence
`S[1/s]≃S[1/s²]` using the actual localization
universal property; specialize it to the original
fixed coefficient `n=Nτ(s)=s²`. Compose it with the
preexisting **geometrically defined** q_U normalized
restriction ring map into `Γ(D_B(s),O)`. Then prove
this entire ring map equals the independent original
fixed-sheaf localization map, using the original
coefficient normalization and pinned
`IsLocalization.ringHom_ext`. The equality holds for
ALL localized sections, not just coefficients in S.

This is a source-level concrete mathematical interface:
the local original q-induced Γ restriction and the
local original invariant Γ inclusion now have the same
canonical normalization for EVERY fixed principal s.

**Next gap-1 producer (M):** verify naturality on arbitrary
nested principal localizations and common refinements of
different original affine curve U,V; then identify the
resulting genuine quasi-coherent/sheaf equalizer on all
Q opens. The nonaffine local factor/cancellation inputs
of iteration 87 can then be produced, yielding gap 2.

**Acceptance:** U-88 source; no Lean/Lake/kernel receipt;
no assertion that full Faltings or nonaffine quotient
is now kernel-accepted.


## Iteration 89 — reverse gap 5: exact localization of original vertical-fibre kernel

The source now applies the PINNED mathematical theorem
`IsLocalization.ker_map` to the **actual** section map
`g:Γ(E.D,O)→Γ(E_v,O)` of the genuine finite-horizontal/vertical
scheme fibre. For any original prime q of Γ(E.D), write
`M=q.primeCompl`, `T=g(M)`. The new module
`OriginalVerticalFibreLocalizedKernel.lean` proves
`ker(M⁻¹g)=M⁻¹ ker(g)`, in literal ideal-map notation, and
replaces `ker(g)` by the already constructed original
Dedekind residue-prime ideal. No extra local kernel equation
or intersection length is assumed.

This is the first genuine algebraic LOCALIZATION bridge
after the global Γ-kernel and arbitrary-affine-open
results (iterations 78/84). The remaining original
geometric leaf is to identify the corresponding localized
source/target with the actual stalks of E and E_v at
a meeting point, then transport the true vertical
surface-stalk ideal through E.ι. The existing Artinian
local-length result can then be applied.

**Status:** source U (no Lean/kernel receipt); arithmetic RR,
Noether, class-zeta and degeneration major endpoints remain M.


## Iteration 90 — reverse gap 4: actual reciprocal off-pole Green-fibre isometry

The original complex curve provides the genuine *different*
dual Cartier fibres `O(p)|q` and `O(q)|p` for p≠q,
with actual canonical sections and intrinsic complex-linear
coordinates. The new source
`ComplexFibreOriginalGreenSwapFibreIsometry.lean` defines
a canonical linear equivalence by matching these TWO real
Cartier coordinates, proves that it sends the true
canonical section on the first fibre to that on the
second, and derives its **norm isometry on every vector**
from iteration 85's uniqueness formula and the already
proved *original global Green reciprocity* `G(p,q)=G(q,p)`.

The essential mathematical gain is two-point OFF-DIAGONAL
isometric reciprocity on the actual original O(p) fibres,
not simply equality of numerical Green factors. No
independently assumed scalar frame or spectral norm enters.

**First remaining gap-4 leaf:** extend across coincident
points using the original Cartier two-jet/adjunction
data, then match the true two-term determinant insertion
map and its successive-order interchange. Global smooth
Hermitian atlas/theta and canonical Bergman normalization
remain open independently.

Status U-90, not Lean/kernel compiled.


## Iteration 91 — reverse gap 3: actual original relative-total Cartesian descent square

The original candidate quotient `q:B=X_ℂ×X_ℂ→Q`,
its genuine ℂ-structure morphism, and the actual
relative-total map `t:X_ℂ×B→X_ℂ×Q` existed in
iteration 86. The new
`ComplexFibreOriginalSymmetricTotalCartesian.lean`
proves the ENTIRE relative-total square over q is a
scheme-theoretic pullback, retaining nonreduced
original diagonal structure. It uses the original
two pullback universal properties, the established
q/base normalization and pinned `IsPullback.of_right`.

Consequently the map t is FINITE, using the original
finite q and genuine stability under base change.
No flatness (which does not follow from finiteness)
or effective ideal descent is assumed.

This is a geometric prerequisite for descending the
actual product Cartier ideal from T_B to T_Q.

**Next M leaf gap 3:** produce original scheme-theoretic
ideal descent for the product tautological ideal on
this square, compare its true invariant algebra and
nilpotent diagonal on quotient charts, then establish
invertibility and finite-flat rank two over Q.
The distinction between original generic rank-four
D₂→Q and the desired rank-two descended divisor
remains explicit.

**Status:** U-91, no Lean/kernel acceptance.


## Iteration 92 — reverse gap 2: genuine finite surjective quotient on target-affine opens

For any original involution-invariant SCHEME morphism
`f:B→Y`, arbitrary target scheme Y, and genuine target
affine open `V⊆Y`, iteration 76 constructed the original
quotient open `W⊆Q` with `q⁻¹W=f⁻¹V`.
The new `ComplexFibreOriginalNonaffineRestrictedQuotient.lean`
constructs the exact original restriction
`q_W : (f⁻¹V).toScheme → W.toScheme` using the
existing original open-immersion lift. It proves the
scheme-theoretic CARTESIAN square with original q,
deduces `IsFinite q_W` by finite base change, derives
its TRUE surjectivity from the existing global q, and
deduces that q_W is a topological quotient. No finite
or surjectivity hypothesis on the restricted map is added.

This is a concrete local geometric producer for the
missing nonaffine scheme categorical quotient, not
a claim that topological quotient maps have automatic
invariant-sheaf descent. In particular target W need
not be affine, and the true regular-section equalizer
on its original principal cover remains M.

**Next gap-2 leaf:** construct and compare actual
invariant Γ maps on a basis of W, then factor the
restricted f:B|O→V (affine) via q_W. Verify local
scheme-map existence and cancellation and feed
iteration 87's already proved (conditional) colimit cocone.

**Status:** source U-92. No Lean/kernel acceptance.


## Iteration 93 — reverse gap 1: actual normalized Γ maps commute on nested principal refinements

The previously constructed original geometric map
`φ_s:S[1/s]→Γ(D_{B_U}(s),O)` (iteration 88)
and its invariant-sheaf counterpart (iteration 83)
agreed at each isolated original fixed principal open.
Their naturality under RESTRICTION was still open.

New module
`ComplexFibreOriginalSymmetricFixedPrincipalNaturality.lean`:
for ANY original fixed coefficients s,t of
`S=Γ(B_U,O)^τ`, prove the ACTUAL original scheme
open containment `D_B(s*t)⊆D_B(s)`; define the
canonical localization homomorphism
`ρ:S[1/s]→S[1/(s*t)]` using pinned
`IsLocalization.Away.awayToAwayRight`; define the
literal sheaf restriction on the true open immersion
`D_B(s*t)→D_B(s)`.

The source then proves **whole-ring commutativity**
`res∘φ_s=φ_{s*t}∘ρ` by checking the original
coefficient normalization on the actual scheme
open restrictions and extending to arbitrary
fractions using pinned `IsLocalization.ringHom_ext`.
This is genuine one-chart Γ presheaf naturality,
not an independent chart normalization axiom.

**Remaining gap 1:** transport the same compatibility
across TWO DISTINCT original affine curve opens
U,V and their intersections; show the resulting
equalizer is a sheaf on every original glued
quotient-open W. Then use the gap-2 finite
surjective target-chart restriction and local
affine-target Γ factorization to discharge the
iteration-87 nonaffine colimit consumer.

**Status:** U-93 uncompiled candidate, no kernel receipt.


## Iteration 94 — gap 5 backward leaf: actual original prime-local E_v→E kernel

`OriginalVerticalFibreAtPrimeKernel.lean` proves (source U) that
the true geometric closed immersion `E_v→E` induces a surjection
`g:Γ(E,O)→Γ(E_v,O)` and that for each actual fibre prime z the
corresponding ring hom `g_(p,z):Γ(E,O)_p→Γ(E_v,O)_z` is surjective.
Using pinned `Submonoid.map_comap_eq_of_surjective` and
`IsLocalization.ker_map`, it proves
`ker g_(p,z)=(ker g) Γ(E,O)_p` and identifies `ker g`
with the earlier actual extended base-prime ideal.

Unlike iteration 89, the target is now the true prime-local
ring of the geometric fibre, not an unspecified image-localization.
Remaining: transport to actual sheaf stalks via `Spec.stalkIso`,
identify the surface vertical ideal under `E.ι`,
and obtain the real H×V local intersection length.

Status **U**, not Lean compiled. Final RR/Noether/zeta/2021
endpoints remain **M**.


## Iteration 95 — gap 4 reverse: involutive and unique original Green swap

The previous actual off-diagonal O(p)|q→O(q)|p linear
isometry (iteration 90) needed the group-action coherence
required by order-independence of point insertions.
`ComplexFibreOriginalGreenSwapCoherence.lean`
proves (U source) that the canonical map at (q,p)
is literally the inverse of the map at (p,q).
It also proves the **uniqueness** of any linear map
between these actual original dual Cartier fibres
that takes the global canonical O(p) section at q
to the corresponding global canonical O(q)
section at p, using the actual fibre spanning lemma.

This excludes an arbitrary unit/phase ambiguity in
the off-diagonal swap action. The genuine universal
double swap on the diagonal is already the identity
as a SCHEME (existing original DoubleDiagonalSwap),
but matching its nonreduced jet/residue determinant
metric with this off-diagonal family still remains
M, as do full Green atlas and theta descent.
No new independent norm definition. Not compiled.


## Iteration 96 — gap 3: canonical schematic image of ORIGINAL D₂ inside X_ℂ×Q

The genuinely finite original total base change T_B→T_Q
(iteration 91) now yields a FINITE map
`h:D₂→X_ℂ×Q` from the true original doubled
product-ideal Cartier scheme. The new
`ComplexFibreOriginalSymmetricIncidenceImage.lean`
forms the **actual scheme-theoretic image**
`Z=(ker h).subscheme⊂X_ℂ×Q`, not a
reduced support or synthetic symmetric-square quadratic.

It derives the closed immersion `Z↪T_Q` and true
factorization `D₂→Z↪T_Q`. Finiteness implies
closedness of `range h`, hence the original image
support equals the actual set-theoretic incidence
image, and the map `D₂→Z` is surjective on all
scheme points, not only complex closed points.

This creates a **canonical closed-subschema candidate**
for the universal effective degree-two divisor;
critically, it does NOT prove its ideal is invertible
or that `Z→Q` is finite flat of rank two. Need
local invariant algebra/image ideal comparison
along original quotient charts, including the
diagonal nilpotents, to discharge those obligations.
Status U, not compiled.


## Iteration 97 — gap 2: restricted original scheme swap and q_W orbit fibres

For ANY original invariant morphism f:B→Y with
nonaffine target Y and genuine target affine open V,
the source open O=f⁻¹V is ACTUALLY swap invariant.
`ComplexFibreOriginalNonaffineRestrictedSwap.lean`
constructs the real scheme restriction τ_O, proves
τ_O²=id and the literal O.ι/τ_B commutative square.
For the existing descended original W⊆Q with q⁻¹W=O,
the finite surjective restricted q_W:O→W is shown
swap invariant as a **scheme-morphism equality**.

The module also proves on ALL original points of O
(including generic and nonclosed points)
`q_W(x)=q_W(y) ⇒ x=y or x=τ_O(y)`, using the
original global point-orbit theorem and the
actual open immersion O.ι. This is a genuine
source-open geometric producer, not a conditional
abstract target quotient assertion.

**First remaining gap 2:** prove the invariant
structure-sheaf equalizer for each restricted W
and construct the local scheme maps to V using
that equalizer. The unconditional topology/orbit
facts do not imply the ringed-space categorical
property. Gap 1 cross-chart localized sheaf
naturality supplies the missing interface.
Status U-97, no compiler/kernel check.


## Iteration 98 — gap 1: cross-original-chart fixed principal Γ naturality

The missing prior boundary was **not** additional
same-chart principal localization (iteration 93 already
handles that), but restriction between different original
complex-curve affine opens U⊆V. The existing nested
quotient atlas had previously dealt with orbit-norm
denominators Nτ(a), while iterations 82–88 constructed
the genuine geometrically normalized Γ map on every
fixed principal s∈S_V=Γ(B_V)^τ_V.

`ComplexFibreOriginalSymmetricFixedCrossChartNaturality.lean`
now constructs the actual ρ:S_V→S_U, derives the equality
of its underlying original Γ restrictions, proves
r⁻¹D_BV(s)=D_BU(ρ s), and constructs the canonical
localized ring hom ρ_s:S_V[1/s]→S_U[1/ρ s].
Using the TRUE restricted original scheme map and its
Γ naturality, the source proves the entire square
`r_s.appTop ∘ φ_V,s = φ_U,ρs ∘ ρ_s`
for ALL localized fractions by pinned
`IsLocalization.ringHom_ext`. No separate cross-chart
normalization or final quotient coequalizer is a premise.

This is a nontrivial cross-original-affine-chart
presheaf-level producer. Still M: glue the resulting
principal equalizers over arbitrary opens of the
colimit Q, including overlaps of unrelated U,V
via their genuine common refinements; construct
local map and cancellation for arbitrary nonaffine
targets and the descended rank-two Cartier divisor.

All iteration 94–98 source amendments U, not compiled
or kernel accepted.


## Iteration 99 — gap 5, native scheme-stalk arithmetic consumer

New concurrent branch commit `c2771e5b` supplies the genuine
general affine closed-immersion native stalk-kernel lemma, and
its independent axiom-audit source. Reuse this exact lemma rather
than recreate the earlier localized-section calculation.

New `OriginalHorizontalVerticalStalkKernelBridge.lean`
specializes it to the ACTUAL finite-place E_v→E
of the original finite-flat horizontal Cartier divisor
E⊂C.X. For every genuine scheme point z∈E_v it identifies

  ker(O_(E,jz)→O_(E_v,z))
    = image(ker(Γ(E)→Γ(E_v))→O_(E,jz)).

The original `originalVerticalFibreSection_kernel`
evaluates the global kernel from the base residue-prime
ideal. Combining with the preexisting
`originalHorizontalVertical_meetingFibreKer_eq_verticalComap`
shows this is the germ extension of the TRUE surface
vertical ideal `I_v` pulled back along the actual
horizontal immersion E.ι, not merely a numerical model.

**Still M:** identify the related quotient inside the
surface local ring, evaluate residue-weighted Artinian
lengths and establish the vertical arithmetic RR
Euler increment. Also M: all remaining global RR,
Noether, zeta, and degeneration theorems.

**Acceptance:** U-99 (source only), no Lean build/kernel
check. The general new lemma is also not kernel-accepted
in this run: the added `#print axioms` file is not an
executed verification receipt.


## Iteration 100 — gap 3: the ACTUAL schematic universal incidence is FINITE over Q

The genuine original schematic incidence image
`Z=(ker(h:D₂→X_ℂ×Q)).subscheme` was constructed
in iteration 96, with point-surjective map e:D₂→Z.
It was still unknown whether Z→Q is finite, even as a
source-level theorem. The new
`ComplexFibreOriginalSymmetricIncidenceFinite.lean`
proves the true map `p_Z:Z→Q` is PROPER (closed
immersion followed by the base change of the proper
complex original curve). It proves e is invariant under
the actual transposition by cancelling the closed
immersion Z↪X×Q, and that both original sections
are exchanged after applying e.

For any y=q(b) in Q, an actual z∈Z over y lifts to
w∈D₂. The original ordered D₂-support theorem places
w on one of the two tautological sections above b'=d(w).
The true global prime-spectrum quotient orbit theorem
gives b'=b or b'=τ_B b. The e/section-swap laws reduce
both cases to `e(s₁ b)` or `e(s₂ b)`.
Thus **every genuine Z→Q fibre is finite**, even at
the nonreduced collision. Pinned proper + locally
quasi-finite ⇒ finite gives the ACTUAL `IsFinite p_Z`.

**Still missing:** ideal is EFFECTIVE CARTIER on T_Q
and finite FLAT locally free rank two over Q.
Two support points do NOT imply relative rank two at
collision. Must analyze the actual invariant local
algebra, diagonal jets and image ideal, then descend
the insertion determinant sequence.

Acceptance **U-100** source only, no Lean/kernel check.


## Iteration 101 — gap 2: UNIQUE nonaffine target-open descent and overlap compatibility

New `ComplexFibreOriginalNonaffineTargetOpenLattice.lean`
proves that the original q:B→Q's inverse-image map on
Zariski opens is INJECTIVE, by genuine q-surjectivity
on all scheme points. Combined with the earlier
`targetOpen_descends` theorem this yields unique,
not merely existential, W⊆Q such that
`q⁻¹(W)=f⁻¹(V)` for every original swap-invariant
f:B→Y and EVERY open V of an arbitrary target scheme.
It also proves the resulting descended-open assignment
preserves intersections and inclusions. These are
the precise Zariski-domain coherence laws required
to patch local affine-target factors into a global
map to nonaffine Y.

The still-missing part is NOT choosing W or establishing
its overlaps: it is building genuine ringed-space maps
on those unique W and checking the fixed structure-sheaf
equalizer/naturality (gap 1). A finite surjective
topological quotient is not automatically a
categorical scheme quotient.

**Status:** U-101, uncompiled; local factor and
sheaf descent remain M.


## Iteration 102 — gap 1: the true global quotient-chart overlaps are Cartesian

The missing global sheaf equalizer needed an EXACT
common-refinement SCHEME on two arbitrary original
quotient charts Q_U,Q_V of the global glued Q.
Let T=U∩V: previous source proves this is a genuine
AFFINE original curve open.

New module `ComplexFibreOriginalSymmetricGluedChartIntersection.lean`
uses the pinned `Scheme.IsLocallyDirected.ι_eq_ι_iff`
on the already constructed ORIGINAL quotient diagram
to prove the exact open-image identity
`range(Q_T→Q)=range(Q_U→Q)∩range(Q_V→Q)`.
The nontrivial direction finds an original lower-index
affine quotient chart W from any two coincident colimit
points, then maps W→T using W⊆U∩V.

Using this equality, original colimit cocone relations,
and pinned `IsOpenImmersion.isPullback`, it identifies
the FULL original scheme-theoretic overlap
`Q_T≅Q_U×_Q Q_V`: not merely equality of complex
closed-point or reduced supports, but an exact
cartesian square with actual structure sheaves.

**Remaining gap 1:** use this original overlap
square and the earlier entire-fraction principal
naturality (iterations 93/98) to glue actual fixed
structure-sheaf equalizers on ALL opens of Q,
then attach the nonaffine scheme-map gluing consumer
in gap 2. No final quotient theorem is presumed.

**Acceptance:** U-102, uncompiled Lean source.


## Iteration 103 — gap 4: actual smooth positive diagonal Green regularization

The true original global Green/Cartier factorization
`G(p,z)=|t(z)|H_p(z)` was constructed near the
original pole p. New source
`ComplexFibreOriginalGreenDiagonalRegularizedQuotient.lean`
records the EXACT quotient
`G(p,z)/|t(z)| = H_p(z)` on the original
Cartier-equation nonvanishing locus, with the
same already proved C-infinity, strictly positive
coefficient H_p on a true open neighborhood of the
diagonal. Continuity yields
`Tendsto H_p (𝓝[≠]0) (𝓝(H_p 0))` and the
existing independent pole uniqueness lemma excludes
a different smooth scalar continuation.

This isolates the diagonal metric's real residue
coefficient from the constructed normalized global
Green function; no scalar chart or new Hermitian
metric has been supplied as a premise.

**Remaining:** prove that the ORIGINAL Cartier
equation's only nearby zero is the true pole,
identify the value H_p(0) with the precise actual
cotangent/jet norm on the nonreduced diagonal,
and transport it through determinant insertion and
theta/Quillen normalization. A positive C-infinity
scalar is not itself the full global Hermitian atlas.

Source **U-103**, no Lean/kernel check.


## Iteration 104 — gap 5: bisect the LAST original H×V stalk-comap equality

New `OriginalHorizontalVerticalStalkComapCriterion.lean`
combines the live concurrent affine closed-immersion
stalk kernel producer (commit c2771e5b), the genuinely
instantiated meeting-fibre stalk result (iteration 99),
and the prior actual global ideal-sheaf base-change
equality.

The old gap was an opaque predicate
`originalHorizontalVertical_kernelBaseChangeCondition`
equating a fibre stalk kernel with the surface vertical
ideal image. We now give an **iff reduction** to one
precise non-tautological sheaf-stalk assertion:
`germ_e ((I_v.comap E.ι).ideal(⊤)) =
 (I_v(x)).map(E.ι.stalkMap_e)`.
The native fibre stalk kernel is already proved to
equal the left side. Consequently a proof of that ONE
quasi-coherent pullback ideal/germ compatibility
unconditionally discharges the former hKernel;
the existing actual fibre Artinian/local quotient
producer then yields finite original local H×V length.

This closes the *bisection/identification* of the
remaining leaf, NOT the leaf itself. The local
pullback ideal / germ map compatibility is M.

Source U-104, not compiled; RR, Noether, divisor
zeta and degeneration remain M.


## Iteration 105 — gap 4: close the original analytic simple-zero and diagonal jet-limit leaf

The prior iteration 103 only established
`G(p,z)/|t(z)|=H_p(z)` on the locus where t(z)≠0,
without proving that the original produced Cartier
equation t vanishes ONLY at p sufficiently nearby.

The existing **actual** original complex-curve Kähler
evaluation/simple-parameter producer
`complexFibrePrincipalChart_point_ideal_factor`
already proves from `ker(eval_p)=(t)`:
`t(z)=z u(z)`, with u analytic at 0 and
`u(0)=deriv(t)(0)≠0`. This is NOT an abstract
affine-line fixture; it is the genuine original
Cartier equation from `ComplexFibreOriginalPoleDatum`.
Iteration 105 in
`ComplexFibreOriginalGreenDiagonalJetLimit.lean`
instantiates this producer using the original point-ideal
kernel equality; combines it with the constructed
`G(p,z)=|t(z)|H_p(z)` on a real open neighborhood;
and shrinks to a **single punctured neighborhood**
where t(z)≠0 for z≠0 and
`G(p,z)/|z|=|u(z)|H_p(z)`.
It then proves the actual first-order limit
`lim_{z→0,z≠0} G(p,z)/|z|=
 |deriv(t)(0)|H_p(0)>0`,
with the same independent positive smooth
normalized Green regular-part coefficient.

This **closes the analytic isolated simple zero/diagonal
ratio leaf** at source level. Still M: identify its
derivative-weight coefficient with the actual
cotangent/Hodge adjunction metric, then determinant
insertion, theta and Quillen normalization.

Status **U-105** (not Lean compiled/kernel checked).


## Iteration 106 — gap 3: exact geometric symmetric incidence fibres + finite surjective

The original global schematic incidence map `Z→Q` is
proved finite at source in iteration 100. That earlier
proof showed every fibre over q(b) is CONTAINED in the
two first/second tautological-section images, but did
not prove the reverse containment.

The new `ComplexFibreOriginalSymmetricIncidenceExactFibre.lean`
uses the REAL ordered sections' exact quotient-parameter
equations (iteration 80) and the true schematic incidence
image map's parameter equation (iteration 100) to show BOTH
tautological points lie over the same original q(b).
It upgrades the earlier containment to the literal
**exact point-fibre equality**
`(Z→Q)⁻¹({q(b)})={e(s₁b),e(s₂b)}`
for ALL b, including the nonreduced diagonal. It
also derives SURJECTIVITY of Z→Q from original q
surjectivity, hence Z→Q is FINITE and SURJECTIVE.

**Important boundary:** the fibre equality concerns
underlying topological scheme points; a doubled diagonal
point counts as one underlying point, while its scheme
length may be two. Rank-two finite FLATNESS and effective
Cartier invertibility remain M. Their first missing
producer is still the true invariant local quotient
algebra/image ideal comparison at and off the diagonal.

Status **U-106** source, not compiled.


## Iteration 107 — gap 2: descend a COMPLETE arbitrary target affine cover

The earlier nonaffine target-open theory showed only
that EACH open V⊆Y admits a UNIQUE W⊆Q with
`q⁻¹W=f⁻¹V`; it had not shown that the
resulting family from a target affine COVER
actually covers Q.

New `ComplexFibreOriginalNonaffineAffineCoverDescent.lean`
takes ANY target scheme Y and actual covering
family of target affine opens V_i. For every original
swap-invariant `f:B→Y`, it chooses the unique
genuine descended W_i, proves their exact original
preimage equations and
**`⨆_i W_i=⊤`** using genuine q:B→Q
surjectivity (not a chosen compatible cover).
It also establishes
`q⁻¹(W_i∩W_j)=f⁻¹(V_i∩V_j)`,
so all original target affine intersections have
the SAME descended domains in Q.

This closes the target-cover EXISTENCE/OVERLAP
gate for arbitrary nonaffine scheme targets at
topological/scheme-open level, not the SCHEME
categorical quotient theorem. Still M: original
local ringed-space maps W_i→V_i, their structural
invariant-regular-section comparison and
compatible gluing. Gap 1 supplies the remaining
sheaf-theoretic interface.

Status **U-107**; no Lean/kernel verification.


## Iteration 108 — gap 1: full actual geometric Γ-equalizer on EVERY fixed principal

The genuine q_U-induced localized regular-section map
`φ_s:S_U[1/s]→Γ(D_{B_U}(s),O)` had already been
constructed/identified with the fixed sheaf ring
via iterations 83 and 88; previous naturality
proofs 93/98 show compatible source restrictions.
What remained implicit was the exact **equalizer
UNIVERSAL PROPERTY** for the GEOMETRIC map itself.

New source
`ComplexFibreOriginalSymmetricFixedPrincipalEqualizer.lean`
states and derives, for every actual original invariant
principal denominator s:
  (i) `τ_s(φ_s(x))=φ_s(x)` for every localized section x;
  (ii) for EVERY original regular function ℓ on D_B(s)
       satisfying `τ_s(ℓ)=ℓ`, there exists a
       UNIQUE x∈S[1/s] with `φ_s(x)=ℓ`.

The proof uses the previously derived canonical
`S[1/s]≃Γ(D_B(s))^{τ_s}`, including its actual
geometric `φ_s` comparison; existence is from the
inverse equivalence, uniqueness its injectivity.
No final categorical quotient is presumed, nor
a supplied equality of arbitrary sheaves.

This is the **principal basis sheaf-equalizer
producer** needed for arbitrary-open gluing.
Next M: use the actual global chart overlap
`Q_{U∩V}≅Q_U×_Q Q_V` (iteration 102)
and full-fraction restriction naturality (93/98)
to glue a global sheaf equalizer and hence local
nonaffine scheme maps on the descended target
affine cover (iteration 107).

Status **U-108**, not Lean/kernel verified.


## Live bisection rescan after iteration 108 — 2026-10-13, HEAD 65f4c78d

**Full updated leaf list:** [FALTINGS_BISECTION_RESCAN_2026-10-13_POST_65F4.md](FALTINGS_BISECTION_RESCAN_2026-10-13_POST_65F4.md). This is the current reverse 5→4→3→2→1 ledger; the earlier iteration entries above are retained as historical states, not current completeness claims.

Two new commits after e098d238: 1322b2d7 and 65f4c78d. Narrow checked-at-source producers for the actual E_v→E native stalk kernel and affine-neighborhood ideal-sheaf pullback have been added. Gap 5's first mathematical leaf is now the exact unproved **surface-to-horizontal germ/ideal image comparison** in `originalHorizontalVertical_stalkComapCompatibility`; the previous native E-fibre stalk and affine pullback facts are reusable and should not be re-proved.

Gaps 4,3,2,1 have **no newer post-108 commits** and retain their source-level status. Explicit first missing leaves: (4) diagonal cotangent/adjunction norm and determinant insertion; (3) original schematic image ideal, Cartier and rank-two flatness; (2) genuine local scheme-map factorization into arbitrary affine target opens; (1) arbitrary-open structure-sheaf equalizer gluing. A full Faltings RR/Noether/zeta/covering-density proof is not yet obtained. No independent Lean or CI run was performed in this rescan.
