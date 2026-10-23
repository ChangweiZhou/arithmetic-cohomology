# Faltings arithmetic Riemann–Roch: targeted unblocking note (2026-10-23)

**Audit baseline:** `codex/faltings-branch` at `8367ad7e3d77777b57a049f25ada2af8d396e9a4`. Read-only source/signature audit via GitHub, **not** an independently executed Lean build. This note is a proof plan, not a new compiled theorem. Keep published acceptance records and original bytes intact.

## 0. What is closed; do not rebuild it

The October 23 published checks say: 
- Actual signed divisor decomposition and terminal finite-word/support construction: checked at their documented scope (e.g. `actualRR_hDecompose`, `actualRRFixedWordDivisor_support`).
- **Complete quadratic infinite-place increment**: accepted (`actual247_infinity_explicit_geometry`, `FaltingsRRActualWholeInfinity`), with the genuine norm/chi/intersection family and the generic canonical degree.
- Infinite telescope reducing RR for any real infinity part to RR for the finite part: `actualRRGreenHaarChi_quadratic_defect_infinite` (`actual266_terminal_fold_support_nil`).
- Vertical same-original-packet signed *single* insertion formula:
  `actualRRVerticalSignedPacket_increment` (`actual531_vertical_signed_numerical_increment`, with named audit actual533).
- Original native canonical correction:
  `nativeCanonicalRestriction_geometricDegree` and
  `actualRRCanonicalNativeRestrictionDegree_add_prime` / `actualRRCanonicalNativeWeightedDegree_add_self` (`actual319`–`actual320`).
- Actual finite vertical zero-power chi:
  `actualRRVerticalPowerHaarChi_zero` (`actual588`).
- Exact pointwise power-successor evaluation:
  `verticalPowerSuccessor_norm_pointwise` (`actual557`). **It is not yet the chi-successor theorem**.
- Same original intersection meeting/stalk public kernel export `actualRRPrimeMeeting_surfaceQuotientEquivStalk` (actual542), and first/second I04 germ/ideal readback terms (actual568/569). These do not themselves prove I04's final restriction-degree equality.

See `verification/faltings-rr-20261023-delta07/RR_STATUS.md` and `verification/faltings-rr-20261023-delta06/RR_STATUS.md`. Compiled *original* sources and comment-cleaned published copies have different SHA256; do not claim cleaned copies were compiled or assemble identically named isolated snapshots as one library. No final RR or complete finite increment is certified.

## 1. The immediate mathematical reduction: vertical RR is almost entirely closed

Fix one actual vertical prime `V` over `v`, a genuine original line `N`, and **the actual transported determinant norm** on the relevant original `pointLambda`. Define (all on the same original native component):

- `a = degree_V(N|V)`;
- `b = degree_V(O(V)|V)` (original geometric self-restriction);
- `c = degree_V(omega_rel|V)`;
- `e = chi(O_V)`;
- `t = log Norm(v)`.

The checked canonical restriction theorem gives **c + b = -2e**. The checked signed packet increment gives:

- positive one-step: `Delta chi = (a + b + e) * t`;
- negative one-step: `Delta chi = -(a + e) * t`.

Substitution yields the desired *quadratic* increments, without a new theorem of Serre duality or adjunction:

```
positive: (a + b + e)*t = (2*a + b - c)*t/2
negative: -(a + e)*t   = (-2*a + b + c)*t/2
```

For an arbitrary signed integer exponent `m : Int`, provided the original power norm is identified with iteration of the signed-packet norm:

```
chi(N tensor O(m*V)) - chi(N)
  = [m*(a+e) + m*(m+1)*b/2] * t
  = [m*a + (m*m*b - m*c)/2] * t.
```

For `m = n >= 0` this follows by summing successive degrees `a+j*b`. For `m=-n` it follows by summing `a-j*b`. This formula is **not** currently asserted as a checked global identity: the fixed actual power-norm comparison and actual intersection pairing readback are distinct missing applications.

### Highest-leverage next Lean endpoint — prove exactly this, not another norm algebra framework

Target a *single* source with a stable export:

```lean
-- PSEUDOSIGNATURE, NOT COMPILED:
theorem actualRRVerticalPowerHaarChi_succ
  (positive : Bool) (n : Nat) :
  chiPower positive (n+1) - chiPower positive n
    = signedPrimeIncrementAt (powerLine positive n)
        (powerNorm positive n)
```

Here `chiPower` **must be the existing** `originalPointNormHaarChi` on the same original `M positive n` with the **existing** `actualRRVerticalPowerTailNorm`; `signedPrimeIncrementAt` abbreviates the already checked `actualRRVerticalSignedPacket_increment` with its degree, `chi(O_V)`, and `log Norm(v)`. The pseudonames are explanatory, not new free data or axioms.

Proof-critical steps:

1. Use the existing three-factor pointwise transport from `verticalPowerSuccessor_norm_pointwise` (`actual557`) and the actual sheaf tensor associator, producing an **equality of the transported original norms** in the exact successor carrier. Do not infer `chi` equality from a mere sheaf isomorphism.
2. Apply `originalPointNormHaarChi_arithmeticIso` to that same actual line/sheaf isomorphism; retain `H1`, torsion, and the determinant-lattice normalization.
3. Apply `actualRRVerticalSignedPacket_increment` at background `M positive n`, passing precisely the resulting `nu_n` and positivity/homogeneity witnesses.
4. Substitute the already-checked original native restriction-degree tensor/additivity. Audit the **negative** `O(-V)` degree sign in the same source.
5. Use the checked `actualRRVerticalPowerHaarChi_zero` (actual588) for an elementary `Nat` induction. Avoid expanding the gigantic dependent `Power`-fold expression in every induction step.

**Acceptance gate:** one exact source with whole-file exit zero, named theorem `#print axioms` standard-only, no custom axioms, no `sorry`, no new Euler/metric recurrence parameter, and an explicit declared target equating the *same* fixed power norm to the transported signed packet norm. Do not count a private `def` producing an inferred pointwise term as the full successor theorem.

## 2. Separate common geometric blocker: I04 prime-meeting restriction degree

Even after the vertical power formula is proved, the quadratic RR target uses `actualRRIntersection` defined from actual prime-pair kernel and diagonal restriction degree. A vertical native-degree identity alone is **not** equality with this fixed intersection.

For any two **distinct** actual prime carriers `p != q`, prove the same-surface statement that the finite local intersection length in `actualRRDistinctPrimeFiniteIntersection` agrees with the native restriction contribution of `O(p)|V_q` whenever `q` is vertical. Use the exact original local ideals (not arbitrary supplied stalk ideals) and correct residue weights.

Available checked inputs:
- `actualRRPrimeMeeting_surfaceQuotientEquivStalk`: exported safe, ordinary kernel-checked actual542;
- `actualRRPrimeMeeting_I04_firstIdealReadback`, `...secondIdealReadback`: checked exact *terms* actual568/569, not the final equality;
- finite local-length and native geometric-degree/Euler producers, with the diagonal `actualRRVerticalSelfRestrictionDegree_prime` already constructed.

**Next target:** one public theorem realizing the *off-diagonal* equality, then sum linearly over `Finsupp` to obtain:

```
actualRRIntersection.pair D (verticalPrime q)
  = (degree_Vq(O(D)|Vq) : Real) * log Norm(q).
```

The diagonal case must use the independent restriction/normal bundle degree, **never** `length(O/(I_q+I_q))`, which can be infinite. Do not replace the fixed intersection pairing by an ad hoc one defined to fit `chi`.

**Acceptance gate:** the explicit actual `C.X` schemes, immersion maps, local ideals, residue normalizations and proof of the composite equation in the **same** source/import environment. `I04` term constructors alone do not pass.

## 3. Then finish the vertical quadratic increment in one composition

Once sections 1 and 2 both pass, use section 1's integer polynomial and `actualRRCanonicalNativeRestrictionDegree_add_prime` to prove the fixed finite-word head theorem. For one signed unit, the calculation is `ring`/linear arithmetic after rewriting the native degrees using `actualRRIntersection`. For arbitrary powers, telescope on `Nat` and split `Int.ofNat`/`Int.negSucc`.

This gives the **actual vertical finite head**, not just a conditional `rrQuadratic` identity. Attach it directly to `actualRRFixedWordRRTarget` from `FaltingsRRActualTerminalFold`. The verified infinite telescope already transports the result to arbitrary real archimedean coordinates.

## 4. Horizontal increment: do not reimplement the S6 machinery

Work from the same fixed signed norm and intersection. The earliest remaining checks are the original arithmetic quotient H0/function carrier and connecting morphism comparison, the particular Cartier connecting class under normalized trace (including its `+1`/norm-one sign), and the **same** quotient determinant / Green-fibre norm identity.

Reuse DRR canonical S6/relative RR donors only where their types match. DRR's `relativeRR_of_horizontalPresentation` is a **Picard-class statement**, not a metrized determinant equality; do not use it to erase the missing norm correction. Some DRR double-insertion/Koszul comparison sources explicitly remain uncompiled and are **not** automatically prerequisites for a one-step horizontal variation.

Avoid further `Lean.mkPrivateNameCore` traversal and `HR._proof_4` references when a public stable carrier/equivalence wrapper can be exported. In particular, target one original quotient/cohomology map equality rather than another private proof-witness equivalence.

## 5. Work rules and completion criteria

1. **Resume only one critical proof lane initially:** `actualRRVerticalPowerHaarChi_succ`. Freeze new library frameworks, source-inventory work, and generic trace/Cartier reconstruction.
2. Reuse the checked original import view for that lane and verify the exact owner/module SHA256. If a privately named producer cannot be imported, export a stable public wrapper; avoid copying ten duplicate source fragments.
3. Only after the successor is checked, run the I04 same-surface readback and combine both into the vertical head.
4. Audit `hHorizontal` separately. A completed vertical head is valuable even if horizontal remains open.
5. Add one final RR module to the ordinary Lake import graph; run a joint build and exact `#print axioms` and hypothesis audit. No claim of completion based on isolated per-source compiles, source manifests, or conditional endpoint signatures.

**Evidence limits:** This note identifies the shortest currently plausible integration route from the published source and receipts. No new Lean execution or proof acceptance was performed as part of this review. Its source references should be refreshed if the branch advances.
