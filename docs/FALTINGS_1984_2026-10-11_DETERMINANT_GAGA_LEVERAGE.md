# Faltings 1984 — repo rescan, high-leverage proof iteration: determinant / GAGA

Working branch: `codex/faltings-branch`, 2026-10-11.
Paper: Faltings, *Calculus on arithmetic surfaces*, Ann. Math. 119 (1984),
Theorem 1(iii), pp.395–397; RR Theorem 3 pp.405–406.

## What the new shared scan changes

The reverse Faltings branch already had the true integral determinant
insertion `ArithCoh.DRR.Divisor.arithmeticInsertion`, preserving
nonzero H1 and torsion, plus the original Green scalar reciprocity
and local diagonal regular-part construction. It DID NOT have the
latest analytic cohomology determinant, perfect Serre pairing, or
intrinsic complex-fibre Kähler adjunction completed on `main`.

Comparison of the two branches identified 152 relevant
Archimedean/DRR/RelativeCanonical differences on `main`,
146 of them new source files and only 6 divergent existing source
files. Those six have the same public declarations and imports,
and the Faltings branch includes additional original Green work.

### Actual source integration

At commit `8c35220876d807775167277e288d86a8597a6986`,
187 previously absent original `main` blobs were incorporated
without modifications, INTO THE EXISTING Faltings branch:
146 `RequestProject/Archimedean` modules,
3 `RequestProject/FiniteHermitian`,
4 `RequestProject/Reuse`,
34 `RequestProject/Verification` audit modules.

The import preserves the Faltings branch's six divergent analytic
files and all concurrent §2 / §8 work. It does NOT create a
merge-parent ancestry and does not assert the 187 added modules
have passed a focused Lean check on their NEW branch closure.

The most important imported actual producers are:

- `ComplexFibreIntegratedCohomologyDeterminantMetric`:
  actual degree-zero/degree-one cohomology exterior-tensor-dual line
  with constructed L2 metric and harmonic isometry.
- `ComplexFibreIntegratedDeterminantMetrizedLine`:
  actual generator's L2/spectral norms and their proved relative
  defect (not a determinant insertion isometry).
- `ComplexFibreAnalyticSerrePerfectPairing`:
  genuine perfect analytical Serre pairing, with oriented factor
  2i, extended to intrinsic holomorphic-sheaf H1.
- `ComplexFibreIntrinsicAdjunctionCover`, projective Kähler
  and conormal modules: genuine *local* Kähler differential /
  determinant adjunction on the original complex-fibre atlas.

## Two proof statements worked on directly

### A. Actual geometric determinant insertion under field extension

`RequestProject/Faltings/Calculus/Theorem1ActualInsertionScalarDefect.lean`
(commit `0b04223`) constructs the scalar extension of the REAL
`DRR.Divisor.arithmeticInsertion` map on the original LCI arithmetic
curve, then proves its pure-tensor formula.

It also uses the already constructed S6 determinant insertion
coordinate square to derive an exact norm-defect formula for the
actual two-term determinant scalar:

    ||coord_B(I_F(x))||
      = ||K_to_F(insertionScalar)|| * ||coord_(A,C)(x)||.

This retains the H1-inverse determinant and the Koszul crossing sign;
the latter has modulus one. The norms in this identity are
field-coordinate norms, NOT yet the independent genuine analytic
determinant norms. Thus it is an algebraic input to the required
isometry, not the sought metric equality.

### B. Remove the artificial ANALYTIC perfect-pairing premise in H1 GAGA

`RequestProject/Faltings/Calculus/Theorem1ActualAnalyticSerreGaga.lean`
(commits `ab4e60f`, `ec58535`) plugs in the ORIGINAL
`ComplexFibreIntegratedSheafH1EquivComplementaryDual` from
main, instead of an abstract `SerreGagaPairingData.analytic` field.

It produces:
1. `theorem1_serreGagaPairingData_from_actual_analytic`,
   using the actual analytically proved duality;
2. `theorem1_gagaH1_bijective_of_actual_analytic_serre`,
   which proves bijectivity of the ORIGINAL algebraic-to-analytic
   H1 map, not a chosen unrelated equivalence;
3. `theorem1_gagaH1_inverseTranspose_of_actual_analytic_serre`,
   identifying that same H1 map as the inverse transpose of
   the ORIGINAL H0 evaluation map.

### Exact remaining geometric premises

(1) `Theorem1DualH0Identification`:
identify `ComplexFibreComplementaryHolomorphicSections(C,L)`,
whose transition coefficient is
`g_ij^-1 * (holomorphic chart derivative)`,
with the actual holomorphic H0 of the geometrically constructed
`omega_X ⊗ L^-1`. The imported local Kähler-adjunction
modules provide nontrivial precursors, but they have not been
glued to this full-sheaf/global-sections equivalence.

(2) Algebraic perfect Serre trace on actual algebraic sheaf H1.

(3) `hTraceNatural`: compatibility of that original algebraic
trace/cup product with the ORIGINAL analytically proved oriented
integral, under the existing evaluation maps.
This is not allowed to be replaced by the desired GAGA
bijectivity, an artificial comparison map or an assumed isometry.

(4) H0 algebraization/rank equality for the actual dual sheaf,
independent of the same arithmetic RR theorem we want to prove.

Once (1)–(4) are constructed, H1 GAGA follows by perfect pairings:
if f1 x=0, algebraic Serre evaluation against every dual H0
vanishes, hence x=0; for any y in analytic H1, pull its analytic
functional back along the surjective H0 comparison, use the
algebraic perfect pairing to select x, and use analytic perfectness
to conclude f1 x=y. The inverse-transpose equality is map-level
compatibility, not only a dimension count.

Then the actual complexified DRR insertion map can be compared
against the imported true analytic determinant carrier, and its
explicit insertionScalar defect must match the source's
Green/residue fibre norm. Finally the paper's theta/Abel-Jacobi
descent is needed for presentation independence. These last
steps remain open.


### Final downstream-facing GAGA interface

Commit `879e2bac` also introduces
`theorem1_gagaComparisonData_from_actual_analytic_serre`.
It produces the exact existing
`ArithCoh.Archimedean.GagaComparisonData` of the original line
`L`, with its actual H⁰ and H¹ evaluation-induced maps.
No H¹ comparison injectivity, H¹ dimension equality, or
analytic perfect pairing is supplied in the hypotheses.
The independently constructed dual-H⁰ algebraization remains
explicit, along with actual algebraic perfect pairing,
complementary-adjunction identification and trace/cup naturality.
The focused audit was updated at `67f47eb`.

## Acceptance firewall and next highest-leverage target

Both new Faltings source modules are WIP, committed with
`[skip ci]`, outside the accepted umbrella import.
The two focused axiom-audit source files are:

- `RequestProject/Verification/FaltingsTheorem1ActualInsertionScalarAudit.lean`
- `RequestProject/Verification/FaltingsTheorem1ActualAnalyticSerreAudit.lean`

Neither has yet been compiled with the branch-pinned Lean toolchain;
do not count either as a verified Lean theorem or full Faltings isometry.

**Next highest-leverage geometric producer:**
construct the original global equivalence between
complementary holomorphic sections and
`H0(omega_X ⊗ L^-1)`, reusing the imported original
Kähler/conormal chart transitions rather than postulating a
new metric or synthetic isomorphism. Then prove the original
trace/cup-product naturality square. This closes the most
valuable remaining GAGA dependency before Theorem 1(iii).
