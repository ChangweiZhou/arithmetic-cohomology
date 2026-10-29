# Existing original-curve derived/cohomology donors: reuse and revalidation

Deligne paper formalization — ACTIVE. A broader source inventory corrects
the initial hostile-response search: higher cohomology vanishing is not an
absent mathematical producer. Do not re-prove this infrastructure.

- `SerreLambda/ArithmeticAmplitude.lean::arithmetic_HR_subsingleton` proves
  `H^q(C.X,L)=0` for every q≥2 from the original projective flat arithmetic
  curve and `LocallyRankOne L`. Properness/dimension produce suitable opens;
  neither two-affine coverage nor cohomological vanishing is supplied.
- `CommonCechFiniteModel.lean::commonCechModelToFull_quasiIso` and its
  integer-graded `commonCechModelToFullZ_quasiIso` construct the actual
  finite-projective model map to the FULL ambient pushforward Čech complex
  and prove quasi-isomorphism in all degrees. This is substantially stronger
  than only two abstract H0/H1 equivalences.
- `FullCechAtlasComparison` identifies all actual full-Čech cohomology modules
  with derived-functor sheaf cohomology through actual affine acyclicity.
- `CurveCoverModelComparison`/`CurveCoverGeometricModels` construct actual
  common-refinement/model determinant transport. These are separate donors;
  source-only OriginalS6 wrapper drafts are not thereby promoted.

The current bytes of these five owners match the accepted October10 round2
full-build source manifest. That build's ordinary reports explicitly include
`arithmetic_HR_subsingleton` and `commonCechModelToFullZ_quasiIso`, with only
standard axioms. Exact source/accepted-manifest hashes are bound in
`verification/codex-deligne-existing-derived-donors-20261028/inventory.json`.

This historical source identity is not a fresh acceptance of the entire
CURRENT import closure. Subsequent Core extractions change dependencies.
The required amplitude/full-model closure has269 project owners:188 affected
modules are being freshly checked, sequentially through the shared per-module
wrapper;81 unchanged unaffected leaves have exact source/all-object Lake-hash
qualification. No full Lake build or new vanishing proof is being substituted.
The broader cover/determinant closure is not yet freshly accepted here.

Remaining inspection/attachment is precise: identify the intended derived
RΓ representative and its normalized determinant with the same actual native
model and actual maps used by the Deligne consumers, including any required
cover/base-change coherence. Neither mere H0/H1 matching nor the existence of
all-degree cohomology isomorphisms automatically supplies a specified derived
morphism/determinant normalization. Integral dualizing/trace identification,
canonical Mumford constant12 and metric comparisons remain separate.
