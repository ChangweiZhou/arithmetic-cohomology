# Faltings–Riemann–Roch critical path — 2026-10-28

Owner: Codex Faltings subagent. Publication: codex/faltings-branch, private
ChangweiZhou/arithmetic-cohomology. Starting HEAD 55ddef5ec750c31ad7e008f553c0ad5b94b701cc
is preserved. Reviewed Claude source: 5204d7c0fbc4143e9d1b5122273ab40ec4fa80bc,
isolated at /private/tmp/arithmetic-faltings-latest. Its 215 commits/929 changed
files are not blindly merged. Only reviewed source closures are integrated.

## Sole final consumer

`rr/FaltingsRRActualFinalAssembly03.lean::actualFaltingsRiemannRoch`, rewritten
as the approved original arithmetic-surface line-bundle formula
χ(D) = (D·D − κ_ω(D))/2 + χ(0), ω = omegaAdj C with chosen-chart residue metric,
for every supplied area density, including genus zero. The existing reviewed
source still uses its superseded divisor interface; no final acceptance is claimed.

## Checked inputs

* Finite square-CI Tate algebra: actual difference matrix and derived fibre
  primitivity, no supplied hF (576716055; complete-intersection receipt).
* SAME original global/local horizontal coordinate orders, injective maps,
  finite modules, generic span, fraction field and nonzero-prime DVR
  (43da733f79; geometric-order receipt).
* Pointwise original principal LCI charts, actual Cartier equation/lift,
  composite kernel, regularity and expected length (2184f50d31).
* Genuine omegaAdj(E)|E covering frames, exact triple tensor coordinates,
  SAME Cartier-generator inverse pairing = 1 (5820ca7f11).
* Original generic field comparison and faithful restriction-compatible
  coefficients; SAME Cartier lift, lift-independent quotient-first signed J,
  actual ambient basis/determinant and coefficient/J formula (4d171eac6).
* Actual rational J is nonzero using original cotangent exactness, separability
  and generic localization; cancellation/injectivity need no hJ or nondegeneracy
  premise (a1b22eb94; residue-cotangent, 38 standard-only named reports).
* Native H0 of SAME genuine residue restriction is finite/projective over O_K;
  global sections are invertible over SAME Γ(E,O), exact H0/sections equivalence
  and native determinant-image datum. Every E point has a produced nonzero-J
  original chart. Eight selected producers, 163-source bound closure and 51
  standard-only named reports in both environments: residue-h0/receipt.json.

## Shortest remaining dependency chain

1. **Immediate producer:** identify the SAME actual local residue coefficient/J
   lattice with the actual trace-dual lattice, at least at determinant norm level.
   The finite-CI theorem still requires matching its polynomial/localized
   presentation to these original geometric objects. This is new proof work,
   not a supplied interface or a completed duality theorem.
2. Minimal span{c′}·DB·DW = 1 (or sufficient norm), plus actual Archimedean
   residue/trace pairing and chosen-chart metric comparison, consumed by
   `actualRRHorizontalConstant_canonical_restriction`.
3. Rewire seven original residue/adjunction consumers, horizontal quadratic
   head, hConnected from hGI, and final coherent line-bundle RR assembly.

A finite special-fibre support may meet every coordinate hyperplane over a
finite residue field. A single global standard/LCI chart is neither assumed nor
proved. Descend valid local calculations; no general/global duality, Serre-trace,
old incidence, canonical-Weil/UFD, Bergman/GAGA or generic-case endpoint.

## Bidirectional checked reuse and normalization

Six exact checked Mumford native Cartier-H0/determinant donors from 340d2a2f9
are integrated; no final Deligne/RR theorem is a premise. Deligne Norm and
NormVirtual supply determinant/norm bookkeeping once SAME carriers/maps match.
Normalized TensorAdjunctionBaseChange/Naturality can supply local frame
comparison. Jorgenson's checked bd5aa1830 omegaAdjKaehlerIso is a genuine
geometric comparison, not an assumed metric/trace isometry. Its normalized
local action must be matched to the SAME arithmetic residue frame. Preserve
quotient-first wedge sign; normal-first differs by (-1)^codimension.

Default-limit claims concern new proofs/commands and importing audits; preserved
upstream scoped resource options are inventoried in receipts and never raised.
All compiler calls use the shared owner-faltings wrapper. Standing human approval
covers audited milestone pushes to this exact private branch, after fetch/rebase,
without force. No unrelated source owner is changed.
