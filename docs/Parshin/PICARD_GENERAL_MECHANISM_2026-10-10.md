# General genus-three Petri excess: formalization boundary

The supplied audit is archived without alteration in `sources/picard_general_mechanism`. Entry module: `RequestProject.Parshin.PicardGeneralMechanism`. Namespace: `ArithCoh.Parshin.PicardGeneralMechanism`.

## New algebraic statements

`Classes.grr_class_relation` works in **any rational module**, rather than only real degree variables. It eliminates supplied identities `12 lambda = kappa+D`, `12 lambda2 = 13 kappa+D`, and `I=lambda2-4 lambda` to prove `9 lambda=I+D`. The geometric relative GRR statements are explicit premises; this theorem neither proves GRR nor constructs an integral rational section. `petri_rank_gap` and `higher_genus_rank_gap` identify the genus-three square-rank phenomenon and the positive higher-genus rank difference.

`Diagnostics.hyperellipticProducts` constructs the actual six polynomial products of the canonical coordinates `1,x,x²`. `conicRelation` is the nonzero vector for `e0 e2-e1²`; its image is proved zero and the map is proved noninjective over every nontrivial commutative ring. `quartic_no_quadratic` proves that a quartic principal ideal over any domain contains no nonzero polynomial of total degree at most two. These are genuine algebraic producers for the two special-fibre tests; the identification with the geometric canonical sheaves, plane adjunction, cohomology/base change, and determinant specialization are **not** supplied by them.

`ModuleDistinction.cyclic_cube_not_three_residues` proves that `ZMod (n³)` and three copies of `ZMod n` cannot even be additively equivalent for every `n>=2`: the latter is annihilated by n, the former is not. `equal_presentation_determinants` compares actual square diagonal matrices with determinant `s³`. This supports the audit's warning that a presentation determinant alone does not identify a module. No theorem of general Fitting presentation independence, nor an identification of these diagonal cokernels with the displayed residue modules, is asserted here.

`Section.general_section_coefficient` reuses the actual tensor-cube map to prove the coefficient `a³ b` for arbitrary framed line modules and a supplied line map of coefficient a and supplied source section of coefficient b. `general_section_order` proves `ord(a³b)=4 ord(a)+ord(d)` from the **separate integral** premise `ord(b)=ord(a)+ord(d)` and nonzerodivisor conditions. It uses extended module length, so no hidden DVR or finiteness hypothesis occurs. The premise is not extracted from the rational class relation.

## General arithmetic consumer

`Defect.signed_defect` proves

```
W-3(D+delta) = (4/3)(I-2D) - logPsi/3 - 3 delta + c/3
```

from the explicit degree identity `3W=4I+D-logPsi+c`. `critical_finite_cancellation` recovers the existing Picard case `I=2D`. `smooth_contact_obstruction` records the failure of the naive finite bound when `D=0` and `I>0`; producing such a geometric DVR family remains separate work.

`uniform_signed_bound` combines a supplied finite excess bound `I-2D<=B` with a positive continuous **actual intended** norm and continuous delta profile on a compact parameter interval. Its conclusion is derived by compactness, without assuming the final arithmetic upper bound. Identifying these profiles with the same model's adelic Deligne metric and Faltings delta remains an explicit analytic/geometric producer requirement.

All arithmetic statements use the **ordinary** Deligne/Arakelov self-intersection. No admissible Zhang invariant is substituted, no Deligne/L² ratio is set to one, and no independent global upper estimate is proved.

## Existing work reused and remaining gates

The separating Picard Petri diagonal map/cokernel and cotangent defect already have local module constructions upstream. This iteration does not re-prove them or upgrade them to an actual stable scheme. Remaining: global stable-family normalization/descent; genuine dualizing pushforwards and Petri multiplication on the same scheme; integral Mumford/Deligne section normalization; actual adelic metrics and ordinary/admissible graph correction. The higher-genus syzygy/Koszul replacement remains a proposal.

The focused checker audits every originating declaration, scans the local import closure, and verifies frozen source/config/compiler/archive hashes. No supplied Python oracle is used. Final audit PASS: **3,186 jobs; 31 originating declarations across five producers; 21-file local import closure; only `propext`, `Quot.sound`, `Classical.choice`; zero proof escapes; unchanged source/config/compiler/archive hashes**. Producer budgets and the existing two-process, one-thread compiler limits were preserved. Exact module counts are recorded in the accompanying receipt and build log.
