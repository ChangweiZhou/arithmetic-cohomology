# Sources and provenance

## Pinned repository

Repository: ChangweiZhou/arithmetic-cohomology
Branch: codex/parshin-branch
Read-only head: 420294749182a3e660e594acd611bf800a58da09

Reviewed through the live GitHub connector:

- `docs/Parshin/SPLIT_FIRST_NEXT_MILESTONE_2026-10-12.txt`: completed old
  moving-node ledger, degree-96 field inventory, explicitly outstanding
  curve places and uncertified numerical metric calculations.
- `docs/Parshin/sources/split_first_milestone_20261012/inventory.log`: actual
  maximal-order prime data `[e,f,v(sigma),v(t_ordered^2)]`, including the two
  residue-degree-two order-three entries at 17 and 90040339.
- `scripts/genus3_gluing_formula.py`: HSS polynomial formula, transcribed in
  `gluing_formula.py`. The same polynomial core was in the prior supplied archive.
- `docs/Parshin/BIDIRECTIONAL_FORMALIZATION_2026-10-12.txt` and the latest
  commit: prior exact scalar/Galois and primitive-representation verification.

Canonical pinned prefix:
https://github.com/ChangweiZhou/arithmetic-cohomology/blob/420294749182a3e660e594acd611bf800a58da09/

## Retained actual input

`inputs/gluing_variants.json` is copied from the user's preceding
`parshin_bidirectional_20261012.zip`, now also preserved in the repository under
`docs/Parshin/sources/bidirectional_20261012/attachment/`.

Only its alpha=-1 beta/a/b rational functions supply the stress Taylor input.
The checker recomputes the HSS coefficients, lambda_B normalization and sigma
rather than importing recorded tail equations. The prior note's instruction
text is not executed. The file's bytes are hashed in MANIFEST.json.

## External primary mathematical inputs

1. Jiali Yan, *Computing the Cassels--Tate Pairing in the Case of a Richelot
   Isogeny*, arXiv:2109.08257, Section 2.2, Proposition 2.1 and the explicit
   correspondence immediately after Remark 2.2.
   https://arxiv.org/html/2109.08257
   Used for the polarized Richelot construction and the displayed correspondence;
   the self-isomorphism, its differential and the resulting endomorphism are
   calculated in this note. We do not use the paper's Selmer formula as a height
   upper bound.

2. J. S. Milne, *Abelian Varieties*, Sections 13,16,17, especially Theorem 13.3
   (Riemann--Roch), Proposition 16.8 (polarization descent) and Proposition 17.2
   (Rosati-fixed rational endomorphisms and Neron--Severi classes).
   https://www.jmilne.org/math/xnotes/AVs.pdf

3. C. Ritzenthaler and M. Romagny, *On the Prym variety of genus 3 covers of
   genus 1 curves*, arXiv:1612.07033, Theorem 1 and Section 2.
   https://arxiv.org/abs/1612.07033
   Prior source for the already constructed genus-two factor. Its identification
   with the source Prym is not re-proved or re-formalized in this iteration.

4. J. Hanselman, S. Schiavone, J. Sijsling, *Gluing curves of genus 1 and 2
   along their 2-torsion*, arXiv:2005.03587, equations (2.28),(2.56).
   https://arxiv.org/abs/2005.03587
   Prior source for the actual gluing formula and reconstruction twist.

5. Previous supplied note `parshin_global_conjugacy_cycle_20261012/RESEARCH_NOTE.md`,
   Sections 5--6: definition of the canonical projected cycle and the exact
   pullback/pushforward elliptic-point extraction. The present work supplies
   the actual primitive divisor whose existence that note left unresolved.

The new exact identities should be read as computations for these specific
objects, not as claims of a new general Richelot theorem or a new general BMY
inequality.
