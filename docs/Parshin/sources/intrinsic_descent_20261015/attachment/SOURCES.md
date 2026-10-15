# Sources and dependency boundaries

## Live repository reviewed

Repository `ChangweiZhou/arithmetic-cohomology`, Parshin commit
`c86083530b1b1ff68a94e020a4b2f387eb810e2a`.

- `docs/Parshin/ABSOLUTE_BUDGET_CORESTRICTION_20261014.txt` and its verification
  receipt: the preceding absolute-score, norm and specified-tower conclusions.
- `docs/Parshin/DIVISOR_CUSP_ESCAPE_20261014.txt`: complete normalized contact
  and boundary divisor argument, with geometric realization explicit.
- Original HSS formula and normalization data preserved in the prior user archives.

The minimal copies in `inputs/` come from the uploaded
`parshin_divisor_completion_cusp_escape_20261014.zip` and
`parshin_absolute_budget_corestriction_20261014.zip`. The code reads these as
mathematical source data and independently checks the new identities.

## External primary mathematical sources

- The Stacks Project, Lemma 109.24.2 (tag 0E8C), uniqueness of a stable model:
  https://stacks.math.columbia.edu/tag/0E8C
- G. Bresciani and A. Vistoli, *Fields of moduli and the arithmetic of tame
  quotient singularities*, Compositio Mathematica 160 (2024), 982-1003.
  The definition of field of moduli and containment in fields of definition:
  https://arxiv.org/abs/2210.04789
- J. Hanselman, S. Schiavone and J. Sijsling, *Gluing curves of genus 1 and 2
  along their 2-torsion*, Mathematics of Computation 90 (2021), 2333-2379:
  https://arxiv.org/abs/2005.03587
  Used with the project's retained explicit central-twist convention.
- SGA 7 I, Expose IX, the semistable-reduction/unipotent-inertia criterion.
  A primary-source application spelling out the implication used here appears
  in Dokchitser et al., *Arithmetic of hyperelliptic curves over local fields*,
  Mathematische Annalen, Section 7:
  https://link.springer.com/article/10.1007/s00208-021-02319-y
  Only the general implication from curve semistability to unipotent Jacobian
  inertia is used, not a hyperelliptic cluster formula for our plane quartics.
- J. S. Milne, *Algebraic Number Theory*:
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
  Discriminant towers, norm valuations, local different exponent >= e-1.

The application-specific A4 action, contact-divisor separation, finite witnesses
and resulting intrinsic bound are deductions in RESEARCH_NOTE.md. They are not
asserted to be theorems in these references. No novelty claim about the general
field-of-moduli or inertia principles is made.
