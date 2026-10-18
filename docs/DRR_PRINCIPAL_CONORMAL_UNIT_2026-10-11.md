# DRR CP2: equation-unit transition in the actual principal conormal

**Branch:** codex/drr-branch. **Status:** local mathematical producer; Lean source UNCOMPILED as of October 11, 2026. No GitHub Actions minutes used.

## Why this is not duplicate nodal coordinate work

The CP2 sources already handle rescaling x or y in the original node
R[x,y]/(xy-t^e) by base units and swapping its branches. But a Cartier
hypersurface on two overlapping affine presentations may also have its
defining equation f replaced by u*f, with u an invertible function on the
ambient overlap. This equation-unit transition is distinct from the
coordinate change and must be respected by intrinsic conormal/dualizing
adjunction before global gluing.

The existing PrincipalConormalFrame already builds the ORIGINAL
  I = (f),  I.Cotangent = I/I²,
  equationElement f ∈ I, equationClass f=[f] ∈ I/I²,
  conormalFrame f (hf : f is a nonzerodivisor),
and generatorMap directly from the ideal-to-cotangent projection.

## New source: PrincipalConormalUnit.lean

For an arbitrary commutative ring A and any u∈A×:

1. equationIdeal_unit: the actual ideals (uf) and (f) are equal.
2. unitEquationElement: the original element uf is expressed in the
   SAME ideal I as u • equationElement f, not replaced by a formal line.
3. unitEquationClass: in the original I/I²,
      [u f] = u • [f].
   This uses the original I.toCotangent linear map, not an assumed
   determinant comparison or a consequence of Picard-class equality.
4. unitEquationClass_cancel: the inverse unit recovers [f].
5. unitEquationClass_cocycle: for all u,v∈A×,
      [(uv) f] = u • (v • [f]).
6. conormalFrame_unit_generator: if f is a nonzerodivisor, the ORIGINAL
   conormalFrame evaluates this actual rescaled generator to the literal
   quotient-ring residue class of u in A/(f). The proof uses the
   existing generatorMap_mk and its inverse equivalence, not a new frame.

This is the local unit transition for the *equation* itself, valid even
for ambient local units not pulled back from the number-field base.

## Remaining geometric and verification obligations

- Compile this module with pinned Lean 4.28.0 and run its axiom audit.
  It has not been compiled; preceding CP2 nodal modules also lack a
  kernel receipt. Static API inspection is not a substitute.
- Extend from the identity of ideals to the canonical transported map
  of the full global lci conormal sheaf and its derived determinant,
  including chart restrictions, arbitrary étale equations, signs,
  and the adjunction functor. Then glue the actual cotangent defect
  over the arithmetic surface.
- Construct the canonical global generic Mumford section, prove the
  correct finite discriminant orders, and establish the genuine
  Quillen/Deligne/Faltings metric normalization and arithmetic-degree
  identity. None of these is implied by this local equation lemma.

## Independent exact check

The companion test evaluates the actual conormal coordinate of uf for
f=x-a over A=Q[x,x^-1]. Units c*x^k can be nonconstant and have negative
powers. It checks 10,000 exact Laurent-unit, inverse, two-unit cocycle
and dual-evaluation examples. This is a finite regression only, NOT
Lean verification.

Focused commands in a compatible checkout:

    lake build RequestProject.Mumford.PrincipalConormalUnit
    lake env lean RequestProject/Mumford/PrincipalConormalUnitAudit.lean
    python3 tests/drr_principal_conormal_unit_regression.py
