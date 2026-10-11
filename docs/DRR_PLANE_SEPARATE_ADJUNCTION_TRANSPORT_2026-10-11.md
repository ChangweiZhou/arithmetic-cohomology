# DRR CP2: full local plane adjunction across separately presented equations

**2026-10-11 | branch codex/drr-branch | Lean source UNCOMPILED.**

## Exact mathematical comparison

Consider the ACTUAL original plane hypersurfaces
\[
A'=R[X,Y]/(wF), \qquad A=R[X,Y]/(F),
\]
where R is any commutative base and w is a unit of R[X,Y].
The original PlaneResidueNaturality.quotientIdentification provides
the literal quotient algebra isomorphism q:A'≃A.
The earlier PlanePresentationUnitComparison already constructs
the genuine Kähler differential map Ω_(A'/R)→Ω_(A/R)
and proves that the independent residue maps agree.

**New producer** PlaneSeparateAdjunctionTransport.lean connects the rest
of the actual local adjunction, without constructing a new target
Mumford isomorphism:

1. rescaledRegular: regularity of F implies regularity of wF;
   no extraneous regularity hypothesis is introduced.
2. formsTransport and determinantTransport: coordinate changes in
   the ORIGINAL ambient rank-two forms and its exterior determinant.
   determinantTransport_wedge proves that every wedge of two ambient
   forms is sent to the wedge of their transported forms, rather than
   only assigning a scalar to one determinant generator.
3. conormalTransport: the ACTUAL I/I² transfer built using the
   existing conormal frames. Its conormalTransport_equationClass
   lemma identifies the genuine defining-equation generator:
   [wF] ↦ w-bar[F], using the original rescaled equation
   class, not an assumed class-group equality.
4. normalTransport: the contravariant transport on the ORIGINAL
   normal dual, with coefficient w-bar⁻¹.
   normalTransport_evaluation proves for **every** original
   conormal element k and functional φ:
      normalTransport(φ)(conormalTransport(k))=q(φ(k)).
   This is stronger than verification on the chosen generator.
5. adjunctionTransport_tmul proves, for every original determinant
   element t and normal functional φ:
      KaehlerIdentification(Adj_wF(t ⊗ φ))
        = Adj_F(determinantTransport(t) ⊗ normalTransport(φ)).
   Both Adj maps are the ALREADY EXISTING
   PlaneAdjunctionIsomorphism.adjunctionEquiv, and the proof derives
   the equality by applying the previously proven independently
   constructed residue isomorphism. The Jacobian of the coordinate
   identity is one; the w-bar⁻¹ normal-dual factor matches
   the inverse w-bar-residue normalization.

No new MumfordIso, no scalar metric chosen to force an equality,
and no sorry, admit, axiom, or abstract comparison premise.

## Exact limitations and next critical path

- **Compiler verification:** Neither this file nor its more recent CP2
  dependencies has a Lean compilation receipt in this environment.
  The container lacks Lean/Lake and the pinned Mathlib cache, and no
  GitHub Actions minutes were used. The #print axioms audit is unrun.
- **Globalization:** This solves the local smooth derivative-chart
  pure-tensor comparison under equation multiplication by an ambient
  unit. It does NOT construct a global semilinear tensor equivalence,
  prove arbitrary étale nodal-chart gluing, or compare all lci embeddings
  of the ACTUAL original arithmetic surface.
- **Mumford and metrics:** The canonical generic Mumford comparison
  section, its exact discriminant orders, the genuine Quillen/Deligne/
  Faltings metric normalization, and the arithmetic-degree identity
  are still open.

## Independent tests

tests/drr_plane_adjunction_separate_presentations_regression.py
passed 12,000 exact dual-number coefficient examples with nonconstant
ambient polynomial units and all finite-field unit-inverse checks.
It tests the defining equation relation, wedge behavior, the complete
conormal/normal pairing, the residue-generator inverse unit, the
adjunction scalar, and the two-unit cocycle. It is NOT a Lean proof.

Focused compilation in a checkout with the pinned Lean 4.28 toolchain:

    python3 scripts/verify_drr_cp2.py --stage RequestProject.Mumford.PlaneSeparateAdjunctionTransport --timeout 300
    lake env lean RequestProject/Mumford/PlaneSeparateAdjunctionTransportAudit.lean

If that build fails, repair the FIRST ACTUAL compiler error
before adding more CP2 source.
