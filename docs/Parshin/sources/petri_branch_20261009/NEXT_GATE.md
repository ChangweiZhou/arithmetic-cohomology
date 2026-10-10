# Immediate Parshin follow-up: one unsplit four-cover packet

**Pinned research snapshot:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, examined through `c717ea8b50d70b2545983882bba040799afd9620`. This is a proposed new checkpoint; no repository changes or Lean proofs are claimed here.

## Single research target

For the actual genus-three quartic

\[
C_a:(a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0,
\qquad a=5^{2m},\ m\ge1,
\]

construct an **integral, unsplit** Plücker evaluation packet over the fixed field \(L=\mathbb Q(i,\sqrt2)\), beginning with the degree-four projection

\[
\pi_B=[Y:X-Z],\quad D=\pi_B^{-1}(0+\infty+\sqrt2).
\]

The three geometric fibres contain twelve distinct points in characteristic 5 and remain unramified there. The exact finite-fibre branch resultant is

\[
\operatorname{Res}_x(x^8+x^4+1,cx^2-x-c)=(c^2+1)^2(3c^2+1)^2.
\]

At \(c=\sqrt2\) it is 441, while the projection quadratic discriminant is 9. A six-by-six minor of the bicanonical evaluation at 5 is \(-112\sqrt2\), a unit. The canonical rank-three evaluation packet is also primitive. The Petri multiplication determinant is \(s\), where \(s^2=-a/(a+1)\) and \(v_5(s)=m\).

## Exact local acceptance criteria

1. **Degree-twelve fibre algebra.** Construct the three finite flat fibre algebras and their line-bundle evaluation modules on an actual integral model, with no choice of twelve independent global points. Verify the special-fibre distinctness and rank conditions.
2. **Full Plücker contents.** Prove, using or extending `RequestProject/Parshin/Envelope/`, the actual ideal equality \(I_6(E_2\mu)=\det(\mu)I_6(E_2)\) and compatible complex wedge-norm identity, retaining *all mixed minors*.
3. **Prime 5 regression.** Verify in integral rings that \(v_5(I_3(E_1))=v_5(I_6(E_2))=0\), \(v_5(I_6(E_2\mu))=m\). Do not infer these from a supplied target valuation.
4. **One thick-node regression.** At a prime \(q\ge7\) dividing \(3a+1\), compute the actual node chart and the evaluation determinant/Fitting ideals as functions of \(k=v_q(3a+1)\). Record the coefficient of \(k\log q\) in the **signed net cost** after subtracting the full nodal boundary. Compare with a prime dividing \(a-1\) where this projection centre stays outside the special fibre.
5. **Global and metric gate.** Only after (4) succeeds, stack the four centre projections and derive one globally coordinated determinant section and its archimedean row/Plücker bound. No placewise change of preferred minor without transition costs.

## Stop condition

If the best **globally legal** packet has an uncancelled positive term proportional to \(k\log q\) at a thick node, the reduced-support mechanism has not succeeded. Report the obstruction rather than promoting a numerical consumer with the desired bound as a hypothesis.

The complete proofs, assumptions and exact regression script are in `PARSHIN_PETRI_PLUCKER_ITERATION.md` and `verify_petri_plucker.py`.
