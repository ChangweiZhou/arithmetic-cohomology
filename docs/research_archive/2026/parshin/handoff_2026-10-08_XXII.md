# Genus 3 arithmetic BMY — conceptual iteration XXII (2026-10-08)

## What is checked and what is proposed

This memo is a **quantifier and invariant audit**, not an unconditional general BMY theorem or a local Lean build. GitHub `ChangweiZhou/arithmetic-cohomology` heads inspected: `codex/parshin-ramification` at `05e279f7d55b1bd061e9350f9fdd5bd297793c07`, and `main` at `dfbb386c4f7f1d3090827e9d129fefbe0b1b4515`. The repo checks exact coefficient algebra, actual holomorphic graph patches, integral DRR maps, and analytic L² ingredients; it does *not* prove a global arithmetic BMY inequality. The distinction between original ternary discriminants, stable node boundary, Hodge-frame indices, and Horikawa/Petri indices is explicit in `docs/Parshin/HORIKAWA_DEFECT.md`.

Let \(C/\mathbb Q\) be smooth nonhyperelliptic genus three and let \(K/\mathbb Q\) be a finite extension over which it has a stable model. Define the **stable nodal boundary** by
\[
D_{\rm node}(C)=\frac1{[K:\mathbb Q]}\sum_{\mathfrak p}\delta_{\mathfrak p}\log N\mathfrak p,
\]
where \(\delta_{\mathfrak p}\) is the sum of node thicknesses (with the standard geometric weighting). Define \(W(C)\) as the correspondingly normalized Arakelov self-intersection of the relative dualizing sheaf in the customary Arakelov metric. This is **not** the plane polynomial discriminant or Artin conductor. In genus \(>1\), the standard \(W\) is strictly positive (Faltings–Ullmo/Bogomolov positivity).

## Finding 1: explicit obstruction, already over Q

The Klein quartic
\[
C: X^3Y+Y^3Z+Z^3X=0
\]
(over \(\mathbb Q\), nonhyperelliptic, genus three) has primitive ternary quartic discriminant \(7^7\), hence smooth plane reduction at every rational prime except 7. Lercier–Lorenzo García–Ritzenthaler, *Stable Models of Plane Quartics with Hyperelliptic Reduction* (arXiv:1906.00795), Example 1.1, explicitly constructs smooth hyperelliptic reduction after \(\mathbb Q_7(\sqrt[4]{-7})\): a weighted-projective toggle model whose special fibre has a squarefree branch octic \(x^8+14x^4z^4+z^8\) (mod 7, \(x^8+z^8\)). With \(K=\mathbb Q(\sqrt[4]{-7})\) the curve has everywhere good reduction: at places over p ≠ 7 by base change of an already smooth model, and at places over 7 by the explicit good local model. Hence \(D_{\rm node}=0\). Since \(W>0\), the blanket statement \(W<3D_{\rm node}\) fails, even when the genus-three generic fibre is nonhyperelliptic over \(\mathbb Q\).

The **metric normalization is essential**: check that \(W\) is the standard nonnegative Arakelov self-intersection, not a distinct signed invariant. The conclusion does *not* assert failure of a version using an Artin conductor, discriminant of the base field, primitive equation discriminant, extra horizontal terms, or a restricted class of curves with geometrically bad stable reduction.

References:
- https://arxiv.org/pdf/1906.00795, Example 1.1, pp. 1–2.
- https://arxiv.org/pdf/1803.05816, Remark 5.15, Klein potential good hyperelliptic reduction at 7.
- https://encyclopediaofmath.org/wiki/Arakelov_geometry, strict Arakelov self-intersection positivity.
- https://epubs.siam.org/doi/full/10.1137/25M1804091 (Yuan 2026 survey, admissible self-intersection positivity).

## Finding 2: a rigorous non-unimodular coordinate-gauge regression

Take the Fermat quartic \(F=X^4+Y^4+Z^4\) and for any integer \(m>0\) put \(F_m=m^4X^4+Y^4+Z^4\). These are all **primitive** integer forms and all define the *same* curve over \(\mathbb Q\) by \([X:Y:Z]\mapsto[mX:Y:Z]\).

A ternary quartic's primitive discriminant is a relative invariant of \(\mathrm{GL}_3\) of weight 36; therefore
\[
\operatorname{Disc}(F_m)=m^{36}\operatorname{Disc}(F).
\]
Let \(\alpha(F)\) be the wedge of the three adjunction residues \(X\Omega/F,Y\Omega/F,Z\Omega/F\). Under \(A=\mathrm{diag}(m,1,1)\), their pullback basis-change matrix has diagonal \((m^2,m,m)\); thus \(\alpha(F)\) pulls back to \(m^4\alpha(F_m)\). For the coordinate Gram determinant \(G_F\),
\[
\det G_{F_m}=m^{-8}\det G_F.
\]
Consequently the proxy
\[
B_{\rm plane}(F)=-6\log\det G_F-4\log|\operatorname{Disc}(F)|-\delta_F+12\log(2\pi)
\]
changes by \(-96\log m\), though the intrinsic \(W-3D\) is unchanged.

The *real* frame/discriminant relation is
\[
\log|\operatorname{Disc}(F)|=D_{\rm node}+9J+I,
\]
where \(J\) measures change between coordinate and stable determinant lines, and \(I\) is the actual stable Petri/Horikawa length. Its coordinate transformation satisfies \(J(F_m)=J(F)+4\log m\) (global normalized logarithmic index), while \(I\) is intrinsic. The stable Faltings height obeys \(h_F=-(1/2)\log\det G_F-J\) in a globally trivialized determinant-line framing over \(\mathbb Q\). Thus the genuine expression is
\[
W-3D_{\rm node}=B_{\rm plane}(F)+24J+4I,
\]
and the \(+96\log m\) correction cancels the fake \(-96\log m\).

An alternative coordinate invariant is the *modular norm*
\[
|\operatorname{Disc}(F)|^2(\det G_F)^9,
\]
whose covariance exponent is \(2\cdot36-9\cdot8=0\). Klein's formula identifies this with the appropriately normalized norm of the \(\chi'_{18}\) Hodge section (sign/primitive constant aside). This is a **necessary invariance check**, not an estimate with the sign needed for BMY. Smooth hyperelliptic proximity can make this modular norm vanish.

At any odd prime p dividing m, the original Fermat quartic is smooth modulo p, while \(F_m\) has a highly singular plane special fibre; its extra plane discriminant valuation \(36v_p(m)\) is purely a presentation defect. This makes a compact exact Lean regression for the published Horikawa model comparison.

## The conceptual re-plan

1. **Freeze the theorem.** State the exact field quantifier, stable extension, metric, and meaning of D. If D is *only* stable node thickness, the unrestricted conjecture is false by Klein; stop trying to prove it. Consider (but do not presume) corrected versions using conductor or a base-field/height term, or restrict to genuinely stable-bad curves.
2. **Demand gauge invariance.** For every proposed discriminant/Hodge inequality, formalize covariance under \(A\in\mathrm{GL}_3(\mathbb Q)\) and include every integral model index. Test on diagonal m and non-diagonal integral changes. No raw-height claim should pass this test accidentally.
3. **Select a genuinely new signed inequality** not equivalent to restating BMY. The existing Prym kernel method requires a *lower* bound for kernel arithmetic degree, whereas usual slope tools point the other way; graph negativity and adelic modular identity do not supply it. The proof must include the full integral and analytic corrections and pass the known rank-two Hermitian countermodels.
4. **Do not use Lean declaration counts as progress on the main conjecture.** Kernel verification is excellent for closing *specific* local claims; it cannot discharge false external geometric hypotheses or rescue a false universal statement.

## Suggested Lean handoff

Create a scoped package `Parshin/InvariantRegression` (do not change existing proofs). Reuse `Horikawa.symmetric_square_det`, `Horikawa.normalized_exact`, actual quartic polynomial/adjunction interfaces if available; prove for the explicit Fermat family and all \(m\ge1\): primitive coefficients, smooth characteristic-zero generic fibre, coordinate-equivalence; discriminant relative-weight-36 covariance with exact normalization (may need a new resultant theorem); adjunction Hodge determinant basis-change \(m^4\) and \(m^{-8}\) Gram; the balanced \(\chi'_{18}\) norm invariant; algebraic cancellation of model index; and a standalone classical-to-Lean geometric bridge for the Klein smooth model. Clearly mark any imported relative discriminant/geometric positivity theorem as external, not as an axiom asserting the desired inequality. Avoid pretending to have formalized the Klein stable model until it is constructed.
