# Wentworth: anchored radial energy and real trace-density argument

**Date:** 2026-10-11. **Branch:** \`codex/wentworth-branch\`.
**Endpoint:** the density of the genuine real inner boundary trace range
needed to replace the actual-range continuation by an all-real-L² bounded
continuation before Wentworth (2008), Proposition 3.5.

## Existing geometric inputs, not new assumptions

The branch constructs the original smooth scalar Dirichlet minimizer in
\`ComplexFibreScalarDirichletMinimizer.lean\`. Given original smooth \(f\)
and a smaller logarithmic disk radius \(a\), its actual graph representative
\(g_a\) satisfies

\[
 Jg_a=Jf\quad\text{a.e. on }B_a,\qquad
 \|Dg_a\|\le\|Df\|,\qquad
 \|D(g_a-f)\|\le2\|Df\|.
\tag{1}
\]

Here \(J\) is the original scalar-area L² input and \(D\) the original
half-normalized global \(\bar\partial\), not an abstract boundary model.
\`ComplexFibreScalarDirichletExteriorRealization.lean\` constructs, whenever
\(a<b\) and the closed disk \(B_b\) lies in the original chart, an original
globally smooth \(F_a\), with \(\Re F_a\) genuinely harmonic on the closed
exterior of \(B_b\), and with \(JF_a=\chi_a Jg_a\), where \(\chi_a=1\) on a
neighborhood of the entire closed exterior of \(B_b\).

The **already proved** global Green identity in
\`ComplexFibreSmoothScalarRealEnergy.lean\` gives the energy contraction
\(\|D\Re h\|\le\|Dh\|\) for original smooth \(h\). It is important that this
is an integrated closed-surface identity: a pointwise inequality bounding
the whole complex gradient by \(\bar\partial h\) would be false. The
pointwise real-scalar calculation in
\`WentworthScalarCoordinateEnergy.lean\` gives
\(\lvert\nabla u\rvert^2=4\lvert\bar\partial u\rvert^2\).

The new \`WentworthLogPolarRadialEnergy.lean\` makes explicit the exact
pointwise inequalities for the **actual** log-polar field \(u\):
\[
 |\partial_t(u\circ\mathrm{logPolar})(t,\theta)|^2
 \le e^{2t}|\nabla u(e^t\cos\theta,e^t\sin\theta)|^2,
\tag{2}
\]
and the analogous angular bound. Both follow from the already constructed
\`energy_logPullback\`, with no harmonicity or supplied DtN operator.

## The anchored estimate (mathematical proof)

Let \(v\) be a **real** Sobolev \(H^1\) scalar on the compact surface whose
restriction vanishes a.e. inside \(B_a\). On \(A_{a,b}=\{e^a<|z|<e^b\}\),
let \(w(t,\theta)=v(e^t e^{i\theta})\). The real \(H^1\) trace from inside
at \(t=a\) is zero. Absolute continuity of one-dimensional Sobolev slices
and Cauchy--Schwarz give for almost all angles
\[
 |w(b,\theta)|^2
 =\left|\int_a^b\partial_t w(t,\theta)\,dt\right|^2
 \le (b-a)\int_a^b|\partial_t w(t,\theta)|^2\,dt.
\]
Integrating against probability Haar measure and applying (2) yields
\[
 \|\operatorname{Tr}_b v\|^2_{L^2(d\theta/2\pi)}
 \le {b-a\over2\pi}
       \int_{A_{a,b}} |\nabla v(z)|^2\,dx\,dy.
\tag{3}
\]
The Jacobian is \(dx\,dy=e^{2t}dt\,d\theta\); hence no spurious
\(e^{\pm a}\), radius, or \(2\pi\) factor may be inserted in (3).

The global smooth graph is dense **by the definition of the actual closed
graph** in \`ComplexFibreIntegratedGlobalGraph.lean\`. If \(h_n\) tends
in that graph norm, then \(\Re h_n\) tends in original area L² and,
by the already proved real energy contraction and the real-scalar
Wirtinger identity, is Cauchy in the local real \(H^1\) gradient norm.
Thus \(\Re(Jg)\) admits a unique real \(H^1\) representative and
\[
 \int_X|\nabla\Re(Jg)|^2 \le4\|Dg\|^2.
\tag{4}
\]
The coordinate-local \(H^1\) construction and its trace are the part of
this argument **not yet encoded in Lean**. Equation (4) uses precisely
the original scalar energy normalization and compact closed geometry.

Apply (3)--(4) to \(v_a=\Re(J(g_a-f))\). By (1), \(v_a=0\) a.e. in \(B_a\)
and its radial trace at \(a\) is zero. Consequently
\[
 \|\operatorname{Tr}_b\Re(Jg_a)-\operatorname{Tr}_b f\|_H^2
 \le {2\over\pi}(b-a)\|D(g_a-f)\|^2
 \le {8\over\pi}(b-a)\|Df\|^2.
\tag{5}
\]
The exact coefficient is for the half-normalized Wirtinger and Euclidean
coordinate-area conventions in the cited files; any alternative
normalization must first be compared to those definitions.

Since \(\chi_a=1\) on a genuine neighborhood of the outer boundary,
\(JF_a=Jg_a\) there in scalar-area L². Local \(H^1\) trace uniqueness
identifies
\(\operatorname{Tr}_b(\Re F_a)=\operatorname{Tr}_b(\Re Jg_a)\).
Thus (5) provides a sequence of **actual original smooth real harmonic
exterior** fields \(\Re F_a\), for \(a\uparrow b\), whose true traces converge
strongly in real \(L^2(d\theta/2\pi)\) to the trace of any original smooth
real datum \(f\).

Every real smooth \(2\pi\)-periodic circle function \(h\) can be realized
as such a trace: choose an annulus around \(|z|=e^b\) in the original
frame, multiply \(h(\arg z)\) by a real smooth radial bump identically
one near \(|z|=e^b\), and extend by zero outside that chart. The
real smooth periodic functions are dense in real circle L². Therefore,
**at the ordinary analytic mathematics level**, the closure of the real
trace range of the actual original smooth harmonic exterior space at
radius \(b\) is the full real circle L². Only after that statement is
established should the constructed continuation be complexified.

## The exact remaining Lean integration gates

These must not be replaced by new axioms, hypotheses for the endpoint,
or by changing the actual-range domain to all complex L² by fiat.

1. **Completed real graph to local real \(H^1\):** extend the proven smooth
   real-projection energy contraction by graph density and local
   Wirtinger energy; prove the equality of the chart representatives with
   the real part of the genuine area-L² input.
2. **Anchored Sobolev circle trace:** formalize slicing/FTC, the
   probability-Haar \(L^2\) estimate (3), and zero trace from zero
   a.e. on the inner disk. The new Lean producer establishes only the
   pointwise radial and angular portions of this estimate.
3. **Outer trace locality:** identify the actual smooth cutoff field
   \(\Re F_a\) with the completed \(H^1\) trace of \(\Re Jg_a\) at
   the outer circle, using its proved multiplier equality and
   \(\chi_a=1\) near the exterior.
4. **Smooth trace realization and density:** establish the chart-bump
   construction and density of smooth real periodic functions in the
   genuine real circle \(L^2\); then close (5) in the original
   \`ComplexFibreExteriorContinuationGraph\` domain. Complexification
   is a separate corollary.
5. **Downstream:** geometric Dirichlet-to-Neumann and normal traces,
   Proposition 3.5, trace-ideal determinant and Corollary 3.6 remain
   outside this step.

## Verification boundary

This changes a substantive mathematical estimate and isolates a concrete
Lean proof producer, but **does not claim that (3)--(5) or density have
been kernel-checked**. The two new Lean pointwise lemmas have direct
proof terms and a corresponding \`#print axioms\` audit source, but the
runtime used for this edit has no Lean/lake compiler or pinned Mathlib
installation, so no local Lean build or axiom output has been observed.
Do not treat the audit file's presence as a passing receipt. No hosted
CI or whole-repository build was run.

This mathematical note is not Wentworth Proposition 3.5, the determinant
limit \(1/2\), or the spin-1 bosonization theorem.


## Additional direct geometric producer (this iteration)

\`ComplexFibreSmoothScalarRealDiskEnergyBound.lean\` proves, by composition
of the **actual** global form-energy identity, nonnegative compact-exterior
energy, and the original real-projection contraction, that every globally
smooth complex scalar \`f\` obeys the disk-local bound
\[
 \int_{|z|\le e^b} |\nabla\operatorname{Re}(f\circ\phi^{-1})(z)|^2\,dx\,dy
 \le 4\,\mathcal E_{\bar\partial}(f),
\]
with the disk field constructed using the original cutoff/chart carrier.
In Lean the endpoints are
\`complexFibreSmoothRealScalar_roundDisk_energy_le\` and
\`complexFibreSmoothScalar_realPart_roundDisk_energy_le\`.
This eliminates a separate local energy axiom for the smooth-core part of
the proposed graph-to-Sobolev argument. It does not yet prove the completed
graph trace inequality or real-L² trace density, which require extension by
closure and an anchored trace theorem. The source and audit declarations
have been published but not kernel-compiled in this environment.


## 2026-10-11 subsequent proof slices on the same branch

Four direct proof producers extend the smooth geometric source above:

* \`ComplexFibreScalarDirichletStability.lean\`: for any two original
  closed-graph inputs \(f_1,f_2\), their genuine disk-constrained Euler
  minimizers satisfy
  \(\|D(g_1-g_2)\|\le\|D(f_1-f_2)\|\), with literal equality of restricted
  scalar-area L² inputs. The same source proves
  \(\|D(g-f)\|\le2\|Df\|\). The proof derives these inequalities from the
  actual variation subspace and Euler orthogonality, not a supplied
  boundary operator.
* \`WentworthLogPolarRadialCauchy.lean\`: proves interval
  Cauchy--Schwarz from nonnegative centered variance and applies the
  previously constructed radial FTC to the original smooth field.
* \`WentworthLogPolarRadialEnergyIntegral.lean\`: integrates the existing
  exact conformal radial-gradient inequality. For a genuine smooth
  Cartesian \(u\), it obtains
  \[
     |u(e^b e^{i\theta})-u(e^a e^{i\theta})|^2
     \le (b-a)\int_a^b e^{2t}
       |\nabla u(e^t e^{i\theta})|^2\,dt .
  \]
* \`ComplexFibreScalarCircleRadialEnergy.lean\`: specializes the same
  estimate to the actual original frame-chart circle evaluations of
  globally smooth real scalars, using the already proved chart-germ
  identity and its original smooth real projection.

Thus the **radial pointwise analytic gate is represented by explicit
proof terms**, not merely asserted. The next exact result to construct
is the angular integration/Fubini step
\(\|\mathrm{Tr}_b v-\mathrm{Tr}_a v\|_H^2
 \le (b-a)/(2\pi)\int_{A_{a,b}}|\nabla v|^2\)
for original *smooth* fields. After that, extend the real gradient and
trace operators along the genuine global closed graph, apply the
anchored estimate to disk-vanishing variations, use the already constructed
smooth exterior cutoff-realization, and prove real trace-density.

These added Lean files have been source-fetched from the published branch,
but no pinned Lean kernel build or recursive axiom output was executed here.
They must not be recorded as kernel-certified results until that audit runs.


## Smooth geometric endpoint obtained in the next iteration

The following source proofs have now been published in succession on the
same Wentworth branch:

1. \`WentworthLogPolarAngularEnergy.lean\` — angular integration of the
   radial Cauchy estimate and Fubini on the actual smooth rectangle.
2. \`WentworthRoundDiskRadialTraceEnergy.lean\` — identifies its angular
   integral with the squared difference of the constructed
   probability-Haar circle L² traces (including the exact \(1/(2\pi)\)).
3. \`WentworthLogPolarAnnulusTraceEnergy.lean\` — uses genuine
   log-polar Jacobian/zero-measure seam/periodic derivatives to identify
   the cylinder integral with the true Cartesian annulus energy:
   \[
     \|T_bu-T_au\|_H^2
       \le \frac{b-a}{2\pi}
          \int_{\{e^a\le|z|\le e^b\}}|\nabla u(z)|^2\,dx\,dy .
   \]
   Here \(u\) is any actual smooth real Cartesian field and \(a<b\).
4. \`ComplexFibreSmoothScalarCircleTraceEnergyBound.lean\` — integrates
   this annulus result with the original global real-part energy
   contraction, yielding a direct theorem for every original smooth
   complex scalar \(f\) on the actual compact complex fibre:
   \[
      \|T_b(\operatorname{Re}f)-T_a(\operatorname{Re}f)\|_H^2
        \le \frac{2(b-a)}{\pi}\,
               \mathcal E_{\bar\partial}(f).
   \]
   This is valid for \(a<b\) and the original chart's closed disk of
   radius \(e^b\) contained in its target.
5. \`ComplexFibreSmoothScalarCircleTraceContinuity.lean\` —
   specializes to zero inner trace and derives strong \(H\)-continuity
   of the original smooth real traces as \(a\uparrow b\).

All five files have separate \`#print axioms\` audit source files.
**Publication is verified, but no kernel build/audit has yet been run
for this new set**, and the proof interfaces should be treated as
source-level rather than kernel-certified until the pinned Lean build
reports success. No new \`axiom\` or \`sorry\` command is introduced
in these sources.

The remaining proof-theoretic gap is sharply localized:
the genuine original completed graph
\`complexFibreIntegratedGlobalGraph\` must acquire a **real local H¹
representative and its circle trace** by density and the already
proved smooth gradient contraction. Then show (i) its trace agrees
with the original smooth cutoff realization where \(\chi=1\);
(ii) zero disk restriction implies zero anchored inner trace;
(iii) the resulting \(O(\sqrt{b-a})\) bound applies to the
actual minimizer-minus-input difference. This gives real trace-range
density, and only then permits identifying the completed continuation
with full real \(L^2\). The complexification and geometric DtN
operator needed for Proposition 3.5 remain later gates.

The new lemmas do **not** establish full Proposition 3.5,
Corollary 3.6 or the spin-one bosonization coefficient theorem.


## Iteration: actual completed two-radius trace-difference operator (2026-10-11)

Four new mathematical Lean producers on the canonical Wentworth branch:

1. \`ComplexFibreScalarSmoothGraphCore.lean\` exposes the **literal**
   smooth scalar graph-pair map as a complex-linear dense map into the
   independently closed scalar graph. Its exact squared graph norm is
   the sum of the actual global scalar-area L² norm and original
   scalar \(\bar\partial\)-energy. This supplies the density and norm
   normalization for an honest closure argument.

2. \`ComplexFibreSmoothRealTraceDifference.lean\` constructs the
   original smooth real-part projection as **real-linear**, and forms
   the difference of the two already constructed original geometric
   Haar-L² circle traces. The proved smooth energy inequality
   yields the actual graph-norm bound
   \[
     \|T_b(\Re f)-T_a(\Re f)\|_H
       \le \kappa(a,b)\,\|\operatorname{graph}(f)\|,\qquad
     \kappa(a,b)=
       \sqrt{\frac{2(b-a)}{\pi}}, \quad a<b.
   \]
   No complex-linearity of \(\Re\) is asserted.

3. \`ComplexFibreScalarCompletedTraceDifference.lean\` uses Mathlib
   \`LinearMap.extendOfNorm\` on the **dense original smooth scalar
   graph** to construct a unique bounded real-linear difference
   \(D_{a,b}:G_{\mathrm{scalar}}\to H\). It agrees exactly with
   the original two-circle trace difference on all smooth data;
   \(\|D_{a,b}g\|\le\kappa(a,b)\|g\|\) for all completed graph
   inputs. Consequently \(D_{a,b}g\to0\) in the true Haar \(L^2\)
   space as \(a\uparrow b\), for every fixed graph input.

4. \`ComplexFibreIntegratedRealTraceDifference.lean\` restricts the
   **already proved** scalar/unit graph isometry between the
   independently constructed closed graphs. The resulting bounded
   two-circle trace difference is therefore defined directly on
   \`complexFibreIntegratedGlobalGraph\`—the actual Hilbert graph
   used by the geometric Dirichlet minimizer—and satisfies the
   identical bound and smooth-core comparison.

This closes a major functional-analytic **difference-operator**
construction, subject to kernel verification of the new code.
It deliberately does **not** infer existence of absolute
individual traces \(T_b g\) on arbitrary completed graph inputs
from difference estimates alone. Such an inference would be
mathematically unjustified because differences annihilate constants.

### Next exact geometric task (not yet proved)

Construct a bounded *radial-average local L² anchor* on a compact
chart annulus. For an original smooth complex scalar \(f\), prove
\[
  \int_{a_0}^{a_1}
    \|T_t(\Re f)\|_{L^2(d\theta/(2\pi))}^2\,dt
  \ \le\ C_{a_0,a_1,P,A}
          \|\operatorname{graph}(f)\|^2 ,
\]
where \(a_0<a_1<b\) and the annulus lies in the genuine original chart.
Use the existing chart-area change-of-variables theorem together with
strict positivity/compactness of the original area density \(A\);
derive \(C\) from that density rather than assuming a trace theorem.

Combine that anchor with the already proved two-radius difference
estimate to construct **individual** bounded real traces
\(T_b:G_{\rm scalar}\to H\), prove locality under \(L^2\) equality
near the circle, and show that a disk-vanishing completed variation
has zero trace on the disk side. The resulting anchored \(O(\sqrt{b-a})\)
estimate for the actual constrained minimizer \(g_a-f\) is the
remaining ingredient for real trace-range density; the actual
smooth harmonic exterior realization is already constructed.

Only **after** real trace density may the completed inward restriction
be identified with a map on all real circle \(L^2\), then
complexified and attached to the geometric DtN operator in
Wentworth Proposition 3.5.

### Audit boundary

These four new Lean proof producers were pushed with separate
\`#print axioms\` consumers and their exact remote source presence
was verified. No \`lake\`/Lean compiler run or recursive
kernel-axiom audit has yet been executed for these files in this
environment. Until such a check succeeds, all new source proofs
remain **unverified**; no new \`sorry\` or \`axiom\` commands were
added, but syntactic/theorem acceptance is not thereby guaranteed.


## 2026-10-11 further iteration: individual completed trace and local zero-trace route

This iteration has advanced beyond the earlier construction of
**differences** of circle traces. The actual single-circle real trace
is now a published Lean source construction on the same original
integrated Hilbert graph as the Dirichlet minimizers. Its proof
dependency chain is:

1. \`ComplexFibreAreaWeightLower.lean\`: derives a strictly positive
   minimum of the actual chart-area weight on a compact disk. No
   supplied lower-weight constant.
2. \`ComplexFibreRealDiskAreaAnchor.lean\` and
   \`ComplexFibreRealAreaL2NormAnchor.lean\`: derive the exact
   compact-chart real-squared mass identity and compare its unweighted
   disk integral with the original global scalar-area L² norm.
3. \`WentworthLogPolarRadialMass.lean\`: proves the exp(2t) Jacobian
   identity for the actual smooth radial value mass and bounds
   unweighted log-cylinder mass by Cartesian annulus mass.
4. \`WentworthRoundDiskRadialAverageAnchor.lean\`: supplies the
   missing **absolute-trace anchor** using radial averaging,
   the already constructed trace differences, and the genuine
   annular gradient energy. Its proof includes the constant mode.
5. \`ComplexFibreRealAnnulusMassGraph.lean\` and
   \`ComplexFibreUniformRealAreaAnchor.lean\`: connect annulus mass
   to the original scalar-area L² input and make the geometric lower
   constant independent of every smooth datum.
6. \`ComplexFibreSmoothRealSingleTraceAnchor.lean\`: derives
   \(\|T_b(\Re f)\|\le M\|\mathrm{graph}(f)\|\) for a single \(M\)
   depending on the geometric chart and chosen radii, but **not** on f.
   The proof uses no trace-field or assumed elliptic estimate.
7. \`ComplexFibreScalarCompletedRealSingleTrace.lean\`: constructs
   the unique bounded real-linear \(T_b\) on the independent closed
   scalar graph by the original dense smooth core and Mathlib's
   \`LinearMap.extendOfNorm\`.
8. \`ComplexFibreIntegratedRealSingleTrace.lean\`: transports the
   constructed \(T_b\) to the **actual integrated unit-line graph**
   used by the original disk-constrained Euler minimizer.
9. \`ComplexFibreSmoothCircleTraceCutoffIndependence.lean\`: proves
   the original smooth Haar-L² circle trace is independent of the
   enclosing compact chart cutoff used to construct the Cartesian field.
10. \`ComplexFibreCompletedRealTraceCompatibility.lean\`: proves
   on the dense smooth core, then on every completed scalar and unit
   graph input, that the separately constructed traces and differences
   agree:
   \[
       T_b(g)-T_a(g)=D_{a,b}(g),\qquad
       \|T_b(g)-T_a(g)\|_H
          \le \sqrt{\frac{2(b-a)}{\pi}}\,\|g\|_{\mathrm{graph}}.
   \]
   This is a mathematical compatibility theorem, not a definition
   of the single-circle trace by the difference operator.
11. \`ComplexFibreUniformLocalRealMass.lean\` and
   \`ComplexFibreSmoothLocalRealTraceAnchor.lean\`: preserve the
   original **disk-restricted** scalar-area mass, rather than
   replacing it by global L². This distinction is essential for
   Dirichlet variations whose scalar input vanishes inside the disk
   but need not vanish on its exterior.

The local smooth anchor established by the last producer can be
rewritten in a particularly useful quantitative form. With
\(a=b-2\varepsilon\), \(c=b-\varepsilon\), \(\varepsilon>0\), and
the strictly positive original geometric disk-weight lower bound
\(m_b\), one has, for an original smooth scalar \(f\),

\[
  \boxed{\;
  \|T_b(\operatorname{Re}f)\|_H^2
  \le
  \frac{e^{-2(b-2\varepsilon)}}{\pi m_b\,\varepsilon}
       \int_{B_b}(\operatorname{Re}f)^2\,d\mu[P,A]
     + \frac{8\varepsilon}{\pi}\,
       \mathcal E_{\bar\partial}(f).
  \;}
\tag{Local-anchor}
\]

Here \(B_b\) is the original inverse-chart closed disk. The real
area and dbar energy are the genuine existing ones; no other metric
normalization is introduced.

### The next precise closed-graph argument

Let \(g\in G\) satisfy the actual disk-vanishing constraint
\(\mathrm{DiskRestriction}_b(g)=0\). By the definition of the
independent scalar closed graph and the already proved graph density,
take original smooth \(f_n\) converging to \(g\) in full graph norm.
At fixed \(\varepsilon\), the local area term in (Local-anchor)
must tend to zero, while the derivative energy tends to
\(\|Dg\|^2\). The completed single-circle trace already exists and
is continuous, so passing \(n\to\infty\) gives

\[
  \|T_b g\|_H^2 \le \frac{8\varepsilon}{\pi}\|Dg\|^2.
\]

Sending \(\varepsilon\downarrow0\) forces **\(T_b g=0\)**.
The precise remaining Lean obligation is the equality/bound connecting
the original geometric disk area integral of smooth approximants with
the already constructed \`complexFibreScalarDiskRestriction\`
operator, and carrying it through graph closure.

**Boundary subtlety:** \`complexFibreScalarDiskRestriction\` uses an
open coordinate disk, while (Local-anchor) uses a closed disk. One must
either prove the boundary circle has zero mass for the genuine
constructed smooth area measure, or apply the anchor using averaging
radii strictly inside a smaller closed disk contained in the open
Dirichlet disk. Do NOT silently identify these integrals before
proving that measure-theoretic fact.

Once this local trace-zero theorem is proved, applying it to the
actual minimizer difference \(g_a-f\) gives
\[
  \|T_b(g_a)-T_b(f)\|_H^2
  \le \frac{2(b-a)}{\pi}\|D(g_a-f)\|^2
  \le \frac{8(b-a)}{\pi}\|Df\|^2,
\]
using the previously checked source-level factor-two minimizer bound.
The constructed smooth exterior realization agrees with \(g_a\) near
the outer circle, subject to the genuine completed trace locality
bridge. Smooth real circle functions are dense in the real Hilbert
boundary space, so the intended real trace-density theorem then
follows. Complexification and the true geometric DtN formula of
Wentworth Proposition 3.5 remain subsequent gates.

### Verification boundary

These new source files were written directly on
\`codex/wentworth-branch\`, with corresponding \`#print axioms\`
files. They have **not** been Lean/lake kernel-compiled or given a
recursive axiom-audit receipt in this runtime; a successfully
published source file is not a kernel-certified proof. The
single-circle trace and compatibility claims above describe
the intended explicit Lean theorem statements and proof terms.
Full trace density, Wentworth Proposition 3.5, Corollary 3.6,
determinant limits, and the bosonization constant are not claimed
complete.


## 2026-10-11 next reverse/forward iteration: disk trace-zero and quantitative minimizer convergence

The previous iteration stopped at the difference between an original
CLOSED inner-disk area integral and the prescribed OPEN-disk
\`complexFibreScalarDiskRestriction\`. This iteration resolves that
comparison **without claiming the boundary circle has zero measure**:
for any logarithmic radii \(\rho<a\), the closed coordinate disk
\(B_\rho\) is contained in the original open Dirichlet disk \(B_a^\circ\).
The smooth local real-square integral on \(B_\rho\) is controlled by the
true restricted \`Lp ℂ 2\` norm on \(B_a^\circ\).

Direct source producers added and published:

1. \`ComplexFibreSmoothRestrictedRealArea.lean\`: derives the
   L²-restriction mass bound from \`L2.inner_def\`,
   \`LpToLpRestrictCLM_coeFn\`, and the original smooth scalar
   a.e.-class comparison; proves closed-inner versus open-outer
   set inclusion.
2. \`ComplexFibreIntegratedSmoothScalarGraphNorm.lean\`: proves
   the actual original smooth scalar core dense in the
   \`complexFibreIntegratedGlobalGraph\`, and identifies its
   completed derivative squared norm **exactly** with the
   original smooth scalar Dolbeault energy.
3. \`ComplexFibreIntegratedLocalRealTraceAnchor.lean\`:
   transfers the uniform original local trace anchor to the
   **actual completed integrated Hilbert graph** by closed-property
   density. Another writer also published an overlapping theorem
   in \`ComplexFibreCompletedLocalRealTraceAnchor.lean\`, which
   should be reused instead of re-proving it in later iterations.
4. \`ComplexFibreDirichletInnerRealTraceZero.lean\`: proves that
   every original variation with zero scalar-area L² input
   inside the prescribed OPEN disk has zero completed REAL
   trace on every strictly smaller geometric circle, by
   sending the radial averaging interval to the outer circle.
5. \`ComplexFibreDirichletBoundaryRealTraceZero.lean\`:
   combines the preceding inner-zero theorem with
   original completed circle-trace continuity to deduce
   **zero REAL trace at the prescribed disk boundary**
   (the closed disk must be contained in the original chart).
   No boundary-measure-zero premise is used.
6. \`ComplexFibreCompletedRadialDerivativeEnergy.lean\`:
   strengthens the earlier completed trace-difference estimate
   from the full graph norm to the **original completed dbar
   derivative seminorm**:
   \[
      \|T_b(g)-T_a(g)\|_H^2
       \le \frac{2(b-a)}{\pi}\,\|Dg\|^2.
   \]
   It uses the original smooth scalar estimate, the original
   graph derivative normalization and dense-core closure.
   This avoids inserting a separate Poincaré inequality into
   the critical path.
7. \`ComplexFibreDirichletOuterRealTraceApproximation.lean\`:
   combines the completed zero inner trace, sharp radial
   estimate, and original Dirichlet minimizer derivative bound
   \(\|D(g_a-f)\|\le2\|Df\|\). Consequently for any
   \(a<b\) with the outer closed disk contained in the chart,
   there is an **actual disk-constrained Euler minimizer**
   \(g_a\in G\) with exact original restricted L² input
   \(R_ag_a=R_af\) and
   \[
     \boxed{\;
       \|T_b(g_a)-T_b(f)\|_H^2
          \le \frac{8(b-a)}{\pi}\,\|Df\|^2.
     \;}
   \]
8. \`ComplexFibreDirichletRealTraceConvergence.lean\`:
   uses a choice of the original minimizer at each \(a<b\)
   to derive actual strong Haar-L² convergence
   \[
      T_b(g_a)\longrightarrow T_b(f)
         \quad (a\uparrow b)
   \]
   for every fixed completed graph input \(f\).
   The choice is not a supplied continuation; every selected
   point satisfies the previously established original Euler
   existence result.
9. \`ComplexFibreRealMinimizerTraceClosure.lean\`:
   formalizes the closure statement that every actual
   completed trace \(T_b(f)\) lies in the closure of the
   original Euler minimizer traces \(T_b(g_a)\), retaining
   their exact original disk restriction and Euler conditions.

### Remaining geometric frontier

This iteration gives **density of original minimizer traces inside
the range of the completed real trace map**. It does **not yet**
identify these completed traces with the independent original
smooth harmonic exterior realizations, or prove that the completed
trace range is dense in all *real* circle L².

The now sharply localized missing bridges are:

* **Cutoff trace locality**: the already established original
  exterior realization produces genuine original smooth
  \(\chi,F\) with \(\chi=1\) on a neighborhood of the
  exterior of the outer circle, and
  \([F]_{L^2}=\chi\,[g_a]_{L^2}\).
  Derive \(T_b(F)=T_b(g_a)\) from that literal L² equality on
  a collar. This requires an **annulus-local** radial-average
  trace inequality; the disk-local anchor alone would
  incorrectly constrain the entire disk.
* **Density of original smooth boundary traces** in the
  *real* Haar-L² circle: exploit the existing
  \`complexFibreGlobalChartTest\` lift and original
  compact chart cutoffs to realize real trigonometric
  polynomial boundary functions. Use the existing
  two-sided Fourier basis for real-L² density. Do NOT
  assert an all-complex-L² continuation from real data.
* Once those are built, promote the already proved
  minimizer trace convergence to density of **actual smooth
  harmonic exterior traces**. Only then compare the
  completed real boundary restriction with Wentworth's
  geometric Dirichlet-to-Neumann map (Proposition 3.5),
  complexify correctly, and continue to Corollary 3.6.

### Verification status

All newly added theorem statements, proof-source files, and their
\`#print axioms\` audit consumers are published to
\`codex/wentworth-branch\`. **A Lean/lake kernel build and recursive
axiom audit have not been run in this runtime.** Accordingly the
new declarations are **source-level** proof attempts; publication,
absence of \`sorry\`, and mathematical plausibility do not establish
kernel certification. Do not mark Wentworth Proposition 3.5 or the
bosonization coefficient theorem as proved.


## 2026-10-11 real exterior harmonic trace-density source closure

After completion of the strict-inside-disk zero-trace result by the
parallel Wentworth agent, the latest forward sweep has **changed the
mathematical status** of the real trace-density gate.

### Actual geometric harmonic realization and locality

* \`ComplexFibreSmoothAnnulusRestrictedMass.lean\` gives a geometric
  **open annulus** mass comparison with the original scalar area-L²
  restriction. The bound comes from the original smooth positive
  chart-area weight and the exact Euclidean-to-complex annulus
  change of variables.
* \`ComplexFibreSmoothRealAnnularTraceAnchor.lean\` and
  \`ComplexFibreCompletedAnnularRealTraceAnchor.lean\` use it to
  control the original circle trace from the L² mass *only in that
  annulus* plus a shrinking derivative error.
* \`ComplexFibreCompletedAnnularRealTraceLocality.lean\` proves
  the original completed real circle trace at the annulus's outer
  boundary depends only on the original scalar L² input on that
  annulus. This uses no boundary null-measure assertion.
* \`ComplexFibreExteriorCutoffAnnulusOne.lean\` identifies a
  **strictly exterior open annulus** where the original smooth
  cutoff multiplier is identically one.
* \`ComplexFibreExteriorCutoffRealTraceLocality.lean\` transfers
  that actual multiplier equality to equality of the original
  completed real circle trace and ordinary trace of the original
  globally smooth harmonic exterior realization.
* \`ComplexFibreHarmonicExteriorRealTraceApproximation.lean\`
  combines this with the actual Dirichlet minimizer and proves,
  for any \(a<r<c<b\), a genuine smooth exterior real harmonic
  representative \(F\) with
  \[
   \left\|T_b(\operatorname{Re}F)-T_b f\right\|_{H}^{2}
       \le \frac{8(b-a)}{\pi}\|D f\|^{2}.
  \]
  The outer trace is an original geometric circle Haar-L² trace.
* \`ComplexFibreHarmonicExteriorRealTraceClosure.lean\` selects
  \(a\uparrow b\), proves strong convergence of the actual smooth
  harmonic exterior traces, and closes the original completed
  real trace range in the genuine smooth harmonic exterior
  trace set.

### Exact REAL Fourier density and the complete real trace target

* \`ComplexFibreSmoothScalarChartDatum.lean\` constructs an
  original **global smooth scalar** from arbitrary globally
  smooth complex plane data on a compact chart disk by using
  original compact-support chart tests and cancelling the
  proved canonical unit coefficient. Its value on that original
  disk is literally the prescribed input function.
* \`ComplexFibreRealFourierSmoothScalar.lean\` applies the
  construction to the actual real and imaginary signed disk
  Fourier modes. It realizes both
  \(\operatorname{Re}e^{in\theta}\) and
  \(\operatorname{Im}e^{in\theta}\) as genuine global smooth
  scalar REAL traces, with every \(n\in\mathbf Z\).
* \`ComplexFibreOriginalRealTraceFourierSpan.lean\` uses the
  genuine Mathlib Fourier Hilbert basis to prove density of
  the COMPLEX span of these original real trace classes.
  This intermediate result alone is NOT real-range density.
* \`WentworthCircleRealProjection.lean\` constructs the
  bounded real-linear operator
  \(P:H\to H,\;Pf=\operatorname{ofReal}(\operatorname{Re}f)\),
  and derives the crucial original Fourier identity
  \[
     P(c\,e^{in\theta})
       =(\operatorname{Re}c)\operatorname{Re}e^{in\theta}
       -(\operatorname{Im}c)\operatorname{Im}e^{in\theta}.
  \]
* \`ComplexFibreOriginalRealTraceDensity.lean\` applies \(P\)
  to Mathlib's Fourier Hilbert-basis series and proves REAL
  density in \(\operatorname{ran}P\) using finite real
  combinations of original global smooth scalar traces.
  No illegitimate complex-scalar real-range step occurs.
* \`WentworthCircleRealSubspace.lean\` proves \(P^2=P\),
  identifies the real circle space as the fixed-point space,
  and proves it is closed in the original Haar complex-L².
  It also proves original smooth periodic real trace classes
  lie in this subspace.
* \`ComplexFibreHarmonicExteriorRealTraceDensity.lean\` and
  \`ComplexFibreHarmonicExteriorRealTraceFullDensity.lean\`
  combine these mechanisms and record the exact REAL density
  conclusion, including all Fourier signs and the zero mode:
  \[
  \boxed{
  \overline{\left\{\operatorname{Tr}_b(\operatorname{Re}F):
    \begin{array}{l}
       a<r<b,\quad
       F\text{ is a genuine globally smooth scalar},\\
       \operatorname{Re}F\text{ is harmonic on the actual}\\
       \text{original exterior of radius }e^r
    \end{array}\right\}}^{\,L^2(S^1,\mathbf C)}
     \;=\;L^2(S^1,\mathbf R).
  }
  \]
  The right side is represented exactly as the closed range
  of the genuine real-part projection on the original
  probability-Haar complex-L² Hilbert space.

### Verification boundary and subsequent critical path

**All the results above are source-level formalization milestones.**
The commits carry original Lean theorem statements and proof terms,
but the pinned Lean kernel, all imports, and recursive
\`#print axioms\` consumers have **not** been executed in this
runtime. Publication of a source file is not an acceptance receipt
and the equation above must not be reported as kernel-certified
until that audit runs. Avoid inserting a new abstract axiom to
bridge potential Mathlib API mismatches.

Conditional on kernel-checking this sweep, the real density
obstruction is closed. The next mathematical tasks are:
(1) complexification on the same original exterior domains,
while retaining the real versus complex trace distinction;
(2) identification of the genuine original exterior
Dirichlet-to-Neumann (DtN) boundary graph with the
paper's operator and positivity/regularity properties;
(3) Wentworth §3 Proposition 3.5 and Corollary 3.6,
followed by determinant gluing/limits and the bosonization
coefficient. No assertion of Proposition 3.5 or the determinant
formula is introduced by the current density result.


## 2026-10-11 geometric real DtN graph single-valuedness and operator milestone

The subsequent original-geometry sweep has now gone beyond the REAL
harmonic exterior trace-density source endpoint. The geometric boundary
value / scaled exterior normal relation is constructed on the original
compact complex fibre, with witness
\((a,r,F)\), \(a<r<b\), \(\Re F\) original smooth harmonic on
the exterior of the disk of radius \(e^r\).

### Exact mathematical argument

The new proof sources establish:

* \`WentworthLongitudinalTraceLinear.lean\`: the actual longitudinal
  Fréchet derivative and Haar-\(L^2\) trace are additive and real-linear.
* \`WentworthGeometricNormalLongitudinal.lean\`: the original
  scaled **exterior** outward normal is
  \[
      e^b\,\partial_{\nu_{\mathrm{ext}}}F
          =-\partial_t(F\circ\operatorname{logPolar})|_{t=b}.
  \]
  Here the physical radius cancels the \(e^{-b}\) in the
  radial-derivative chain rule. The negative sign is essential.
* \`ComplexFibreGeometricExteriorNormalLinear.lean\`: the actual
  original scaled exterior normal is a REAL-linear map on original
  globally smooth scalars.
* \`ComplexFibreGeometricExteriorDtNRealSubmodule.lean\`: the ACTUAL
  exterior boundary/normal relation is a real submodule of
  \(H\times H\). For two original harmonic representatives
  starting at distinct inner radii \(r_1,r_2\), their sum is
  harmonic outside \(\max(r_1,r_2)\). This proves additivity
  on the original geometry.
* \`ComplexFibreGeometricExteriorDtNSingleValued.lean\`: the
  relation has **zero vertical kernel** and is therefore
  SINGLE-VALUED in the smooth original harmonic exterior
  domain. This is not assumed.

The single-valuedness proof uses the old genuine Green nonnegativity,
the newly proved real graph linearity, and the old exact density of
its geometric real boundary domain in the original closed real Haar
boundary subspace \(H_{\mathbf R}\). If \((0,n)\) is in the
geometric relation and \((v,m)\) is another pair, the relation
contains \((v,m+t n)\) for all real \(t\).
Green positivity then gives
\[
  0\le \operatorname{Re}\langle v,m+t n\rangle
    = \operatorname{Re}\langle v,m\rangle
       +t\,\operatorname{Re}\langle v,n\rangle
       \qquad(t\in\mathbf R).
\]
Thus \(\operatorname{Re}\langle v,n\rangle=0\) on the dense REAL
boundary domain. Continuity gives the same equality for
all \(v\in H_{\mathbf R}\). The independently proved reality
of the normal implies \(n\in H_{\mathbf R}\); hence taking \(v=n\)
gives \(\|n\|^2=0\) and \(n=0\). This avoids a new
maximum-principle assumption or a false pointwise inference from
a global energy equality.

### Exact partial-operator target

* \`ComplexFibreGeometricExteriorDtNOperator.lean\` uses
  Mathlib \`Submodule.toLinearPMap\` to turn the SINGLE-VALUED
  original geometric real relation into a partial real-linear
  operator on ambient complex Haar \(H\). Its graph is exactly
  the original geometric relation. Its domain is dense only
  in \(H_{\mathbf R}\), not in all complex \(H\); its outputs
  retain the original zero-mode conservation and positivity.
* \`ComplexFibreGeometricExteriorDtNRealOperator.lean\`
  restricts BOTH coordinates along the proved real Haar
  inclusions, yielding the correctly typed partial real
  operator
  \[
     \Lambda_{\mathrm{ext},\mathbf R}:
       \operatorname{Dom}\Lambda
       \subset H_{\mathbf R}\longrightarrow H_{\mathbf R}
  \]
  with **dense domain in \(H_{\mathbf R}\)**, and with a graph
  equal to the original geometric relation restricted to
  real Haar boundary values and normals.
* \`ComplexFibreGeometricExteriorDtNMonotone.lean\` transports
  the genuine original compact-exterior Green identity
  \[
     (2\pi)\,\operatorname{Re}\langle v,\Lambda v\rangle
          = 4\, E_{\bar\partial,\mathrm{ext}}(F)
  \]
  to the partial real operator's graph. Real graph linearity
  also gives
  \[
      \operatorname{Re}\langle v-w,
             \Lambda v-\Lambda w\rangle\ge0
  \]
  for all \(v,w\) in its genuine domain.

### Critical next mathematical gap: symmetry is NOT implied by positivity

An arbitrary densely defined positive REAL linear relation
may have a skew-symmetric component. Therefore the proofs above
do NOT yet establish symmetry or self-adjointness of
\(\Lambda_{\mathrm{ext},\mathbf R}\). It would be a false inference
to deduce
\(\langle v,\Lambda w\rangle=\langle\Lambda v,w\rangle\)
merely from the quadratic Green positivity or monotonicity.

The next strict critical path should reuse existing genuine
\`WentworthBilinearDiskTrace.lean\` /
\`WentworthBilinearDiskGreen.lean\`, and the independent
\`complexFibreSmoothScalarLaplacian_green_integral\`
global MIXED scalar Green identity:

1. Prove a **mixed compact-chart Green localization** for two
   original globally smooth REAL scalars \(F,G\) whose
   original Laplacians vanish on the same compact exterior.
   This must identify the original mixed area terms with
   the actual Euclidean coordinate disk integrals and
   preserve the negative quarter-Wirtinger factor.
2. Apply original global mixed Green self-adjointness to cancel
   the skew part of the disk bulk Laplacian integrals.
   Use the existing bilinear disk trace Green identity to
   derive symmetry of the true radius-scaled EXTERIOR
   mixed normal pairing.
3. Deduce that the original densely defined REAL geometric
   DtN is symmetric and positive on its true real Hilbert
   domain. Only THEN investigate graph closure,
   a Friedrichs realization if needed, and comparison with
   the relevant Wentworth model. Do **not** identify the
   compact-exterior DtN with the universal Fourier \(|n|\)
   multiplier without an independently proved smoothing/
   pseudodifferential remainder comparison.
4. Preserve the complexification and determinant normalization
   as separate, later gates toward Wentworth Proposition 3.5
   and Corollary 3.6.

### Verification honesty

The sources and \`#print axioms\` consumers above were published to
\`codex/wentworth-branch\`. Several static tactic/API corrections
have also been committed. There has been **no pinned Lean kernel
build or executed recursive axiom audit in this runtime**. The
claims in this section therefore describe mathematically valid
arguments and their authored Lean proof sources, not
kernel-certified formal theorems. The original global mixed Green
dependency also retains its existing chart-test publication
hold; this sweep does not silently remove it.


## 2026-10-11: genuine MIXED exterior Green and geometric real DtN symmetry

This iteration targets the previously explicit gap: **positivity alone
does not imply symmetry** of the original geometric exterior
Dirichlet-to-Neumann operator. We derive an actual two-field
compact-exterior reciprocity instead; no abstract operator symmetry,
Green formula, or maximum principle is supplied to the producer.

### The new geometric proof chain

1. \`ComplexFibreMixedCompactGreen.lean\` generalizes the previous
   diagonal compact-chart localization to **independent** original
   smooth scalars \(f,g\), with only the original Laplacian of
   \(g\) zero outside the original geometric disk. It proves
   \[
     \langle \bar\partial f,\bar\partial g\rangle_{\mathrm{global}}
       =-\frac14\int_{B_b}
                \overline{f(z)}\,\Delta_{\mathrm{Euc}}g(z)
                \,dx\,dy .
   \]
   The factor \(-1/4\) comes from the actual original scalar
   Laplacian \(L=-(4A)^{-1}\Delta_{\mathrm{Euc}}\) and the
   independently constructed genuine chart density \(A\).
   The same module derives equality of the REAL parts of the
   two global mixed form pairings from their genuine Hermitian
   Hilbert-space inner product, not diagonal polarization.
2. \`ComplexFibreMixedRealDiskGreen.lean\` proves the original
   mixed Cartesian disk conversion by applying the independently
   constructed compact-chart extension germ to the FIRST scalar
   and the separately proved coordinate-Laplacian comparison to
   the SECOND scalar.
3. \`ComplexFibreMixedRealDiskSymmetry.lean\` applies the mixed
   Green localization in both orders. For original REAL
   scalars harmonic on the same exterior it proves
   \[
     \int_{B_b}u_f\,\Delta u_g
       =\int_{B_b}u_g\,\Delta u_f.
   \]
   This step genuinely uses the global mixed Green identity;
   the self-pairing identity alone would not be enough.
4. \`ComplexFibreRealExteriorMixedFluxSymmetry.lean\` invokes
   the existing actual
   \`WentworthBilinearDiskGreen.roundDisk_bilinear_green\`.
   The mixed energy density
   \(\nabla u_f\cdot\nabla u_g\) is symmetric pointwise;
   the preceding theorem makes the two mixed Laplacian
   integrals equal. Thus the ORIGINAL mixed boundary fluxes
   agree even though the disk fields are NOT assumed
   harmonic on the disk interior.
5. \`ComplexFibreGeometricExteriorMixedNormalSymmetry.lean\`
   uses the existing exact complex Haar-\(L^2\)
   \`roundDiskTrace_mixed_inner\` identity to obtain the genuine
   radius-scaled EXTERIOR normal reciprocity
   \[
     \langle T_bf,e^b\partial_{\nu_{\rm ext}}g\rangle_H
       =\langle T_bg,e^b\partial_{\nu_{\rm ext}}f\rangle_H .
   \]
   Both sides retain the original negative exterior
   outward-normal sign. There is no \(|n|\) Fourier multiplier.
6. \`ComplexFibreGeometricExteriorDtNRelationSymmetry.lean\`
   transports the two-field reciprocity to arbitrary pairs
   of the original geometric exterior DtN RELATION,
   allowing different harmonicity thresholds \(r_1,r_2<b\).
   It also proves that the original smooth real boundary trace
   is invariant under the actual smooth real projection.
7. \`ComplexFibreGeometricExteriorDtNSymmetry.lean\`
   applies that relation theorem to the proved graph equality
   of the original densely defined real DtN partial operator:
   \[
     \boxed{
       \langle v,\Lambda_{\rm ext,\mathbb R}w\rangle_H
       =\langle w,\Lambda_{\rm ext,\mathbb R}v\rangle_H,
       \quad v,w\in\operatorname{Dom}\Lambda_{\rm ext,\mathbb R}.
     }
   \]
   The equality is stated in the original complex probability-Haar
   inner product, stronger than the equality of real parts needed
   for the underlying real Hilbert pairing. Both value and normal
   were separately proved real-valued.

Each producer has a corresponding
\`#print axioms\` consumer committed on the Wentworth branch.

### Precise status and remaining operator-theoretic gates

The original geometric real exterior DtN now has a **source-level**
proof chain for: true real-linearity of the relation, single-valuedness,
correctly typed REAL Hilbert partial operator, dense REAL domain,
normal zero-mode conservation, positivity, monotonicity, genuine
mixed Green reciprocity, and **symmetry**.

**Symmetric is not self-adjoint.** The current source does NOT
prove that its partially defined graph is closed, that its
adjoint has the same domain, that the operator admits the required
canonical self-adjoint realization, or that any
\((\Lambda+\lambda)^{-1}\) exists. None of these conclusions
follows from positivity and symmetry alone.

For the next iteration, follow these strict gates:

* Check the pinned Lean kernel and explicit recursive axiom
  provenance on this entire producer chain; the original global
  mixed Green consumer still inherits the existing
  chart-test-decomposition publication hold. Do not report
  a formally certified DtN symmetry theorem until this succeeds.
* Investigate the genuine symmetric graph's closability
  and establish the appropriate nonnegative self-adjoint
  realization (for example by deriving the necessary closed
  quadratic form and its density from the original exterior
  harmonic energy, not by postulating an extension).
* Distinguish the compact-exterior operator from the universal
  flat-disk/annulus Fourier \(|n|\) multiplier. Wentworth
  Proposition 3.5 still needs its actual geometric
  trace/Poisson/DtN comparison; if a smoothing remainder
  is claimed, prove it instead of assuming it.
* Only after that continue to the universal \(1/2\) of
  Corollary 3.6, the determinant gluing/limits, and the
  bosonization coefficient.

**Certification:** Files were published and source presence
checked. No Lean/lake compile or recursive kernel axiom audit
was available in this runtime. These are authored, unverified
Lean proof attempts, not accepted theorems.


## 2026-10-11 forward iteration: closed real geometric DtN and shift coercivity

The preceding sweep proved mixed Green symmetry for the original
geometric REAL exterior Dirichlet-to-Neumann operator. This
iteration develops its genuine unbounded Hilbert-operator
consequences. It does NOT claim a self-adjoint realization or
a resolvent that has not been geometrically constructed.

### New original-operator source producers

1. \`ComplexFibreGeometricExteriorDtNClosable.lean\`:
   imports the actual Mathlib \`LinearPMap\` adjoint and
   closed-operator API. The earlier REAL geometric mixed Green
   symmetry is converted to Mathlib
   \`T.IsFormalAdjoint T\` on the actual real-valued Haar-L²
   closed subspace, with the real inner product derived
   from \(\operatorname{Re}\langle-,-\rangle_{L^2(\mathbf C)}\).
   The earlier original harmonic-exterior trace-density theorem
   supplies a DENSE real domain. Thus
   \[
      T\subseteq T^*.
   \]
   Mathlib proves that the adjoint of a densely defined
   Hilbert operator has a closed graph, yielding the actual
   \`T.IsClosable\` result and the minimal canonical graph
   closure \(T^{\rm cl}\) with
   \`T^{cl}.IsClosed\` and \(T\subseteq T^{cl}\).
   There is no independent PDE operator supplied.

2. \`ComplexFibreGeometricExteriorDtNClosedPositive.lean\`:
   proves the original compact Green nonnegativity extends to
   the smallest graph closure, by closedness of the set
   \[
      \{(v,n)\in H_{\mathbf R}^2:
             0\le\operatorname{Re}\langle v,n\rangle\}.
   \]
   It also proves \(T^{cl}\) has a DENSE real domain, since
   it extends the original densely defined geometric operator.
   The new conclusion is not self-adjointness.

3. \`ComplexFibreGeometricExteriorDtNClosedSymmetric.lean\`:
   extends the independently derived MIXED original Green
   symmetry to the closed graph, using Mathlib's
   \`DenseRange.induction_on₂\` and the actual inclusion of
   the original graph in its topological closure. This is a
   genuinely bilinear closed-property argument on PAIRS of
   graph elements, rather than an inference from positivity.
   In particular \(T^{cl}\) is a densely defined CLOSED
   nonnegative SYMMETRIC real partial operator.

4. \`ComplexFibreGeometricExteriorDtNShiftCoercive.lean\`:
   uses the genuine positive closed graph and the real Hilbert
   norm expansion to prove the sharp inequality
   \[
        \boxed{\;
          \|u+T^{cl}u\|_{H_{\mathbf R}}
              \ge \|u\|_{H_{\mathbf R}},
          \qquad u\in\operatorname{Dom}(T^{cl}).
        \;}
   \]
   Consequently the identity shift has TRIVIAL kernel and
   its inverse is a norm contraction on the shift's existing
   range. There is still NO theorem that the shift's range
   is all of \(H_{\mathbf R}\).

Each module has an accompanying \`#print axioms\` audit consumer.
The new consumers have been authored but not executed in this
environment. Existing global Green / chart-test-decomposition
publication holds are unchanged.

### The next genuinely mathematical gate

A CLOSED, densely defined, nonnegative, SYMMETRIC Hilbert
operator is not necessarily self-adjoint. The remaining
resolvent condition is the NONCIRCULAR geometric range theorem

\[
  \boxed{\quad
  \operatorname{Ran}\bigl(I+T^{cl}\bigr)
     =H_{\mathbf R}.
  \quad}
\]

The coercivity bound alone gives injectivity and stability of
a prospective inverse but **not surjectivity**. Do not
deduce self-adjointness or an actual Wentworth resolvent from it.

The next forward sweep should examine the ALREADY constructed
original exterior Dirichlet minimizer, its exact real
boundary-trace and smooth-cutoff locality maps, and the
closed positive form completion. It must prove that each real
boundary datum can be represented as
\(u+T^{cl}u\) by an actual geometric variational solution,
or separately construct the justified Friedrichs realization
from a proved closed quadratic form. The latter operator
must not silently be identified with \(T^{cl}\) without a
range/core theorem.

Only after an appropriate geometric self-adjoint realization
is obtained should the forward proof address the global
compact-exterior DtN versus local Fourier model comparison,
Wentworth Proposition 3.5, Corollary 3.6, determinant limits
and the bosonization coefficient.

### Certification

All new Lean files are present on the named GitHub branch and
have explicit proof terms and audit consumers. No Lean/lake
kernel build or recursive axiom audit has run in this
environment. All statements above are SOURCE-LEVEL theorem
declarations, **not kernel-certified Lean theorems**.
