# Open-base repair inside the original adelic–Dolbeault theory

Date: 31 October 2026.

**Status:** paper-level construction and proofs, with reproducible regressions. No new Lean declaration, fresh Lean build, general six-functor theorem, or arithmetic Parshin inequality is claimed. No claim of literature novelty is made. The construction uses the existing integral-to-Dolbeault compact polarity, coefficient triangles, trace duality and theta functions. It does **not** use Artin–Verdier or Selmer cohomology.

**Base revision:** `codex/parshin-branch` at `9a430231330cb51d9a4a7bc336b2663b03aa1c7c`. Main inspected at `ebf5dd54181dd79c9b51484058c8e41057255f02`. Claude's relevant audit remains `ab896c908a21036cd07c627bcba347703ca58b04`. This publication adds a note and tests, without changing prior notes or Lean sources.

## 0. Result and correction

The preceding discussion found the non-Hausdorff quotient R/Z[1/p] after naively substituting S-integers into the proper arithmetic surface's real-torus normal form. That was a **wrong topological specialization**, not a failure of compact support, Mayer–Vietoris, or arithmetic Leray.

The correction is to retain the p-adic factor:

$$
\boxed{(\mathbf R\oplus\mathbf Q_p)/\mathbf Z[1/p]
\simeq(\mathbf R\oplus\mathbf Z_p)/\mathbf Z.}
$$

The diagonal subgroup is discrete and cocompact. The quotient is a compact Hausdorff solenoid, not a real torus.

More importantly, this repair comes from the ORIGINAL construction:

$$
\boxed{\mathcal C_\Sigma(P)
\simeq R\!\varprojlim_n\mathcal C(\mathfrak a^n P)
\simeq\operatorname{Fib}\!\left(\mathcal C(P)\to\widehat P_\Sigma\right),}
$$

where a has support Sigma and the last term is the completed coherent boundary. Thus a single vertical twist is not the open object, but the **compatible inverse system of all those twists does construct its completion-relative compact polarity**. Replacing D by 2D leaves this limit unchanged because the systems are cofinal.

There is a second, distinct issue. The unchanged archimedean Gaussian on the resulting solenoid is not trace class. Its characters are S-integers in a dual lattice, and the Gaussian trace diverges. Finite-place cutoffs recover the project's original finite-lattice theta values. Their exact divergence and finite part are computed below.

**Architectural conclusion:** use a compact S-adic cohomological object together with its local-lattice/test-function filtration. Do not feed its full localized character group to a Euclidean theta routine. Topology and the finite-level numerical theory are repaired here; an intrinsic finite scalar for the bare open object and a Parshin bound are not asserted.

## 1. Source basis and scope

### Repository facts used

The consolidated `zhou_arithmetic_cohomology.tex`, C.05–C.10, constructs

$$
\mathcal C(P)=\operatorname{Fib}(P\to D_\infty),
$$

where P is a bounded finite-projective O_K-complex and D_infinity is its specified Dolbeault realization. Harmonic reduction identifies D_infinity with P_infinity. For an arithmetic surface and line bundle the coherent complex has amplitude [0,1]. If A=H0(P), T=H1(P)_tors and F=H1(P)/T, then

$$
H^0\mathcal C(P)=0,\quad
0\to A_\infty/A\to H^1\mathcal C(P)\to T\to0,\quad
H^2\mathcal C(P)=F_\infty/F.
$$

The original discrete coherent polarity remains separate. T.04–T.06 define the associated-graded theta triple, not a Gaussian mass on an arbitrary nonsplit extension. C.10 gives compact–discrete duality with the trace/codifferent coefficient. The finite coefficient triangles and the existing geometric realization inputs are retained with their stated hypotheses.

Iteration 67, archived as `arithmetic_cohomology_iterated_heat_v67(2).tex`, supplies the push-forward-first two-term perfect complex and base-adelic double-complex strategy. It explicitly warns against identifying the middle group's Gaussian with the sum of two independently metrized edge values. The current consolidated manuscript, rather than every historical variant of iteration 67, fixes the polarity used here.

The 29 October adelic note, Section 4, already retains finite local factors before descending to the proper torus model. The new construction below is a specialization/extension of that method, not a replacement framework.

### New work in this note

Sections 3–10 are explicit mathematical deductions or constructions written out here. Their topological and numerical claims are not represented as existing Lean endpoints. The word “supported” below means **completion-relative compact polarity for an open arithmetic base**. Its concrete comparison, duality and cofinality properties are proved. No equality with Betti cohomology, no constant-coefficient de Rham realization and no full six-functor characterization are silently added.

## 2. Fix the geometric input and notation

Let R=O_K, d=[K:Q], let Sigma be a finite set of finite primes, and put

$$
\mathfrak a=\prod_{v\in\Sigma}\mathfrak p_v,\quad
R_\Sigma=O_K[\Sigma^{-1}],\quad
S^\circ=\operatorname{Spec}R_\Sigma,\quad U=X\times_S S^\circ.
$$

The notation R_Sigma does not assume that a is principal. For a finite projective R-module M, inside its common rational space set

$$
M_\Sigma=M\otimes_RR_\Sigma=\bigcup_{n\ge0}\mathfrak a^{-n}M,
$$

$$
\widehat M_\Sigma=\prod_{v\in\Sigma}(M\otimes_R O_{K_v}),\qquad
M_{\Sigma,\mathrm{loc}}=\prod_{v\in\Sigma}(M\otimes_RK_v),\qquad
M_\infty=M\otimes_\mathbf Z\mathbf R.
$$

Use the usual compact p-adic topology on the completed lattice, the field topology on the local vector space, the original metric topology at infinity, and the discrete topology on M_Sigma. The empty set Sigma recovers the original compact polarity.

For P=R Gamma(X,L), apply these operations termwise to a fixed finite-projective model. All archimedean metrics remain the geometric harmonic metrics of the source. Vertical twists use their natural identification at infinity; there is no free rescaling to force an inequality.

## 3. The arithmetic square that repairs the topology

### Proposition 3.1 — principal parts and discrete cocompactness

There is a canonical exact sequence

$$
0\to M\to M_\Sigma\oplus\widehat M_\Sigma
\xrightarrow{(x,z)\mapsto x-z}M_{\Sigma,\mathrm{loc}}\to0. \tag{3.1}
$$

Consequently, the diagonal M_Sigma is a discrete cocompact subgroup of M_infinity plus M_Sigma,loc, and

$$
\boxed{G_\Sigma(M):=
(M_\infty\oplus M_{\Sigma,\mathrm{loc}})/M_\Sigma
\simeq(M_\infty\oplus\widehat M_\Sigma)/M.} \tag{3.2}
$$

**Proof.** The kernel in (3.1) is M: an S-integral vector integral at every place of Sigma is integral everywhere. For surjectivity, any finite collection of principal parts has denominators bounded by a power of a. The canonical decomposition of the finite module a^(-n)M/M into its local primary parts, or the Chinese remainder theorem on fractional lattices, supplies a simultaneous representative in a^(-n)M. Thus

$$M_\Sigma/M\simeq M_{\Sigma,\mathrm{loc}}/\widehat M_\Sigma.$$

The map in (3.1) is open: varying the completed-lattice coordinate through an open subgroup gives an open subset of the local fields. To check discreteness of the diagonal, restrict its finite coordinates to the completed lattice. Its possible global vectors then lie in M; a sufficiently small real neighborhood meets M only at zero. To check compactness, first subtract an S-integral vector to place all finite coordinates in the completed lattice, then subtract an integral vector to place the real coordinate in a compact fundamental parallelepiped for M. That parallelepiped times the completed lattice maps onto the quotient. Inclusion of the integral model induces (3.2), a continuous bijection between compact Hausdorff groups. QED.

There is a strict exact sequence

$$
\boxed{0\to\widehat M_\Sigma\to G_\Sigma(M)
\to M_\infty/M\to0.} \tag{3.3}
$$

For Q and one prime this is 0 -> Z_p -> G_p -> R/Z -> 0. The missing p-adic coordinates are therefore not a negligible correction: they are exactly the profinite kernel. This is additive adelic/Pontryagin theory, not arithmetic etale duality.

## 4. A concrete open-base complex and its localization triangle

### Definition 4.1 — the native S-adic extension

With the original archimedean comparison fixed, define

$$
\boxed{\mathcal C_\Sigma(P)=
\operatorname{Fib}\!\left(P_\Sigma\to
D_\infty\oplus P_{\Sigma,\mathrm{loc}}\right).} \tag{4.1}
$$

After harmonic reduction this is a complex of discrete and locally compact groups. Before reduction it retains the same Dolbeault/current component as the original construction. It is NOT Fib(P_Sigma -> D_infinity), which produces the non-Hausdorff quotient in the naive calculation.

For P=[P0 -> P1], one explicit sign convention, compatible with C.05, is

$$
C^0=P^0_\Sigma,\quad
C^1=P^1_\Sigma\oplus D^0_\infty\oplus P^0_{\Sigma,\mathrm{loc}},\quad
C^2=D^1_\infty\oplus P^1_{\Sigma,\mathrm{loc}},
$$

$$
\delta^0(a)=(d_Pa,-u^0a,-a_v),\qquad
\delta^1(c,\alpha,z)=(u^1c+\bar\partial\alpha,c_v+d_Pz).
$$

Both components of delta1 delta0 vanish by the original chain-map identity. No new analytic differential is introduced.

### Proposition 4.2 — equivalent integral model and exact triangle

There are natural comparisons

$$
\boxed{\mathcal C_\Sigma(P)\simeq
\operatorname{Fib}(P\to D_\infty\oplus\widehat P_\Sigma)
\simeq\operatorname{Fib}(\mathcal C(P)\to\widehat P_\Sigma).} \tag{4.2}
$$

Thus

$$
\boxed{\mathcal C_\Sigma(P)\to\mathcal C(P)
\to\widehat P_\Sigma\to\mathcal C_\Sigma(P)[1].} \tag{4.3}
$$

**Proof.** Include the integral model into (4.1). Its quotient has the same two columns P_Sigma/P and P_Sigma,loc/P_hatSigma, identified termwise by Proposition 3.1; it is the total complex of an isomorphism and hence acyclic. The second comparison is the elementary iterated-fibre identity, with the harmless local-coordinate sign chosen consistently. Projection away from the completed component gives (4.3). These comparisons are natural in the original coefficient maps. QED.

This construction preserves the coefficient triangles already used in the project. It also kills a complex supported entirely on the removed primes: such a complex becomes acyclic over R_Sigma and over each K_v, and has zero archimedean realization. Consequently it is independent, up to the indicated comparison, of the chosen R-extension of its R_Sigma-perfect complex with fixed archimedean realization. It does not require a new proof that Mayer–Vietoris exists.

## 5. All vertical levels, not a single vertical twist

### Proposition 5.1 — completion of the original ideal-filtered construction

Let C_n=mathcal C(a^n P), using the canonical identification (a^n P)_infinity=P_infinity. The original coefficient triangle gives

$$
\mathcal C_n\to\mathcal C(P)\to
P\otimes_R^L R/\mathfrak a^n\to\mathcal C_n[1]. \tag{5.1}
$$

The inverse system uses the actual inclusions a^(n+1)P -> a^nP. Since P is termwise finite projective, the reductions are termwise surjective and

$$R\!\varprojlim_n(P\otimes_R^LR/\mathfrak a^n)=\widehat P_\Sigma.$$

Taking derived inverse limits in (5.1) therefore proves

$$
\boxed{R\!\varprojlim_n\mathcal C(\mathfrak a^nP)
\simeq\mathcal C_\Sigma(P).} \tag{5.2}
$$

Here the derived inverse limit is calculated on the finite cochain models as complexes of abelian groups; its cohomology is then given the compact inverse-limit topology, which agrees with the explicit S-adic model. We are not asserting that infinite products of unreduced Frechet cochains are locally compact. The compact cohomology towers are Mittag–Leffler: torus transition maps are onto; the Sigma-primary torsion transitions eventually have zero image; the remaining torsion transitions are isomorphisms. The Milnor lim1 terms therefore vanish in this setting.

For a projective module M this comparison is the concrete homeomorphism

$$
\boxed{G_\Sigma(M)\simeq\varprojlim_n M_\infty/\mathfrak a^nM.} \tag{5.3}
$$

To see the map, represent a point by (x,z) in M_infinity plus M_hatSigma. Choose z_n in M representing z modulo a^nM, and send it to x-z_n modulo a^nM. The answers are compatible and invariant under the diagonal M. Conversely a compatible family of torus points determines x modulo M and a compatible system of residues, hence z in the completion. This also proves the claimed topology because both groups are compact Hausdorff.

**Cofinality resolves the earlier D versus 2D objection at the LIMIT level.** The towers a^n and a^(2n) give the same group/complex. More generally any two effective base divisors supported on the same nonempty Sigma give cofinal powers. At an individual finite level, their theta data are different and must remain different. This is precisely why the original ideal-indexed system must not be replaced by one arbitrarily chosen twist.

No claim that one finite twist is Betti compact support is revived. The construction here is its explicit completion-relative limit within the existing coherent/compact-polarity theory.

## 6. Actual cohomology, torsion and duality

Let A=H0(P) be projective, B=H1(P), T=B_tors, and F=B/T. Write T_Sigma=T tensor R_Sigma: this REMOVES the primary parts at primes in Sigma, not those outside Sigma.

### Theorem 6.1 — open-base compact normal form

$$
\boxed{
H^0\mathcal C_\Sigma(P)=0,\qquad
0\to G_\Sigma(A)\to H^1\mathcal C_\Sigma(P)\to T_\Sigma\to0,\qquad
H^2\mathcal C_\Sigma(P)=G_\Sigma(F).
} \tag{6.1}
$$

**Proof.** In the long exact sequence of the fibre (4.1), H0(P_Sigma)=A_Sigma injects diagonally into A_infinity plus the local fields. Its cokernel is G_Sigma(A). The kernel of H1(P_Sigma) -> F_infinity plus the local fields is exactly T_Sigma; its cokernel is G_Sigma(F). This proves every displayed term. Proposition 3.1 and the finite torsion make these groups compact Hausdorff. The middle extension is canonical, but no canonical metrized splitting is claimed. QED.

This is also the two-column compact-polarity Leray calculation. For a finite module N the base fibre has H0=N_Sigma and H1=0; for a projective M it has H0=0 and H1=G_Sigma(M). Applying that base functor to P gives (6.1). This compact-polarity H0 convention is not silently replaced by the separate discrete section channel of iteration 67.

Let M_dagger=Hom_R(M,d_K^{-1}) denote the trace dual with its induced dual metric. Pontryagin duality for (5.3) gives

$$
\boxed{G_\Sigma(M)^\wedge
=\varinjlim_n(\mathfrak a^nM)^\dagger
=M^\dagger\otimes_RR_\Sigma.} \tag{6.2}
$$

All ideal actions on duals are the evaluation/trace-dual actions. The codifferent and all-embeddings norm convention remain those of C.01–C.02.

For P=R Gamma(X,L), use the original coefficient L_star=L^{-1} omega tensor f^*d_K^{-1}. Naturality of C.10, Pontryagin duality of compact inverse limits, and flat localization give

$$
\boxed{H^i\mathcal C_\Sigma(P)^\wedge
\simeq H^{2-i}(U,L^\star|_U).} \tag{6.3}
$$

This is a derived/cohomological extension of the original compact–discrete duality, proved here using its stated geometric inputs. It is NOT a degree-three arithmetic etale duality, and it does not import new coefficient systems.

### Specialization to the Hodge carrier

For the regular semistable, geometrically connected arithmetic surface and L0=f^*d_K^{-1}, write A=d_K^{-1}, F=H1(X,L0), and Lambda=H0(X,omega). The ranks are 1 and g and T=0. Then

$$H^1\mathcal C_\Sigma(L_0)=G_\Sigma(A),\qquad
H^2\mathcal C_\Sigma(L_0)=G_\Sigma(F),\qquad
H^2\mathcal C_\Sigma(L_0)^\wedge=\Lambda[\Sigma^{-1}].$$

The map to the original proper compact groups is surjective with PROFInite kernels A_hatSigma and F_hatSigma. At depth n those kernels reduce to A/a^nA and F/a^nF, of orders Q^n and Q^(ng), Q=N(a). The open object retains all depths simultaneously. The boundary in (4.3) is a completed coherent boundary, not only the reduced fibre D.

## 7. The precise numerical issue: compact does not mean finite heat trace

### Theorem 7.1 — the unchanged archimedean Gaussian diverges on the open object

Assume Sigma is nonempty and M has R-rank r>0. Let N=d*r. On G_Sigma(M), the characters are the discrete group M_dagger[1/a]. Retaining only the existing archimedean quadratic energy gives the positive heat multiplier

$$e^{-\pi t\|\eta_\infty\|^2},\qquad \eta\in M^\dagger[1/\mathfrak a].$$

For every t>0, its trace is infinite:

$$
\boxed{\sum_{\eta\in M^\dagger[1/\mathfrak a]}
 e^{-\pi t\|\eta_\infty\|^2}=+\infty.} \tag{7.1}
$$

**Proof with the exact cutoff growth.** At finite depth n the characters form the full Euclidean lattice (a^nM)_dagger. Define

$$Z_n(M,t)=\Theta_{(\mathfrak a^nM)^\dagger}(t).$$

Ordinary Poisson, already proved in the repository, gives the exact identity

$$
\boxed{Z_n(M,t)=Q^{nr}\operatorname{covol}(M)\,t^{-N/2}
\Theta_{\mathfrak a^nM}(t^{-1}).} \tag{7.2}
$$

The lattices a^nM are decreasing subsets of M with intersection zero. Dominated convergence in the summable Gaussian on M gives Theta_(a^nM)(t^-1) -> 1. Hence

$$
\boxed{\log Z_n(M,t)=nr\log Q+\log\operatorname{covol}(M)
-\frac N2\log t+o(1).} \tag{7.3}
$$

The character lattices increase to M_dagger[1/a], so monotone convergence and Q>1 prove (7.1). QED.

This is the arithmetic-base harmonic/zero-mode trace. The fibrewise positive Dolbeault spectrum and its Quillen determinant have not changed. Their existence does not make this additional infinite character sum trace class.

For Q, M=Z and Sigma={p}, this is especially transparent:

$$Z_n(1)=\sum_{k\in\mathbf Z}e^{-\pi k^2/p^{2n}}
=p^n\sum_{k\in\mathbf Z}e^{-\pi p^{2n}k^2}\sim p^n.$$

The solenoid has a legitimate strongly continuous positive Fourier heat semigroup, but its unchanged archimedean generator has infinitely many low-energy characters. It has no finite heat trace at positive time. This is not an assertion that all possible S-adic heat operators must diverge.

## 8. The numerical repair: retain local tests and finite levels

The existing theta definitions accept a full Euclidean lattice. The localized character group is not such a lattice in its archimedean vector space. The corrected numerical object must retain finite-place test data rather than erase it.

### 8.1 Schwartz–Bruhat observable

For compact-open O_v-lattices B_v in M tensor K_v, put

$$
\Theta_\Sigma(M;t,(B_v))=
\sum_{x\in M_\Sigma}
\left(\prod_{v\in\Sigma}{\bf1}_{B_v}(x_v)\right)
 e^{-\pi t\|x_\infty\|^2}. \tag{8.1}
$$

The selected global module M_B=M_Sigma intersect product B_v is a full R-lattice: it lies between a^mM and a^(-m)M for sufficiently large m. Thus (8.1) is exactly the original theta function of M_B and is finite. Outside Sigma the original integrality is already imposed by M_Sigma. Every factor is evaluated on the SAME global vector.

Taking B_v=a^n M_v recovers Theta_(a^nM). Applying the construction to the trace dual with B_v=a^(-n)M_dagger,v recovers Z_n. Standard local Fourier transforms exchange compact-open lattice indicators with scaled indicators of their annihilators. Equivalently, all identities here can be proved with the repository's finite-lattice Poisson theorem and index formulas; no new Gaussian invariant is necessary.

### 8.2 Spectral meaning of the cutoff

The compact subgroup a^n M_hatSigma of G_Sigma(M) has quotient M_infinity/a^nM. Averaging over this subgroup with normalized Haar measure is an orthogonal projection Pi_n on L2(G_Sigma(M)). Its image is the functions on that quotient torus. It is generally infinite-dimensional, not a finite-rank projection. The trace of heat composed with Pi_n is finite and equals Z_n(M,t).

These are explicit local averaging cutoffs, compatible with the inverse system. They explain precisely which numerical data the ideal-filtered architecture was retaining.

### 8.3 Why simply taking a finite part is not the entire answer

From (7.3),

$$\lim_n(\log Z_n-nr\log Q)
=\log\operatorname{covol}(M)-\frac N2\log t.$$

This expression retains the original determinant/height information. It does not create a boundary-only bound. It also depends on the marked cutoff origin: replacing M by a^kM leaves M_Sigma and G_Sigma unchanged but shifts this finite part by kr log Q. For a fixed arithmetic surface the integral model is supplied and may legitimately fix the origin; it must not be forgotten when claiming an invariant of the bare open object.

**Torsion gives a second noncommutation test.** Take P=[Z --p--> Z] and Sigma={p}. At every finite depth, H1 of C(p^nP) is Z/p and its transition map is zero. The inverse-limit open complex is acyclic, since p is invertible. Nevertheless every finite-level middle torsion contribution is log p. Taking an unqualified limit of scalar theta channels is therefore not the same as applying a scalar invariant to the completed object, even before considering real metrics.

The output to preserve is the compact object PLUS its cutoff/test-function family and transition maps. A chosen regularized scalar must subsequently prove the desired invariance, duality and exactness properties. No such scalar is installed here by definition of the desired answer.

## 9. Exact Euler bookkeeping after the repair

This section uses only the ORIGINAL finite-level associated-graded triple. It does not assign a finite theta triple to the divergent raw open heat trace.

Let rho=rank_R A-rank_R F=chi_K(P). Keep the finite torsion contribution as in T.04. Tensoring by the invertible ideal a^n preserves its cardinality, although the transition maps on Sigma-primary torsion may become zero. The covolume identities give

$$
\boxed{\chi_\theta(\mathfrak a^nP)
=\chi_\theta(P)-\rho n\log Q.} \tag{9.1}
$$

For the standard trace-metrized R in degree zero, lattice RR gives

$$\chi_{\theta,\mathrm{base}}(\mathfrak a^nR)
=-n\log Q-\tfrac12\log|D_K|.$$

Consequently T.06 yields the exact decomposition

$$
\boxed{\chi_\theta(\mathfrak a^nP)
=\rho\,\chi_{\theta,\mathrm{base}}(\mathfrak a^nR)
+\widehat{\deg}\lambda_{L^2}(P).} \tag{9.2}
$$

The boundary-depth slope factorizes exactly. The remaining constant is the ORIGINAL determinant degree, not an independently controlled topological constant. Adding the Quillen refinement adds its separately specified analytic torsion as in R.02; it does not license moving that term into a nonnegative channel without proof.

For L0, rho=1-g, so (9.1) is

$$\chi_\theta(L_0(-nD))=\chi_\theta(L_0)+(g-1)n\sum_{v\in\Sigma}\log Nv.$$

This recovers the previous finite-boundary computation and places it in the correct inverse system. It neither changes finite-node thickness into reduced support nor proves Parshin's Betti Euler product formula for a different coefficient realization.

## 10. What has been repaired, and where Step 1 now stands

| Question | Result of this note |
| --- | --- |
| Does R/Z[1/p] show that the native theory breaks? | No. It shows that the p-adic factors were omitted. The corrected quotient is compact Hausdorff. |
| Is the finite divisor D the open-support object? | Not by itself. The compatible derived inverse limit over its powers is the completion-relative compact object constructed here. |
| Is this just a new unconnected definition? | No. It is explicitly compared both to the localized S-adic complex and to the inverse system of the existing coefficient cones. |
| Does duality survive? | Yes, at the stated geometric-input level: characters give the localized coherent dual on U. |
| Are the top groups computable? | Yes: G_Sigma(A), localized finite torsion, and G_Sigma(F), with the exact completed-boundary triangle. |
| Can the old finite-lattice heat trace be applied with no cutoff? | No: equation (7.1) proves divergence for any nonempty Sigma and positive rank. |
| Can theta computations still be made? | Yes, with specified compact-open tests/finite depths; they are the old finite-lattice theta functions and obey exact Poisson/index formulas. |
| Does this prove Parshin Step 1? | No. It repairs the open-base construction and identifies its actual numerical-limit issue, rather than replacing it by etale cohomology or a guessed finite scalar. |

The specific failed intermediate operation is now demonstrated, not guessed:

$$
\text{complete the existing compact cohomology over all boundary depths}
\quad\not\Rightarrow\quad
\text{the uncut archimedean theta trace stays finite}.
$$

The basic cohomological architecture survives; its proper finite-lattice numerical realization cannot be extended to this open object by an unqualified limit. The intended full Parshin transfer still requires the correct Hodge/absolute coefficient comparison and an independently controlled numerical expression. This note does not assert that the completion-relative coherent object is the whole Betti-like object in Parshin's proof.

## 11. Concrete integration rather than another infrastructure rebuild

Retain the existing coefficient maps and Dolbeault/current comparison. For an open base, expose the following data:

1. The localized perfect complex P_Sigma and its original archimedean realization.
2. The finite field factors at Sigma, or equivalently the integral completion model and its comparison with P_Sigma.
3. The canonical tower C(a^nP) and its transition maps, with the completed relative triangle (4.3).
4. A marked local-lattice/Schwartz–Bruhat test system for any theta evaluation; finite levels use the existing Gaussian, dual-lattice and theta-row APIs.

These are additions at the proper-to-open interface. No new general MV proof, theta definition, etale coefficient system, or separate p-adic Hodge foundation is proposed.

The next analytic claim must state WHICH cutoff/test family is supplied by the intended geometric coefficient complex, and prove its comparison/regularization and boundary estimate. Merely subtracting nr log Q produces the determinant in (7.3); it is not an independent ambient upper bound. Alternatively, adding a nonarchimedean energy can make a different trace finite, but its geometry, normalization and compatibility would have to be proved. This note does not select such an energy arbitrarily.

A first formal implementation can prove the finite-projective principal-parts square, the comparison of the two S-adic cone models, the inverse-torus-limit description, and the exact finite-level trace identity. The inverse limit belongs to the compact/pro-complex layer; the existing finite theta APIs stay at the test-function layer. Existing source declarations are not renamed as though these consumers were already kernel-checked.

## 12. Checks and evidence

The accompanying script runs 1,241 deterministic cases:

- 432 exact principal-parts/CRT checks;
- 240 exact finite-level solenoid-transition checks;
- 200 exact torsion-localization checks;
- 108 independent direct-series Poisson checks;
- 108 finite-part identity checks;
- 108 dual-cutoff complement checks;
- 45 theta Euler-slope checks.

The numerical calculations use 70 decimal digits and an explicit truncation-tail bound. The observed maximum relative residual was 5.8861914e-71 and the maximum direct-series tail bound was 1.6326449e-73. Floating-point arithmetic is not interval certification. These tests corroborate the written arguments; they do not prove the general number-field, topological or derived statements.

Files: [script](open_base_research/open_base_checks.py), [verification summary](open_base_research/verification_summary.json).

## 13. Source ledger

**Project-native sources, read for this note:**

- [Consolidated manuscript](../../zhou_arithmetic_cohomology.tex), C.05–C.10, T.01–T.06 and R.02: proper compact polarity, trace-dual partner, associated-graded theta values, Euler/Quillen ledger.
- [Compact normal form](../../RequestProject/Lattice/CompactCohomology.lean), [compact duality](../../RequestProject/Lattice/CompactDuality.lean), [theta rows](../../RequestProject/Lattice/ThetaRows.lean), [Gaussian Poisson](../../RequestProject/Lattice/Gaussian.lean): implementation donors, not a fresh build receipt.
- Historical Library source `arithmetic_cohomology_iterated_heat_v67(2).tex`, lines 145–294: independently defined Rf_*L, fixed Dolbeault realization and two-column spectral sequence. This historical file was read, not newly uploaded or silently equated with every later definition.
- [29 October adelic note, Section 4](ADELIC_PARSHIN_CONSTRUCTION_AND_SKELETAL_BOUND_2026-10-29.md): diagonal global theta and finite adelic factors. Only this native construction is consumed here, not that note's proposed Artin–Verdier route.
- [31 October vertical-localization note](DOLBEAULT_VERTICAL_LOCALIZATION_AND_SHARP_THETA_REDUCTION_2026-10-31.md): coefficient triangles and finite-index theta complement.
- [Claude's audit](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/ab896c908a21036cd07c627bcba347703ca58b04/docs/Parshin/NOTE_2026-10-31_AUDIT_OF_PRICE_AND_VERTICAL_LOCALIZATION_NOTES.md): a single coefficient twist is not Parshin's Betti localization. The present limit construction does not assert otherwise.

**External background, used only for standard additive adelic context:**

- K. Kedlaya, *Notes on class field theory*, Section 6.1, [Adeles](https://kskedlaya.org/cft/sec_adeles.html): restricted products, integral lattices, S-adeles and approximation.
- E. Belk, MIT seminar notes, [Adeles and approximation](https://math.mit.edu/~rud/592-siegel/talk4.html), 27 February 2019: discrete cocompact diagonal embedding and additive approximation.

The exact S-module comparison, cochain limit, numerical divergence, cutoff formulas and Euler decomposition are supplied by the proofs above. No external source is represented as proving the project's complete open arithmetic Hodge theory or its desired inequality.

**Bottom line:** the open-base topology can be repaired within the original infrastructure, by retaining finite completions and completing the original ideal tower. The exact next issue is the numerical trace/limit interface: the uncut Gaussian diverges, while finite cutoffs recover existing theta data and a model-dependent determinant finite part. This is an explicit architectural diagnosis and a concrete repair, not a new assertion that compact support or Mayer–Vietoris is absent.
