# A concrete native coefficient object and the exact endpoint test for Parshin Step 1

Date: 31 October 2026.

**Status:** research note with paper-level deductions from explicitly identified geometric inputs. No new Lean declaration, fresh Lean build, complete arithmetic Betti realization, or Parshin/BMY inequality is claimed. No claim of literature novelty is made.

**Repository snapshots inspected:** Parshin `856ae9f4bf9cd8e4bb40fc6efea48eede171c8b1`; main `ebf5dd54181dd79c9b51484058c8e41057255f02`; Claude's relevant audit `ab896c908a21036cd07c627bcba347703ca58b04`. This note does not merge branches or rewrite the foundations.

## 0. Main result: an object, actual maps, and a failed inference

The preceding answer proposed an abstract absolute object and an auxiliary ell-adic realization. That was not yet a construction inside this project. The present note instead tests the concrete coefficient complex

\[
\boxed{\mathcal K_X=[\mathcal O_X\xrightarrow{d_R}\omega_{X/R}],\qquad
P_{\mathrm{dR}}=R\Gamma(X,\mathcal K_X).}
\]

Here R=O_K and the differential is R-linear, **not O_X-linear**. Cais supplies the canonical integral Hodge extension of its degree-one hypercohomology. The existing compact-cone and S-adic constructions can then be applied to its actual finite-projective R-realization.

The following conclusions are obtained below.

1. The relative integral object is concrete: its projective cohomology modules have ranks 1, 2g, 1, and its middle module H fits into the saturated geometric Hodge sequence
   \(0\to\Lambda\to H\to F\to0\), with \(\Lambda=H^0(X,\omega)\) and \(F=H^1(X,\mathcal O_X)\).
2. The native open-base compact polarity has **three nonzero possible degrees 1,2,3**, not the old line-bundle degrees 1,2. Its duality has total degree 3. This degree comes from relative de Rham degree 2 plus arithmetic-base degree 1; it has nothing to do with Artin–Verdier duality.
3. There is an actual filtered comparison to the old coherent complex and an isometric integral Hodge inclusion into the appropriate dual middle lattice. No arbitrary Hodge lift is assumed to obtain that particular comparison.
4. With the original Serre-compatible harmonic metrics, the full relative determinant cancels. Nevertheless the resulting numerical Euler formula does **not** bound the middle theta size. Over Q, with trace-normalized exterior rows, the four associated-graded numerical entries are exactly
   \[
   \boxed{(c,\ c+a,\ c+a,\ c),\quad c=h_\theta^0(\mathbf Z),\quad a=h_\theta^0(H).}
   \]
   Their Euler characteristic is zero for every value of a. This is an explicit endpoint failure, not a missing Mayer–Vietoris theorem.
5. The actual finite-level Hodge-extension defect tends to zero as the denominator cutoff increases. But the complementary term still retains the Hodge height. This separates a manageable connecting defect from the independent endpoint estimate that Parshin's first lemma needs.

Thus the task is not to invent a scalar or to label an unspecified complex “Betti.” There is now a definite candidate and a definite residual term to test. The native candidate supplies significant structure, but it has **not** been proved to have the independent base-coefficient estimate of a Betti local system.

## 1. What the sources say, and what this note adds

### Existing project sources

- `RequestProject/Lattice/ThetaRows.lean` defines the associated-graded triple from the two coherent rows A,F and finite torsion. Its `theta_euler` is a covolume identity. It does not state that every compact group has a finite theta trace.
- C.05–C.10 of `zhou_arithmetic_cohomology.tex` construct the integral-to-Dolbeault compact cone and its complementary coherent dual. Their metric convention makes analytic Serre duality an isometry; they explicitly distinguish the compact and discrete polarities.
- `OPEN_BASE_S_ADELIC_COMPLETION_AND_THETA_TRACE_2026-10-31.md` constructs the completion-relative open-base functor for a bounded projective R-complex, identifies it with the inverse system of the original ideal twists, and proves the uncut archimedean trace diverges on positive-rank localized character groups.
- The historical `arithmetic_cohomology_serre_parshin_v32.tex` lists an absolute polarized comparison as a **problem**, not a theorem. Its proposed degree convention is not automatically the degree convention of the full relative de Rham construction tested here. Other historical statements must likewise retain the corrections made in the consolidated manuscript.

### Published geometric donor

Cais [C], Proposition 5.1, constructs the map from relative differentials to the dualizing sheaf. His complex (5.1), Proposition 5.7 and Proposition 5.8 provide the integral Hodge sequence and cup-product duality over a DVR under cohomological-flatness hypotheses. Theorem 5.11 treats independence of admissible model and functoriality. We use the fixed regular semistable model case, not an unqualified integral comparison for every degeneration.

### Deductions in this note

The globalization over O_K, application of the native compact-cone functor, its four-row numerical bookkeeping, the Hodge-lattice comparison and its cutoff defect calculation are explained below. They are not claimed to be already implemented by a file whose current signature only accepts two coherent rows.

No Artin–Verdier, Selmer or Galois-cohomology construction is used in these deductions. An ell-adic realization can be a reference for a later comparison, but is not substituted for the project's cohomology here.

## 2. The classical target: what precisely has to be replicated?

Let f:Y -> B be the complex fibration, let S_bad be nonempty, set B°=B-S_bad and U=f^{-1}(B°), and put V=R^1f_*C over B°. Assume the fibres over B° are smooth proper connected curves of genus g. Write b=g(B), s=#S_bad, and

\[
 m=\dim H^0(B^\circ,V^\vee),\qquad 0\le m\le2g.
\]

A direct refinement of Parshin's Lemma 1, using the same ingredients, is

\[
\boxed{b_c^2(U)=1+2g(2b+s-2)+m.} \tag{2.1}
\]

**Derivation.** On the connected noncompact base, compactly supported degree-zero cohomology of a local system is zero. In total degree two the compact-support Leray page has only H_c^2(B°,C) and H_c^1(B°,V); the possible incoming d2 originates in H_c^0(B°,V)=0. Thus b_c^2(U)=1+dim H_c^1(B°,V). The local-system Euler formula is chi_c(B°,V)=2g(2-2b-s), while Poincare duality identifies dim H_c^2(B°,V) with m. Rearranging proves (2.1).

This derivation uses the usual alternating-sign convention for Euler characteristic. The scanned formulas on printed p.254 have typographical/parsing pitfalls; the dimensions above are independently checked by the spectral sequence. For a trivial family over A1, s=1, b=0 and m=2g, giving b_c^2=1, as Kunneth also gives.

Parshin's displayed bound on printed p.254 is the coarser 2g(2b+s)+3. His second method on printed p.255 then uses Hodge-boundary annihilation. We keep those two inputs separate.

**The exact endpoint property:** a global flat section is determined by its value at one fibre, so m<=2g. An arithmetic replacement must either reproduce an appropriate controlled invariant-section term, or prove a different estimate for its replacement. Euler multiplicativity alone does not do this.

## 3. A native integral coefficient complex, with no abstract placeholder

Let R=O_K and f:X -> Spec R be regular, projective and semistable with geometrically connected fibres of genus g. Let omega=omega_{X/R}. Assume the stated geometric and harmonic inputs of F.01.

The composite

\[
 d_R:\mathcal O_X\xrightarrow{d}\Omega^1_{X/R}
 \xrightarrow{c_{X/R}}\omega
\]

is an R-linear derivation. The map c is canonical and is an isomorphism on the smooth locus [C, Proposition 5.1]. Define K_X in degrees 0,1. It must be treated as an R-linear differential complex: applying an API which requires an O_X-linear differential would be a type error.

Let

\[
\Lambda=H^0(X,\omega),\qquad F=H^1(X,\mathcal O_X),\qquad
H=\mathbb H^1(X,\mathcal K_X).
\]

### Proposition 3.1 — the actual integral Hodge sequence

The complex P_dR is perfect over R, with cohomology in degrees 0,1,2, and

\[
\boxed{H^0(P_{\mathrm{dR}})=R,\quad
H^2(P_{\mathrm{dR}})=R,\quad
0\to\Lambda\xrightarrow{\iota}H\xrightarrow{\pi}F\to0.} \tag{3.1}
\]

All three displayed cohomology modules are projective; H has rank 2g and the endpoint modules in the exact sequence have rank g. The quotient F is torsion-free, so the Hodge submodule is saturated.

**Proof in the present global setting.** The two coherent rows have no cohomology above degree one. Their Hodge-to-de Rham spectral sequence is a 2-by-2 square. On the characteristic-zero generic fibre its d1 differentials vanish. Their targets H0(omega) and H1(omega) are torsion-free under the connected semistable/cohomological-flatness hypotheses and relative duality. Hence those differentials are already zero over R. The spectral sequence therefore gives (3.1). The rank-one trace identifies H1(omega) with R. Finiteness and projectivity of all the cohomology modules imply perfection over the Dedekind ring R. This is also obtained by applying [C, Proposition 5.7] at each finite localization and gluing the canonical maps. QED.

Cais's cup-product pairing makes H canonically R-linearly self-dual, with the filtration in (3.1) dual to itself. In particular F is identified with Lambda's R-linear dual by the original Serre trace. These are geometric maps, not isomorphisms guessed from equal ranks.

The algebraic sequence splits because F is projective. **No canonical integral splitting, or orthogonal integral splitting, follows.** The metrized extension remains meaningful.

### Harmonic metric

At infinity the actual de Rham comparison gives

\[
H_\sigma\simeq H^{1,0}(X_\sigma)\oplus H^{0,1}(X_\sigma).
\]

Use the orthogonal harmonic metric, with the same endpoint normalizations as the existing coherent theory. Then iota has the subspace metric and pi has the quotient metric. The quotient metric is the original harmonic metric on F; the Serre pairing makes it dual to the metric on Lambda. All embeddings and the codifferent are counted as in C.01–C.02.

This is an admissible Hermitian Hodge extension. It is not yet the classical localization extension j^{-1}(W) -> W, and the two extension defects must not be identified without a further comparison.

## 4. Apply the existing S-adic functor and keep the actual degrees

Fix Sigma, a=product p_v, and Q=N(a). For any finite projective M retain the previous notation

\[
G_\Sigma(M)=
\frac{M_\infty\oplus\prod_{v\in\Sigma}M\otimes_R K_v}{M\otimes_R R_\Sigma}.
\]

Define a concrete candidate, not an unnamed absolute theory:

\[
\boxed{\mathcal B^{\mathrm{dR}}_\Sigma(X):=
\mathcal C_\Sigma(P_{\mathrm{dR}})
=\operatorname{Fib}\left((P_{\mathrm{dR}})_\Sigma\to
D^{\bullet}_{\mathrm{dR},\infty}\oplus
\prod_{v\in\Sigma}P_{\mathrm{dR}}\otimes_RK_v\right).} \tag{4.1}
\]

The archimedean complex is now the full relative de Rham/current realization, not just A^{0,*}(O). The existing bounded-perfect-complex construction gives

\[
\mathcal B^{\mathrm{dR}}_\Sigma(X)
\simeq R\!\varprojlim_n\mathcal C(\mathfrak a^nP_{\mathrm{dR}}).
\]

### Proposition 4.1 — compact cohomology of the candidate

The long exact sequence of (4.1), using projectivity of the three cohomology modules, gives

\[
\boxed{H^0=0,\qquad H^1=G_\Sigma(R),\qquad
H^2=G_\Sigma(H),\qquad H^3=G_\Sigma(R).} \tag{4.2}
\]

For each module M, the diagonal M_Sigma -> M_infinity plus the local fields is injective; its cokernel is G_Sigma(M). Thus each relative cohomology row contributes one degree later. No higher differential or unproved cancellation is being invoked.

The original line-bundle input has relative cohomology in degrees 0,1 and hence compact degrees 1,2. The full de Rham input has an extra relative degree 2, so it cannot be passed unchanged to the **three-number** ThetaRows API. One must retain its degree-three contribution.

### Duality degree

The relative cup/trace duality has degree 2 for P_dR. The arithmetic base compact–discrete transpose adds one degree. In the torsion-free setting here this can be checked directly from (4.2):

\[
\boxed{H^i(\mathcal B^{\mathrm{dR}}_\Sigma)^{\wedge}
\simeq H^{3-i}(P_{\mathrm{dR}}\otimes_R\mathfrak d_K^{-1})\otimes_R R_\Sigma.} \tag{4.3}
\]

It is a compact-to-discrete statement, not self-duality of a single compact polarity. The degree 3 is forced by this construction. It does not reproduce the degree-4 Poincare duality of a complex surface or justify forcing degree 2 from the old line-bundle theory.

This is an explicit correction to the earlier abstract list of desired properties: a duality shift is something to compute, not to assign by analogy.

## 5. There is now an actual Hodge comparison, not merely a requested arrow

The Hodge filtration of K_X gives the R-linear triangle

\[
R\Gamma(X,\omega)[-1]\longrightarrow P_{\mathrm{dR}}
\longrightarrow R\Gamma(X,\mathcal O_X)\longrightarrow R\Gamma(X,\omega).
\tag{5.1}
\]

Applying the existing C_Sigma functor yields a triangle of the actual native objects. Its degree-two sequence is

\[
\boxed{0\to G_\Sigma(\Lambda)\to G_\Sigma(H)\to G_\Sigma(F)\to0.} \tag{5.2}
\]

The preceding connecting map is zero because the induced d on H0(O) is zero; the following degree-three map is the trace identification of the same H1(omega). Equivalently apply the exact S-adic construction to (3.1).

For the exact project Hodge target, introduce the same codifferent twist as before:

\[
H_0=H\otimes\mathfrak d_K^{-1},\quad
\Lambda_0=\Lambda\otimes\mathfrak d_K^{-1},\quad
F_0=F\otimes\mathfrak d_K^{-1}.
\]

Let dagger denote the trace dual Hom_R(-,d_K^{-1}). Serre duality gives F_0^dagger=Lambda, with the prescribed metrics. At every finite level n, trace duality of the admissible sequence produces

\[
\boxed{0\to N_n:=\mathfrak a^{-n}\Lambda
\to E_n:=(\mathfrak a^nH_0)^\dagger
\to W_n:=(\mathfrak a^n\Lambda_0)^\dagger\to0.} \tag{5.3}
\]

The first map is an isometric integral injection, and the last metric is the quotient metric. Therefore

\[
\boxed{h_\theta^0(\mathfrak a^{-n}\Lambda)\le h_\theta^0(E_n).} \tag{5.4}
\]

This follows by inclusion of the actual Gaussian summation sets. No bound on an arbitrarily chosen right inverse is needed for (5.4). The factor of two from the two extreme complex Hodge summands in Parshin is **not** imported without a separate comparison.

**What has been accomplished:** the phrase “there is no Hodge comparison at all” would now be too broad. We have specified a geometrically defined integral extension and an actual finite-level numerical comparison inside the native theory. What has not been proved is that E_n has an independently bounded size, or that (5.1) is the complete absolute Betti localization used by Parshin.

## 6. Determinant cancellation is real, but it leaves the endpoint term

The algebraic determinant identity is

\[
\det P_{\mathrm{dR}}
\simeq\lambda(\mathcal O_X)\otimes\lambda(\omega)^{-1}.
\]

Relative Serre duality identifies those two lines. With the stipulated Serre-isometric harmonic normalization and the trace-dual norms on the outer rank-one rows, this is an isometric trivialization. Equivalently (3.1) gives det H = det Lambda tensor det F, whose norm is one in its Serre trivialization.

This does **not** say that H is an orthogonal integral sum or has bounded theta mass.

### Proposition 6.1 — finite-level associated-graded numerical calculation

For torsion-free relative rows M0,M1,M2, extending the project's existing rowwise p0/p1 bookkeeping gives

\[
\begin{split}
\widetilde h^0&=p^0(M_0),\\
\widetilde h^1&=p^1(M_0)+p^0(M_1),\\
\widetilde h^2&=p^1(M_1)+p^0(M_2),\\
\widetilde h^3&=p^1(M_2).
\end{split} \tag{6.1}
\]

These are explicitly **associated-graded numerical values** for this candidate, not a claim that an existing Lean theorem already defines a canonical Gaussian on every total extension. A finite torsion input would require its retained log-cardinality contributions; the present Cais modules have none.

Their alternating sum is

\[
\widetilde\chi_\theta
=\chi_\theta(M_0)-\chi_\theta(M_1)+\chi_\theta(M_2).
\]

At boundary level n, Poisson and C.02 give, in the normalization above,

\[
\boxed{\widetilde\chi_\theta(\mathfrak a^nP_{\mathrm{dR}})
=(2g-2)n\log Q+(g-1)\log|D_K|.} \tag{6.2}
\]

**Proof.** The relative Euler rank is rho=2-2g. Tensoring by a^n changes the determinant degree by -rho*n*log Q. The original determinant degree is zero. The Euclidean trace-lattice correction is -rho/2*log|D_K|. This proves (6.2). Different fixed analytic trace conventions introduce their explicitly computable normalization constant; they are not silently identified with this one. No Quillen correction is redistributed into a nonnegative numerical row.

Thus the previous coherent determinant remainder actually DOES cancel for this full coefficient complex. The question is what happens to the individual middle row.

### Exact endpoint test over Q

Take K=Q. Normalize the outer degree-zero and degree-two trace-dual lines to unit norm, and put c=h0(Z). Since covol(H)=1 in the preceding determinant normalization, Poisson gives h0(H)=h1(H). Set their common value to a. Formula (6.1) is exactly

\[
\boxed{(\widetilde h^0,\widetilde h^1,\widetilde h^2,\widetilde h^3)
=(c,c+a,c+a,c).} \tag{6.3}
\]

Its Euler sum is zero. Solving that identity for degree two returns

\[
\widetilde h^2=\widetilde h^1-\widetilde h^0+\widetilde h^3=c+a.
\]

It gives no upper bound for a. This is not a lack of Euler theory. It is a concrete failure of the endpoint estimate corresponding to m<=2g in Section 2.

For a=(N) over Q at depth n, write c_n=h0(N^n Z) and a_n=h0(N^n H). The four rows are

\[
\boxed{(c_n,\ c_n+n\log N+a_n,\ a_n+2gn\log N+c_n,\ c_n+n\log N).} \tag{6.4}
\]

The same unknown a_n cancels from their Euler sum (2g-2)n log N. This calculation uses only the existing theta invariants and Poisson; no finite etale dimension is being substituted for them.

**Precise interpretation:** classical Step 1 bounds a space of global invariant sections by the rank of a fibre. The native numerical row p0(H) counts all Gaussian-weighted integral vectors of the de Rham lattice. It is not a theorem that these are the same invariant-section operation. The native functor does not acquire a horizontal/flat-section condition merely by replacing a rank-g module by H of rank 2g.

## 7. An exact cutoff result for the genuine Hodge extension

Use the actual finite-level extension (5.3), and let h=h_theta^0. Define

\[
\beta_n=h(N_n)+h(W_n)-h(E_n).
\]

The previously proved numerical-exactness consequence, consumed with the correct subspace and quotient metrics, gives

\[
\boxed{0\le\beta_n\le h^1(N_n)=h(\mathfrak a^n\Lambda^\dagger).} \tag{7.1}
\]

For a nonempty Sigma, a^n Lambda^dagger is a decreasing sequence of sublattices of Lambda^dagger with intersection zero. Dominated convergence in its original Gaussian series proves

\[
\boxed{\beta_n\longrightarrow0\quad(n\to\infty),\text{ for each fixed metrized curve.}} \tag{7.2}
\]

This is a useful positive result: no new general effacement theory is required to make this specific connecting correction small at sufficiently deep cutoff. Its uniform rate across varying curves is not supplied; it depends on the actual lattice geometry.

However the exact identity is

\[
\boxed{h(N_n)=h(E_n)-h(W_n)+\beta_n.} \tag{7.3}
\]

The ranks of E_n and W_n over R are 2g and g. Poisson gives

\[
\begin{split}
h(E_n)&=2gn\log Q-\log\operatorname{covol}(E_0)+o(1),\\
h(W_n)&=gn\log Q-\log\operatorname{covol}(W_0)+o(1).
\end{split}
\]

Since covol(E0)=covol(N0)covol(W0), subtracting in (7.3) yields

\[
\boxed{h(N_n)-gn\log Q\longrightarrow-\log\operatorname{covol}(\Lambda).} \tag{7.4}
\]

The result is the original Hodge degree, with the usual field-discriminant correction. Controlling the connecting defect does not independently control this finite part.

If W_n is simply discarded using (5.4), the unequal leading ranks leave an extra gn log Q on the right. Such an inequality cannot bound the renormalized target. This is exactly the matched-rank qualification already present in `Profile.lean`, not a new obstruction invented for this note.

## 8. Two diagnostic calculations, with their scope

### 8.1 Polarization and determinant do not bound the endpoint

For the rank-two Euclidean lattice with Gram matrix diag(y,1/y),

\[
\det G_y=1,\qquad
\Theta_{G_y}=\theta(y)\theta(1/y)=\sqrt y\,\theta(y)^2,
\]

where theta(t)=sum_{k in Z} exp(-pi*t*k^2). Thus log Theta_Gy=0.5 log y+o(1) as y tends to infinity, despite determinant one and the compatible standard symplectic form.

This is also the Gram matrix of the integral real harmonic one-forms dx,du on the complex torus C/(Z+i y Z), in the usual area convention. It is **not** an identification of that Betti lattice with the integral de Rham lattice of an arbitrary O_K-model, nor a family of counterexamples to a number-field inequality. It proves only that rank, compatible polarization and determinant cancellation alone do not imply a theta upper bound. A genuine geometric bound may use the permitted degeneration terms.

### 8.2 The correct integral complex retains full node thickness

On the local nodal model A=R[[x,y]]/(xy-pi^m), with omega generated by eta=dx/x=-dy/y, the canonical map of differentials is

\[
 dx\mapsto x\eta,\qquad dy\mapsto-y\eta.
\]

Its cokernel is

\[
\boxed{\operatorname{coker}(\Omega^1_{A/R}\to\omega_{A/R})
\simeq A/(x,y)\simeq R/(\pi^m).} \tag{8.1}
\]

Thus its R-length is m. For m>1 this is a stable nodal local model with singular total space, not a claim that xy=pi^m is already a regular chart. On the regular resolution the corresponding geometric accounting must use that resolution.

This elementary computation explains why replacing Omega^1 by omega at a bad fibre must be done with the actual comparison c: it can carry the full thickness. It does not identify this local cokernel with the full global endpoint a, nor prove a bound for a from the node term.

## 9. What properties does an application-ready object actually need?

The candidate and its status can now be stated without an unspecified object symbol.

| Required property | This construction | What remains |
| --- | --- | --- |
| Integral relative cohomology with the correct ranks | P_dR has ranks 1,2g,1; Cais Hodge extension | Published geometric input still needs any desired Lean implementation |
| Compatibility with the native compact supports | C_Sigma applied to the bounded R-perfect complex; existing completion triangle | No claim of a complete absolute Betti/local-system realization |
| Actual Hodge map | Triangle (5.1), sequence (5.3), inequality (5.4) | Not automatically Parshin's two extreme absolute Hodge summands |
| Correct duality and degrees | Computed degree-3 compact–discrete duality (4.3) | Do not replace it by a guessed degree-2 or complex-surface degree-4 statement |
| Independent Euler identity | Determinant cancellation and formula (6.2) | Euler cancellation does not bound the individual middle row |
| Finite numerical meaning | Original finite-level theta with local tests | The uncut localized trace still diverges, as the preceding note proved |
| Controlled endpoint analogous to invariant sections | Exact remaining term is p0(H) (or its cutoff/signed counterpart) | An independent geometric estimate or a different, actually constructed base-coefficient operation |

For this tested native candidate, the first unresolved numerical implication is therefore precise:

\[
\text{relative Hodge extension + compact Leray + determinant cancellation}
\quad\not\Longrightarrow\quad
p^0(H)\text{ is bounded by the permitted base/boundary data}.
\]

Equation (6.3) exhibits the failure of that inference. This is a test of THESE premises and THIS numerical realization; it is not a claim that a geometric bound is impossible.

A successful continuation must do one of two concrete things: prove a geometric bound for the actual endpoint/signed combination, or construct a base-coefficient functor with a genuinely different, controlled invariant-section term and a proved metrized comparison to (5.3). A generic demand for another “absolute Hodge theory” does not discharge either obligation.

## 10. Why an ell-adic object is a reference, not the answer by itself

The rational relative etale local system R1 f_* Q_ell can represent the first cohomological motive of the generic curve. Its base compact-support realization is a legitimate external comparison candidate. It is not the module H with its Hodge metric, and it is not an existing native construction merely because both have rank 2g.

A fixed ell-adic vector space does not retain the required archimedean norm. Even integrally, M and p^n M give the same Z_ell lattice for p != ell, while their real covolumes differ by p^(n rank M). Accordingly, a statement about that realization needs actual global period, integral and metric comparison before it can bound the project's theta values. Nothing here asserts that etale cohomology with all its extra geometric data can never help.

The preceding reply's list P1–P5 should therefore be read as tests, not as proof that its proposed ell-adic object satisfies them. No Artin–Verdier statement is needed to derive any result of this note.

## 11. Bounded next work, using the existing library

The immediate native producer is the actual R-linear filtered complex K_X and its Čech/hypercohomology map into a finite-projective R-model. The existing coherent O and omega models, relative trace, harmonic metrics, cone functor and Gaussian library are donors. No parallel definitions of theta or compact support are needed.

The smallest useful implementation targets are:

- construction of the R-linear differential into omega and the filtered triangle (5.1), not a record assuming its conclusion;
- the projective Hodge extension (3.1), with the inherited subspace/quotient metrics;
- the actual trace-dual inclusion (5.3), which directly feeds the existing theta inclusion and Gaussian-quotient results;
- the four-row numerical identity and its degree/duality regressions, rather than feeding a three-row consumer an input with H2 != 0.

Before pursuing a global estimate, compute the endpoint in one declared arithmetic family, with its actual integral de Rham basis or a certified basis-free Gram presentation. A Betti period matrix alone is not a certificate of the O_K-lattice. The acceptable output identifies which part of p0(H), h(E_n)-h(W_n), or the relevant profile is bounded by an independently proved geometric estimate. A symbolic assumption of that bound is not progress on Step 1.

## 12. Checks, references and exact limits of the result

The accompanying [script](native_de_rham_research/de_rham_candidate_checks.py) and [results](native_de_rham_research/verification_summary.json) check 73 deterministic finite-dimensional cases: three exact symbolic identities, 12 numerical four-row Euler cancellations, 48 admissible Hodge-extension/cutoff checks, and 10 degree-shift tests. It uses 60-digit arithmetic and explicit Gaussian truncation-tail estimates. These are not interval certificates, geometric model calculations, or Lean proofs. The general statements rest on the arguments above.

[C] Bryden Cais, *Canonical integral structures on the de Rham cohomology of curves*, Ann. Inst. Fourier 59 (2009), 2255–2300. Sections 4–5, especially Proposition 5.1, complex (5.1), Propositions 5.7–5.8 and Theorem 5.11. Primary PDF and the relevant page images were checked. [arXiv version](https://arxiv.org/abs/0806.2688), [published article](https://aif.centre-mersenne.org/articles/10.5802/aif.2490/).

[P] A. N. Parshin, *On the application of ramified coverings in the theory of Diophantine equations*, Math. USSR-Sb. 66 (1990), 249–264, printed pp.254–255. The page images were checked; (2.1) is our derivation using those ingredients, not an attributed verbatim formula. [Primary scan](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng).

Repository donors: [main manuscript](../../zhou_arithmetic_cohomology.tex), [ThetaRows](../../RequestProject/Lattice/ThetaRows.lean), [Gaussian](../../RequestProject/Lattice/Gaussian.lean), [GaussianQuotient](../../RequestProject/Lattice/GaussianQuotient.lean), [Profile](../../RequestProject/Lattice/Profile.lean), [TwoTermCone](../../RequestProject/Arith/TwoTermCone.lean). The last file is a two-term implementation, not an existing proof of every three-term input in this note.

Project notes: [open-base construction](OPEN_BASE_S_ADELIC_COMPLETION_AND_THETA_TRACE_2026-10-31.md); [Price and the original numerical theory](PRICE_EXISTING_THETA_AND_PARSHIN_FOUR_QUESTIONS_2026-10-31.md); [vertical localization](DOLBEAULT_VERTICAL_LOCALIZATION_AND_SHARP_THETA_REDUCTION_2026-10-31.md). Historical v32 was read as a proposal/source of questions, not as proof that all its named absolute properties already hold. Claude's audit of the finite coherent localization remains valid.

**Final assessment.** We now have a concrete native full coefficient candidate, a geometric integral Hodge extension, its completed compact realization, a proved Hodge-lattice numerical comparison, and an exact calculation locating the remaining endpoint. This goes beyond an abstract P1–P5 wish list. It does not prove that the candidate supplies Parshin's independent ambient bound; the four-row calculation explains exactly why Euler cancellation alone cannot do so.
