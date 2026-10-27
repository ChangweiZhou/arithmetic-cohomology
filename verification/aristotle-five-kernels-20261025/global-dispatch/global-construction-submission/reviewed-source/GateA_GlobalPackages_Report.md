# Gate A: global construction job, packages 1–8. Status report

**Compiler:** Lean 4.28.0 (commit `7e01a1bf5c70`). **Mathlib:** `v4.28.0`, commit `8f9d9cff6bd7…`.
None of this has been compiled against Lean/Mathlib 4.32.

**New Lean file:** `RequestProject/GateAGlobalPackages.lean`, namespace `GateAKernels.Global`, 384 lines.
- SHA256 `54a2812c6be21ae0f4993c8764a6cff8237e2996aea40f17a13bed43d4349730`.
- Imports: `RequestProject.GateAK2Completion` (unchanged earlier K2 kernel), `Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing`, `Mathlib.Tactic.Module`.
- `lake build RequestProject.GateAGlobalPackages` finishes with `Build completed successfully` and no errors or warnings.
- The file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
- `#print axioms` was run on every exported statement listed below. Each depends only on `[propext, Classical.choice, Quot.sound]`.

**Scope, stated up front.** In this job I did **not** construct the original source objects:
- the Tate orbicurve and its graph cover,
- \(L_N\) with its fixed power marking,
- \(Z_N\), \([\operatorname{Spec}R/A]\), \(B_N\), \(H_{sub}\),
- a projective \(O\)-model,
- the special-fibre cover,
- \(E\) or hJoint.

None of these objects exists in the available Lean/Mathlib environment, and no definitions for them were supplied. The prompt gives them only in words. For each package below I separate four kinds of statement:
- **(P)** proved in Lean;
- **(C)** a conditional route;
- **(M)** an exact missing input;
- **(X)** a counterexample or a correction.

No original comparison is used as a hypothesis anywhere.

---

## Result 1 (Package 1: source, line and theta identification)

**Dependencies:** none, but everything in Results 3–8 depends on it.

**Status: (M), not discharged.** S1, S2 and S3 from the previous note are still open:
- **S1:** the graph uniformization, the raw index \(n\) and the orientation.
- **S2:** the coherent root-level coordinate maps.
- **S3:** the identification of the prescribed \(s_1\)/\(L_N\) section with the analytic theta expression, including its Euler, monomial and sign normalization.

Each of these needs the actual definitions of the original objects: \(Y\to X\), the normalized graph character, \(L_1\), \(s_1\), and the marking of \(L_N^{N}\cong\) pullback of \(L_1\). The prompt describes these objects but does not define them. A degree computation or a "fixed power marking" cannot be derived from a verbal description. Equality of transition cocycles alone does not fix the marking, and I do not claim it does.

**What is proved and usable here.**
- The theta transport lemmas of Result 3 (`thetaPow_shift`, `thetaCoeff_shift`) give the exact multiplier bookkeeping that any S3 identification must match.
- The scalar identity of Result 8 fixes the Euler, sign and \(q^j\) factors that the S3 normalization must account for.

**Exact missing input (M1.1):** a definition of \(s_1\) and of the fixed isomorphism \(L_N^{\otimes N}\cong \pi_N^*L_1\), stated on the original \(Y_N\). This is enough to compute the restriction to each \(\mathbb P^1\) component, which has degree 1. A root torsor chosen from a new section would not count.

## Result 2 (Package 2: overlap specialization and global sheaf gluing)

**Dependencies:** the earlier K2 kernel (`GateAK2`, `GateAK2Completion`), unchanged.

**(P) Completed unit-open transport.** The transport \(D(s)=D(us)\) for a unit \(u\) is obtained as the completion of the localization equivalence:
- `completionMap_id`, `completionEquiv`: a ring isomorphism \(e:R\simeq S\) with \(I.\mathrm{map}\,e=J\) induces an isomorphism \(\widehat R_I\simeq\widehat S_J\). It is built from the earlier functorial completed maps, and its inverse is the completion of \(e^{-1}\).
- `awayUnitEquiv`: the equivalence \(A[s^{-1}]\simeq_A A[(us)^{-1}]\).
- `map_awayUnitEquiv_ideal`: the extended ideals correspond **exactly**. This is an equality of ideals, not just an inequality.
- `completedAwayUnitEquiv`: the completed version.
- Values, in both directions:
  - `awayUnitEquiv_invSelf`: \(1/s\mapsto u\cdot 1/(us)\);
  - `awayUnitEquiv_symm_invSelf`: \(1/(us)\mapsto u^{-1}\cdot 1/s\);
  - the completed versions `completedAwayUnitEquiv_of_algebraMap`, `completedAwayUnitEquiv_of_invSelf` and `completedAwayUnitEquiv_symm_of_invSelf`.

**(P) Application to the original-shape maps \(f_i,b_i\).** These are the K2 `RootData` maps, with \(f(\xi_0)=T^2b(\xi_1)\) and the tau cross relation.
- `Task2Ext.completedAwayEquiv`: the completed comparison \(D(b\,\xi_1)=D(f\,\xi_0)\) is a ring **isomorphism** of the adic completions at the extended ideals.
- `Task2Ext.bHat_eq_equiv_comp`: \(\widehat b\) is this isomorphism composed with the completed localization lift of \(b\).
- `Task2Ext.completedLocMap_signed1_eq`: signed agreement read in the backward direction:
  \[\widehat{b}_{loc}(\tau_1/\xi_1)=\Phi^{-1}\big(\widehat f(\tau_0/\xi_0)\big).\]

  Together with the earlier `fHat_completedSigned0_eq_bHat_completedSigned1`, this gives agreement of the **completed** signed sections in both directions. It is derived from the root and cross identities, not assumed.
- The ideal bounds are derived by functoriality from the base bounds (`map_locIdeal_le`, `map_extendedIdeal_le`). No new boundedness premise is added.

**(P) Gluing on the infinite chain.** `chain_gluing` is stated for any sheaf \(F\) on a space \(X\) (values in a concrete category with the usual limit hypotheses) and opens \(U:\mathbb Z\to\mathrm{Opens}(X)\) with \(U_i\cap U_j=\varnothing\) whenever \(|i-j|\ge 2\).
- **Hypothesis:** sections \(s_i\) that agree on each adjacent overlap \(U_i\cap U_{i+1}\).
- **Conclusion:** there is a **unique** section on \(\bigcup_i U_i\) restricting to each \(s_i\).
- Pairwise compatibility is **derived**, not assumed:
  - equal indices: trivial;
  - both adjacent orientations: by commuting the intersection;
  - nonadjacent indices: sections over \(\varnothing\) form a subsingleton (`subsingleton_sections_of_eq_bot`).
- No finite cycle, deleted sheet or extra puncture is used.

**(C)/(M) What remains open for Package 2.**
- **(M2.1)** Identify the actual formal structure sheaf of the glued infinite cover on each patch \(V_i\) with the adic completed localization. This identification is a statement of the user's formal-scheme library (Lean 4.32) and is not available here. Once it holds, the adjacent-overlap hypothesis of `chain_gluing` is exactly `fHat_completedSigned0_eq_bHat_completedSigned1` transported through `Task2Ext.completedAwayEquiv`.
- **(M2.2)** The intersection pattern of the actual patch images: \(V_i\cap V_j=\varnothing\) for \(|i-j|\ge2\), and \(V_i\cap V_{i+1}=\) the root-overlap open. This is the `hdisj` input. It is a property of the glued chain that must be checked in that library. It is not the agreement conclusion.

## Result 3 (Package 3: finite algebraic cover)

**(P) Transport of a theta functional equation.**
- `thetaPow_shift`: assume \(\theta(qw)=\kappa w^{-k}\theta(w)\) for all \(w\ne0\) and \(c^N=q\). Then \(H(u)=\theta(u^N)\) satisfies
  \[H(cu)=\kappa\,u^{-Nk}H(u).\]
- `thetaPow_sq_shift`: the squared version, \(H(cu)^2=\kappa^2u^{-2Nk}H(u)^2\).
- `thetaCoeff_shift`: the coefficient identity behind \(\theta(qw)=-w^{-1}\theta(w)\) for \(\theta(w)=\sum(-1)^nq^{n(n-1)/2}w^n\).

**(X) Check of the proposed coefficient lead.** This check is done by hand and is not formalized. I read \(C.q^{2N}=T.q\) as \(q_C^{2N}=q_T\), and use the odd Jacobi convention \(\theta_q(qw)=-q^{-1/2}w^{-1}\theta_q(w)\).
- **What holds.** Take \(c=q_C^2\), so that \(c^N=q_T\). By `thetaPow_shift` with \(\kappa=-q_T^{-1/2}\) and \(k=1\):
  \[H(q_C^2u)=-q_C^{-N}u^{-N}H(u),\]
  for the branch \(q_T^{1/2}=q_C^N\). So the multiplier \(-C.q^{-N}\) is correct, but for the shift \(u\mapsto q_C^2u\), and the weight is \(N\), not \(2N\).
- **What fails.** Under \(u\mapsto q_C u\), the function \(H\) is **not** quasi-periodic, because the shift is a half-period of \(T\).
- **The proposed \(P\) is not elliptic.** Under \(u\mapsto q_C^2u\):
  - the numerator \(H^2\) picks up \(q_C^{-2N}u^{-2N}\);
  - the denominator \(u^{2N}\theta_C(-u)^{4N}\) picks up \(q_C^{-4N}u^{-8N}\).

  Their quotient picks up \(q_C^{2N}u^{6N}\neq1\). So with these explicit conventions, \(P=H^2/(u^{2N}\theta_C(-u)^{4N})\) is **not** an elliptic function. Unless your thetaOdd and weight conventions differ from these, the formula as stated is false.
- **Degree-balanced correction (conditional on the same conventions).** Use \(G(u)=\theta_{q_C^2}(-u)^N\). It has the multiplier \(q_C^{-N}u^{-N}\) under \(u\mapsto q_C^2u\). Then \(H/G\) is anti-invariant, and
  \[P'=H^2/\theta_{q_C^2}(-u)^{2N}\]
  is elliptic on \(E_{q_C^2}\).

  Both \(H\) and \(G\) follow from `thetaPow_shift`; the anti-invariance of \(H/G\) and the ellipticity of \(P'\) are hand-derived and were not compiled. Even so, \(P'\) is only an auxiliary function. A \(2N\)-Kummer cover of it would still need the sign-line descent to the original \(N\)-sheet torsor (see M3.1).

**(M) Missing inputs.**
- **(M3.1)** The source identification \(C\leftrightarrow\) the original Tate curve, and the original sign line.
- **(M3.2)** Algebraicity. This needs rigid GAGA for \(E_q^{an}\), which is not in Mathlib, or an explicit algebraic line/section descent.
- **(M3.3)** Étaleness over the original punctures, which needs the actual branch data.

No finite algebraic function-field cover is exhibited here.

## Result 4 (Package 4: transport to the genuine \(R/A\) presentation)

**Status: (M), not discharged.**

**Exact missing morphism (M4.1):** the algebraic morphism from the source-root Tate curve to the original \((E,\ell,M,\pm)\) orbicurve, including the power isogeny and model change, together with its pullback along \(\operatorname{Spec}R\to[\operatorname{Spec}R/A]\). Here \(R\) is the integral closure of \(k[x_G]\) in \(L_X\).
- Neither \(L_X\) (as the division-point field) nor \(x_G\) is defined in the available data.
- So \(B_N\) cannot be written down as an explicit finitely presented \(R\)-algebra without guessing, and I do not substitute a guessed ring.

**What does carry over:**
- the K2 completed comparison maps (Result 2), which are functorial in the coefficient square;
- the earlier naturality kernel.

These apply to any such \(B_N\) once M4.1 is supplied.

## Result 5 (Package 5: lifting group and projective model)

**(P, earlier work, unchanged)** in `GateAQ0HonestCover.lean`:
- the lift-extension criterion `honestEquivSection`;
- the toy obstruction `no_honest_lift_toy`;
- `honest_label_repair` and `honest_of_finite_complement`. These construct an honest finite \(H_{sub}\) mapping onto \(A\) once every element of \(A\) lifts to the same source cover.

**(M5.1) is still missing and is not assumed:** liftability of the unchanged \(A\) to the same source cover (missing theorem M1 of the earlier note). It needs the defining subgroup or section of the source cover inside the orbifold tempered group, which comes from Result 1. With only a verbal description, I can neither prove nor refute M1.

**Projective \(O\)-model:**
- **(M5.2)** It requires the finite algebraic cover of Result 3 first.
- **(M5.3)** The retained base \(O\) is not assumed noetherian. Excellence and completion comparison would have to be checked on the actual \(O\) once the map \(O_K\to O\) is constructed, and it is not constructed here.

## Result 6 (Package 6: special-fibre cover, marks, all-\(N\) coherence)

**Status: (M), not discharged.** Every item depends on Results 4 and 5:
- the \(H_{sub}\)-equivariant covering of the model special fibre;
- the subgroup/path-valued marked lift;
- identification of the node point \(v_j=\tau^\ell z^j\) with the original fibre;
- the \(N\mid Nk\) transition morphisms.

**What is proved and reusable:**
- the K2 naturality (`RootData.Hom`, earlier) gives the coefficient-level transition compatibility for any commuting square respecting \(\xi,\tau,T\);
- `chain_gluing` gives uniqueness, so glued sections are automatically compatible under refinement once the refinement maps carry chart pullbacks to chart pullbacks.

## Result 7 (Package 7: the two lifts and canonical \(E\))

**Status: (M), not discharged. No \(E\) is constructed.**
- The ratio cocycle of the inherited root-section lift against the tau-preserving divisor lift needs \(L_N\), its marking (Result 1) and the objects of Results 5–6.
- I do not set the two lifts equal, and I do not assume a root-object tower.

## Result 8 (Package 8: native hJoint)

**(P) Scalar identity, with all residual factors explicit.** Define
\[x_j=\tau^\ell z^j/r^j,\qquad \mathrm{tauAt}(j)=r^{(1-j)^2}x_j^{2j-1}.\]
- `node_ratio_formula` (any commutative group):
  \[\mathrm{tauAt}(0)/\mathrm{tauAt}(j)=r^{j^2+j}\,\tau^{-2\ell j}\,z^{j-2j^2}.\]
- `node_scalar_identity_general` (any commutative group, with \(m\) in the role of \(-1\)): assume \(\tau^2=m\), \(m^2=1\) and \(\delta^2=1\) for \(\delta=z^\ell/r^\ell\). Then
  \[m^j\Big(\tfrac{\mathrm{tauAt}(0)}{\mathrm{tauAt}(j)}\Big)^{\ell}=m^{j(\ell+1)}\,(r^{2\ell})^j\,z^{-\ell j^2}.\]

  The half-period sign is **used, not erased**: the computation produces the factor \(\delta^{-(j^2-j)}\), which equals 1 exactly because \(\delta^2=1\).
- `node_scalar_identity_field`: the same identity in a field with the genuine sign \(-1\).
- `node_scalar_identity`: for **odd \(\ell\)**,
  \[(-1)^j(\mathrm{tauAt}(0)/\mathrm{tauAt}(j))^\ell=q^j z^{-\ell j^2},\qquad q=r^{2\ell}.\]
  The residual \(q^j\) is kept.
- **(X)** `node_scalar_identity_fails_even`: for **even \(\ell\) and odd \(j\)**, in characteristic \(\neq2\), the left side equals \(-q^jz^{-\ell j^2}\), so the stated identity is false.

  **Concrete instance:** \(\ell=2\), \(j=1\), \(\tau=i\), \(z=r=1\) gives left side \(-1\) and right side \(1\).

  **Corrected precise statement:** the general identity above with the factor \((-1)^{j(\ell+1)}\), or equivalently the identity under the hypothesis that \(\ell\) is odd. If the original \(\ell\) is an odd prime, the identity as you stated it holds.

**(M) Missing inputs for hJoint.**
- **(M8.1)** A proved source normalization that accounts for \(q^j\). This needs Result 1 (S3).
- **(M8.2)** The constructed \(E\) from Result 7.
- **(M8.3)** The marked-node association to the original fibre from Result 6.

No hJoint is constructed, and I make no claim of Gate A closure.

---

## Summary table

| # | Proved here | Exact missing input |
|---|---|---|
| 1 | multiplier/normalization constraints (via 3, 8) | definitions of \(s_1\), the \(L_N\) marking, the graph character (M1.1) |
| 2 | completed unit-open isomorphism and values; completed signed agreement in both directions; unique chain gluing | formal structure sheaf = completed localization on \(V_i\); intersection pattern (M2.1, M2.2) |
| 3 | theta-power transport; coefficient shift; **the proposed \(P\) is not elliptic** under standard conventions, with a degree-balanced correction | source identification, GAGA/descent, étaleness (M3.1–3) |
| 4 | — | the original morphism to \((E,\ell,M,\pm)\) and \(R=\) integral closure (M4.1) |
| 5 | (earlier) honest-lift criterion, toy obstruction, repair given M1 | M1 liftability; projective model (M5.1–3) |
| 6 | (earlier) K2 naturality; uniqueness from chain gluing | everything that needs 4–5 |
| 7 | — | \(L_N\) marking and the objects of 5–6 |
| 8 | scalar identity with \(q^j\), \(\delta\) and parity explicit; **counterexample for even \(\ell\)** | source normalization of \(q^j\); \(E\); node association (M8.1–3) |

### Compiler transcript (summary)
```
$ lake build RequestProject.GateAGlobalPackages
Build completed successfully (2232 jobs).
```
Axiom audit: `completionEquiv`, `completedAwayUnitEquiv_of_invSelf`,
`completedAwayUnitEquiv_symm_of_invSelf`, `Task2Ext.completedLocMap_signed1_eq`, `chain_gluing`,
`thetaPow_sq_shift`, `thetaCoeff_shift`, `node_scalar_identity` and `node_scalar_identity_fails_even` each depend on axioms `[propext, Classical.choice, Quot.sound]`.
