# Étale double covers do not create an independent genus-3 Petri normal direction: a complete 28/35 test

**11 October 2026 — research refinement of [VOJTA_COVERING_TRICK_THICKNESS_AUDIT_2026-10-11.md](VOJTA_COVERING_TRICK_THICKNESS_AUDIT_2026-10-11.md).**

**Status:** Paper-level algebraic derivation using standard geometry of hyperelliptic étale covers, the Prym codifferential and genus-two period/plumbing theory. The explicit example and combinatorial discriminant identity admit exact checks. Not an end-to-end Lean proof, not a uniform integral-model comparison, and **not** an arithmetic BMY or thickness-elimination theorem. This note separates the *interior hyperelliptic Petri contact* problem from the *weighted-thickness versus reduced conductor* problem.

## 1. Principal conclusion: the proposed first experiment already has a definitive answer

Over an algebraically closed field of characteristic zero, let
\[
 C:y^2=F_8(x)=\prod_{i=1}^{8}(x-a_i)
\]
be a smooth genus-three hyperelliptic curve with distinct finite branch points.

Its 63 nontrivial 2-torsion classes are represented by unordered partitions of the eight Weierstrass points into nonempty even subsets, modulo complement:

| Type | Number | Étale double-cover genus | Geometry | Prym normal to the hyperelliptic locus |
| --- | ---: | ---: | --- | --- |
| \(2+6\) | \(\binom82=28\) | 5 | **Hyperelliptic** | Prym first derivative annihilates the normal direction |
| \(4+4\) | \(\binom84/2=35\) | 5 | **Nonhyperelliptic, nontrigonal**; canonical complete intersection of 3 quadrics | Prym off-diagonal mixed derivative detects **exactly** the original Petri normal direction |

Thus **none of the 63 choices yields a second independent first-order normal direction**. In the 35 nonhyperelliptic cases the Prym decomposition locus has, locally with suitable analytic framings, the same reduced divisor and the same contact order as the original hyperelliptic/Petri divisor. Its **tangential** elliptic modular data may still matter for *global signed arithmetic compensation*; that is a different, unproved mechanism.

Warning: the 28 numerical channels in other parts of the project should only be identified with these 28 classes after checking their actual geometric parametrization; the equality of the counts alone is not an identification.

## 2. Construct all covers explicitly; classify the central genus-five curve

Write \(F_8=A B\), with \(A,B\) coprime, squarefree and of even positive degrees. Let
\[
  \widetilde C:\quad u^2=A(x),\quad v^2=B(x), \qquad
  f(x,u,v)=(x,y=uv).
\]
Take the smooth projective normalization. The deck involution is \((u,v)\mapsto(-u,-v)\). At a zero of \(A\), the local parameter upstairs can be chosen as \(u\) and the base parameter as \(y=uv\), where \(v\) is a unit; hence \(f\) is unramified there. The same holds at the zeros of \(B\). With even-degree polynomials there is no new ramification at infinity. Therefore \(f\) is a connected étale degree-two cover and
\[
  g(\widetilde C)=2\cdot3-1=5.
\]
The involutions flipping just one of \(u,v\) exhibit two further quotients
\[
  C_A:u^2=A(x),\qquad C_B:v^2=B(x).
\]

- If \(\deg A=2,\deg B=6\), then \(g(C_A)=0,g(C_B)=2\). The map \(\widetilde C\to C_A\simeq\mathbf P^1\) has degree two, so **\(\widetilde C\) remains hyperelliptic**. The Prym is \(J(C_B)\), up to its standard principal-polarization identification.
- If \(\deg A=\deg B=4\), both \(C_A,C_B\) are elliptic. The curve \(\widetilde C\) maps by degree two to an elliptic curve. It cannot simultaneously be hyperelliptic: two independent degree-two maps to a genus-one curve and to \(\mathbf P^1\) would give the Castelnuovo–Severi bound \(g(\widetilde C)\le 2(1)+2(0)+(2-1)(2-1)=3\), contradicting genus five. Nor can it have a trigonal map: the same bound with degrees \(2,3\) is \(g(\widetilde C)\le2+2=4\).

Consequently, for \(4+4\) the canonical embedding is a **complete intersection of three quadrics in \(\mathbf P^4\)**, and the canonical multiplication
\[
 \operatorname{Sym}^2 H^0(\widetilde C,K_{\widetilde C})
 \longrightarrow H^0(\widetilde C,2K_{\widetilde C})
\]
is surjective (\(15\to12\)), with a three-dimensional kernel. Nonhyperellipticity of this genus-five curve is automatic; it is therefore **not** evidence for an arithmetic contact saving.

### 2.1 Three explicit canonical quadrics for every \(4+4\) cover

Put
\[
 z_0=\frac{dx}{uv},\quad z_1=xz_0,\quad z_2=x^2z_0,\quad
 p=\frac{dx}{u}=v z_0,\quad q=\frac{dx}{v}=u z_0.
\]
These five forms span \(H^0(K_{\widetilde C})\).
For \(A(x)=\sum_{i=0}^4a_ix^i\), let
\[
 Q_A(z)=a_0z_0^2+a_1z_0z_1+a_2z_1^2+a_3z_1z_2+a_4z_2^2,
\]
and similarly for \(B\). On the conic \(z_0z_2=z_1^2\), we have \(Q_A=A(x)z_0^2\). The three canonical quadrics are
\[
 \boxed{z_0z_2-z_1^2=0,\quad p^2-Q_B(z)=0,\quad q^2-Q_A(z)=0.}
\]
They describe the smooth genus-five canonical curve. Smoothness follows from the disjoint, simple branch divisors of \(A,B\), including their unramified points above infinity. The quadrics form the genus-five canonical complete intersection, as their degree is \(2^3=8=2g-2\).

## 3. Compute the Prym codifferential, without a placeholder 'independent response'

For a smooth genus-three curve and nontrivial \(\eta\in J(C)[2]\), write
\[
 V_\eta=H^0(C,K_C\otimes\eta),\qquad \dim V_\eta=2.
\]
The étale Prym codifferential is the multiplication map
\[
 (d\mathcal P_3)^*:\operatorname{Sym}^2V_\eta\longrightarrow H^0(C,2K_C).
 \tag{3.1}
\]

At the hyperelliptic \(C\), denote \(h=dx/y\). There is a six-dimensional decomposition
\[
 H^0(C,2K_C)
 = \left\langle h^2,xh^2,x^2h^2,x^3h^2,x^4h^2\right\rangle
   \oplus \left\langle\frac{dx^2}{y}\right\rangle.
 \tag{3.2}
\]
The first summand is the image of \(\operatorname{Sym}^2H^0(K_C)\) (dimension five), while \(dx^2/y\) spans the **unique missing Petri quadratic** and the conormal to the hyperelliptic divisor in the smooth genus-three deformation space.

### 3.1 Even / \(4+4\): detects the *same* Petri normal

The anti-invariant 1-forms upstairs are
\[
 \alpha=\frac{dx}{u},\quad\beta=\frac{dx}{v}.
\]
Their invariant quadratic products descend to
\[
 \boxed{\alpha^2=B(x)h^2,\qquad
 \beta^2=A(x)h^2,\qquad
 \alpha\beta=\frac{dx^2}{y}.}\tag{3.3}
\]
The two pure squares lie in the old five-dimensional canonical-product space. The mixed product maps **nontrivially and exactly** to its missing one-dimensional quotient.

At the central fibre the principally polarized Prym is
\[
 P(C,\eta)\simeq E_A\times E_B
\]
with product polarization. The cotangent direction *normal* to the product locus in \(\mathcal A_2\) is the mixed summand \(H^0(K_{E_A})\otimes H^0(K_{E_B})\), represented by \(\alpha\beta\). By (3.3), its image in the base cotangent is precisely \(dx^2/y\), normal to the original hyperelliptic divisor.

The result is **transversality but not independence**.

On a sufficiently small smooth *framed* deformation chart of \((C,\eta)\), with a local equation \(\tau=0\) for the hyperelliptic/Petri divisor and a marked Prym off-diagonal period coordinate \(z_{\mathrm P}=0\) for the product locus, this proves
\[
 \boxed{z_{\mathrm P}=u_{\mathrm P}\,\tau,\qquad u_{\mathrm P}\in\widehat{\mathcal O}^{\times}.}\tag{3.4}
\]
The geometric equality of the two divisor loci agrees with the known identification of the *even* semicanonical Prym divisor with \(\mathcal P_3^{-1}(\mathcal A_1\times\mathcal A_1)\). The nonzero codifferential gives **order one** on a suitable framed chart, not merely equality of supports. Warning: the coarse Siegel moduli chart carries sign stabilizers, so an invariant modular form such as \(\chi_{10}\) can vanish to *twice* the off-diagonal order. Do not treat \(\chi_{10}\) itself as the coordinate \(z_{\mathrm P}\).

For an equal-characteristic-zero DVR arc \(\tau=\pi^N\) wholly within this smooth geometric chart and with the unit preserved, (3.4) gives \(\operatorname{ord}_\pi(z_{\mathrm P})=N\), **not a saving**. The comparison has **not** been proved uniformly integral at dyadic places, across bad reduction, or along the separating \(s=0\) boundary.

### 3.2 Odd / \(2+6\): no Prym normal response

If \(\deg A=2,\deg B=6\), the anti-invariant forms are \(\alpha=dx/v\) and \(\beta=x\,dx/v\). Consequently
\[
 \boxed{\alpha^2=A h^2,\qquad \alpha\beta=xA h^2,\qquad
 \beta^2=x^2A h^2.}\tag{3.5}
\]
All three lie in the **old** five-dimensional canonical product image. Thus the Prym codifferential's projection to the Petri quotient is zero. This cover is itself hyperelliptic and its Prym \(J(C_B)\) need not split. The original hyperelliptic normal is **invisible to the first-order Prym map** in this class. This matches the literature's dominance of the Prym map on the odd semicanonical locus.

These are statements about the deformation *normal*, not claims that the Prym moduli are constant along the hyperelliptic locus.

## 4. The original contact becomes a Prym genus-two separating-node thickness

The \(4+4\) Prym abelian surface at the central point is \(E_A\times E_B\); its product principal theta divisor is
\[
 (E_A\times\{0\})\ \cup\ (\{0\}\times E_B),
\]
a stable compact-type genus-two curve with one separating node.

Off the product locus the principally polarized Prym is the Jacobian of a smooth genus-two curve \(F_{\mathrm P}\). The local separating-node plumbing parameter \(q_{\mathrm P}\) of \(F_{\mathrm P}\) and the Prym off-diagonal period parameter \(z_{\mathrm P}\) have nonzero linear comparison (on a suitable framed complex analytic chart). Therefore combining the period/plumbing comparison with (3.4) gives
\[
 \boxed{q_{\mathrm P}=v_{\mathrm P}\,\tau,\qquad
 v_{\mathrm P}\text{ a local analytic unit}.}\tag{4.1}
\]
Hence the contact \(N\) has been **transported into the separating-node smoothing thickness** of a genus-two theta curve: \(v(q_{\mathrm P})=N\) whenever these analytic/framed comparisons extend as integral units over the DVR. The passage to that integral equality is a *separate, unproved arithmetic-model gate*; do not use the complex analytic formula to claim unconditional \(p\)-adic valuations.

This is a sharper reason the double-cover "rescue" does not automatically help: **Prym geometry detects the original depth but can repackage it as new compact-type thickness**.

Crucial nuance: \(\widetilde C\to C\) and the Prym abelian surface can have good reduction at a place where the *genus-two Prym theta curve* has a thick separating node. Compact-type separating thickness is invisible to the **toric monodromy** of its Jacobian; the latter can have good reduction. Thus no toric trace alone can control the new defect. The genus-two curve's node is **not** automatically a node of the genus-five cover.

The project's separate boundary normal form
\[
 \det\nu=u\,s^2\tau
\]
applies at a genus-two-plus-elliptic separating boundary. Equality (3.4) is an **interior smooth hyperelliptic** statement; extending it as an integral unit identity across \(s=0\), with the \(s^2\) factor, is **not** established. It would require actual admissible Prym covers, stable models, determinant-line comparison, and the metric anomaly. Conflating the two local charts would recreate the earlier false height transfers.

## 5. One completely explicit equation-level regression test

Take
\[
 A(x)=x^4-1,\qquad B(x)=x^4-x-1.
\]
They are squarefree and coprime. For the resulting genus-three hyperelliptic curve
\[
 C_0:\quad y^2=x^8-x^5-2x^4+x+1,
\]
the two elliptic quartics are nonisomorphic over \(\mathbb C\). Their \(j\)-invariants, via binary-quartic \(I,J\), are
\[
 j(E_A)=1728,\qquad j(E_B)=442368/283.
\]
The associated *actual genus-five canonical equations* are
\[
 \boxed{
 z_0z_2-z_1^2=0,\quad
 p^2-z_2^2+z_0z_1+z_0^2=0,\quad
 q^2-z_2^2+z_0^2=0.
 }\tag{5.1}
\]
Their smooth complete-intersection interpretation is supplied by the squarefree disjoint branch construction, not by a mere Hilbert-series dimension count.

The same central \(C_0\) can be inserted in the project's weighted transverse canonical deformation
\[
 C_t:\quad XZ-Y^2=tU,\qquad
 U^2=F_4(X,Y,Z),\tag{5.2}
\]
with
\[
 \boxed{F_4=Z^4-XYZ^2-2X^2Z^2+X^3Y+X^4.}
\]
Indeed \(F_4(1,x,x^2)=A(x)B(x)\). The relative degree-one canonical sections are \(X,Y,Z\) and the bicanonical multiplication sends the conic quadratic \(XZ-Y^2\) to \(tU\). Hence \(t\) is a *framed versal normal parameter* with first-order Petri vanishing; the hyperelliptic involution identifies \(t\) with \(-t\) on the unframed/coarse chart, so the coarse coordinate need not have order one. The nonzero Prym normal derivative makes \(z_{\mathrm P}=u(t)t\) in a compatible local analytic framing. This tests the proposed new signal **without choosing an abstract unknown deformation**.

The elementary computations were separately checked: \(\gcd(A,A')=\gcd(B,B')=\gcd(A,B)=1\), the quartic \(j\)-values above, and the conic substitution identity for \(F_4\). They are exact algebraic checks, not a Lean proof of the relative geometry.

## 6. The quantitative transfer **does** have a useful exact ledger; its signed gate remains missing

The user's criticism that no quantitative transfer exists should be sharpened. There **is** a bounded-degree, arithmetic-height comparison for Jacobians: for any connected étale double cover of a genus-three curve, the natural addition map
\[
 \varphi:J(C)\times P(C,\eta)\longrightarrow J(\widetilde C),
 \quad(a,b)\mapsto f^*a+b
\]
is an isogeny of degree \(2^{2g-1}=32\). Hence for normalized stable Faltings heights
\[
 h_F(J(\widetilde C))=h_F(J(C))+h_F(P)+e_{\rm iso},
 \qquad |e_{\rm iso}|\le\tfrac12\log32.\tag{6.1}
\]
Here the finite isogeny and its degree are geometric producers; the height inequality uses the standard Faltings isogeny estimate. Field extension needed to define \(\eta\) does **not** multiply the normalized stable heights.

Let
\[
 W_g=\bar\omega_{\rm Ar,g}^{\,2},\qquad
 T_g=D_g+\delta_{F,g},
\]
where \(D_g\) is *full stable thickness* and all invariants use compatible number-field normalizations. Write arithmetic Noether in the chosen genus-dependent convention as
\[
 12 h_F(J(X))=W_g+T_g-c_g,\tag{6.2}
\]
where \(c_g\) is a fixed metric-normalization constant depending only on \(g\); do not identify \(c_3\) and \(c_5\) without checking definitions.

Subtracting the two Noether formulas and using (6.1) gives the **exact signed transfer identity**
\[
 \boxed{W_3
 =W_5+(T_5-T_3)-12h_F(P)-12e_{\rm iso}-(c_5-c_3).}\tag{6.3}
\]
This is a valid numerical consequence of explicitly named standard geometric/arithmetic inputs, **not** a bound for the right-hand side.

For illustration, **if** an applicable genus-five inequality \(W_5\le3T_5+C_5\) were independently proved, then (6.3) would imply \(W_3\le3T_3+O(1)\) from the additional sufficient estimate
\[
 \boxed{T_5-T_3\le3h_F(P)+O(1).}\tag{6.4}
\]
The coefficient and sign are exact for this hypothetical *coefficient-three* transfer. Neither the genus-five estimate nor (6.4) is currently proved. The original genus-three Petri determinant argument does **not** furnish the genus-five inequality because its \(6\times6\) determinant disappears.

Thus (6.4), or a replacement that retains any slack in the genus-five theorem, is the concrete **global signed gate** of a covering descent. Calling it "a metric anomaly" without the ledger would be too vague; assuming (6.4) would hide the entire remaining mathematical difficulty.

## 7. All 35 channels: an exact discriminant product, but not a height saving

For monic \(F_8=\prod(x-a_i)\), let \(\mathfrak P\) be the 35 unordered balanced \(4+4\) partitions. Then
\[
 \boxed{
 \prod_{\{A,B\}\in\mathfrak P}
 \operatorname{Disc}(A)\operatorname{Disc}(B)
 =\operatorname{Disc}(F_8)^{15}.}\tag{7.1}
\]
Proof: for any unordered pair \(\{i,j\}\), it belongs to a common part of exactly \(\binom62=15\) balanced partitions. Thus its squared difference occurs 15 times on the left, which equals its exponent on the right.

This is an honest *all-channel, simultaneous* algebraic relation, not an independent normal direction. In particular polynomial discriminants are **not** automatically equal to stable minimal elliptic discriminants at primes of bad reduction, and the identity supplies no upper bound for elliptic archimedean modular norms or the missing signed Prym/Arakelov term. It is nevertheless a useful unit test for any future attempt to combine the 35 channels with a Ciani-type finite/archimedean budget.

## 8. Updated decision

**Closed at the smooth generic hyperelliptic point:**
1. Classification and genus of all 63 étale double covers.
2. The 35 balanced covers really have nonhyperelliptic, nontrigonal genus-five canonical geometry; the 28 unbalanced covers do not.
3. The explicit Prym codifferential detects exactly the old Petri normal in balanced cases and misses it in unbalanced cases. There is no new independent *first-order normal*.
4. The Prym genus-two theta curve can convert that same normal contact to compact-type separating thickness.
5. A fixed-degree isogeny yields an actual Hodge-height comparison and an exact signed Noether transfer ledger. The unproved item is (6.4), not the mere existence of a height identity.

**Open and not claimed solved:** uniform integral comparisons over bad primes and separating boundary, wild/dyadic corrections, genus-five BMY inequalities, signed Prym height/metric defect inequalities, and any non-circular global truncated-counting theorem. The 35 *tangential* elliptic moduli still hold possible arithmetic information, but using it would require a new explicit global estimate and cannot follow from first-order transversality.

**Recommended stop:** Do not launch a large degree-two-cover BMY formalization on the premise that Prym transversality removes hyperelliptic contact. Retain the small explicit (5.1)/(5.2) test and the exact global gate (6.4). Only reopen the route if someone proves a **signed quantitative compensation** using the 35 elliptic factors, or produces a genuinely distinct arithmetic invariant with a global height budget.

## References and repository cross-checks

- [Catanese, *General birationality and hyperelliptic theta divisors*, §5](https://link.springer.com/article/10.1007/s10231-024-01473-9): explicit factorization of hyperelliptic étale covers, canonical eigenspaces and criterion for the cover to remain hyperelliptic.
- [Lahoz et al., *Geometry of Prym semicanonical pencils and an application to cubic threefolds*, Corollary 3.2, §4](https://onlinelibrary.wiley.com/doi/full/10.1002/mana.202100631): even Prym semicanonical divisor is the inverse image of the theta-null/decomposable locus; odd divisor dominates \(\mathcal A_2\) for genus three.
- [Frediani, *Higher dimensional Shimura varieties in the Prym loci of ramified double covers*, equation (2.1)](https://onlinelibrary.wiley.com/doi/full/10.1002/mana.202100161): multiplication-map codifferential of the Prym map.
- [The existing Petri contact normal form](PETRI_CONTACT_NORMAL_FORM_2026-10-10.md): \(\det\nu=u s^2\tau\) **near the separating stable boundary**, subject to its stated geometric producer.
- [The actual smooth transverse canonical family and Abel–Jacobi calculations](MECHANISM_TANGENT_SEPARATION_2026-10-10.md): \(XZ-Y^2=tU\), \(U^2=F_4\), and the anti-invariant extra bicanonical direction.
- [Arakelov/admissible warning](ERRATUM_OMEGA_AR_VS_OMEGA_ADMISSIBLE.md), [corrected signed ledger](GENUS3_CORRECTED_UPPER_BOUND_2026-10-10.md), and [Prym common-cover realization obligations](PrymCoverResearch/FORMALIZATION.md).
