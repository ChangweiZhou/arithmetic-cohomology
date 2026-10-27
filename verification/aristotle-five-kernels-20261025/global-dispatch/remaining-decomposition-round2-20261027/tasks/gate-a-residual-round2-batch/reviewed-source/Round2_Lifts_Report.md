# Gate A residual round 2 — Part 3: two honest lifts on the same unsplit group

Kernel: `RequestProject/Round2Lifts.lean`, namespace `GateAKernels.Round2.Lifts`.

## Versions, build, hash, axioms
* Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). **Not** checked
  under Lean 4.32.
* `lake build RequestProject.Round2Lifts` completes with no errors or warnings. No
  `sorry`/`admit`/`axiom`/`unsafe`.
* SHA256 `5546780a6111714ea11e01a6f9e259875d30596e45952356742be98faae7d793`.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound` (several use only `propext`, `Quot.sound`).

## 1. Fixed \(N\), independent of any original identification
**Cyclic algebra [written].** Let \(Y\) be connected normal with \(\Gamma(\mathcal O_Y)=R\), \(L\) invertible, and
\(s\in\Gamma(L^{N})\) a nonzero Cartier section. Set
\[\mathcal A=\bigoplus_{0\le j<N}L^{-j}.\]
For \(i+j<N\), multiplication \(L^{-i}\otimes L^{-j}\to L^{-(i+j)}\) is the tensor product. For \(i+j\ge N\) it
lands in \(L^{-(i+j)}\) and wraps to \(L^{-(i+j-N)}\) by contraction with \(s\). The mark is the
degree-one summand \(L^{-1}\) together with \(s\).

Locally, with a frame \(e\) of \(L\) and \(s=\bar s\,e^{N}\), this is \(A[T]/(T^N-\bar s)\), with \(T\) the frame of
\(L^{-1}\). The kernel uses exactly this local form (`cycPoly`).

**Equivalence by extracting the degree-one summand [checked locally, written globally].**
* `extract`: a ring endomorphism, semilinear over \(g\) (\(\varphi\circ\mathrm{of}=\mathrm{of}\circ g\)),
  preserving the degree-one summand (\(T\mapsto cT\)), forces the power datum \(c^Ns=g\cdot s\). This needs
  `of` injective, which holds for \(N>0\) over a domain (`of_injective`).
* `liftHom`, `liftHom_of`, `liftHom_root`: conversely, every datum \(c^Ns=g\cdot s\) gives such a map.
* `liftHom_unique`: the map is unique.
* `liftHom_comp`: composition corresponds to \((c,g)(c',g')=(c\cdot g(c'),gg')\).

Globally, a grading-preserving marked isomorphism restricts to the degree-one summand, giving
\(\varphi:L^{-1}\cong L'^{-1}\) with \(\varphi^{\otimes N}(s)=s'\). The local uniqueness shows that the
restriction determines the isomorphism, so local pieces glue with no choices. This is an equivalence of
groupoids.

**\(N=1\) [checked].** \(\mathcal A=\mathcal O_Y\). `proj_injective_one`: for \(s\) a non-zero-divisor the
liftgroup injects into the base group. The degree-one factor is forced as \(c=g(s)/s\).

**Genuine graded-cover liftgroup [checked, trivialized line].** \(G\) acts on \(A\) by ring automorphisms:
the semilinear base action, coefficients and geometry together.
* `Lift N s` \(=\{(c,g)\in A^\times\rtimes G: c^Ns=g\cdot s\}\). It is a subgroup, with no chosen splitting
  and no supplied line action.
* `mem_ker_iff`: the kernel of `proj` is \(\mu_N(A)\), for \(s\) a non-zero-divisor.
* `mem_range_iff`: \(g\) lifts iff \(g\cdot s=c^Ns\) for a unit \(c\). This is the existence obstruction:
  the class of \(g(s)/s\) in \(A^\times/A^{\times N}\).
* `conj_kernel`: \((1,g)(\zeta,1)(1,g)^{-1}=(g\cdot\zeta,1)\), so the kernel is **not central** when the
  coefficients act cyclotomically.

**[written] Nontrivial \(L\).** \(\mathrm{Lift}=\{(g,\varphi):\varphi:g^*L\cong L,\ \varphi^{N}(g^*s)=s\}\). The
obstruction has two layers:
* first, \([g^*L]=[L]\) in \(\mathrm{Pic}\);
* then, for any \(\varphi_0\), \(\varphi_0^N(g^*s)=u\,s\) with \(u\in R^\times\). The class
  \([u]\in R^\times/R^{\times N}\) is independent of \(\varphi_0\), since changing \(\varphi_0\) by \(r\) multiplies
  \(u\) by \(r^N\).

The kernel is \(\mu_N(R)\), because \(\operatorname{Aut}L=R^\times\) for connected normal \(Y\).

## 2. Correct base, line and section; the splitting obstruction
[written]
* **Naive pullback is split.** On the level-\(N\) chain \(Y_N\), \(\pi^*L_1=L_N^{N}\) via the frames, and
  normalized \(\tau_N\) satisfies \(\tau_N^N=\pi^*\tau_1\) (Part 2). Each \(\zeta\tau_N\), \(\zeta\in\mu_N\), gives
  an algebra map \(\bigoplus L_N^{-j}\to\mathcal O\). Where \(\tau_N\) is invertible (the generic fibre: the
  divisor is vertical) and \(N\) is invertible, these give
  \(\bigoplus L_N^{-j}\cong\prod_{\mu_N}\mathcal O\). So the naive pulled-back cyclic algebra is **split**
  and is not a connected cover. We do not identify it with one.
* **The genuine connected cover** is \(Y_N\to Y_1\) (\(x_1=x_N^N\), \(y_1=y_N^N\)). Over the étale locus it is
  a \(\mu_N\)-torsor. Its correct cyclic-algebra presentation over the base \(Y_1\) uses:
  * the **line** \(\mathcal L:=(\mathcal A_1)^{-1}\), where \(\mathcal A_1\) is the degree-one eigensheaf for the
    deck \(\mu_N\);
  * the **section** \(s\) given by multiplication \(\mathcal A_1^{\otimes N}\to\mathcal O\).

  This is tautological and needs no choice. \(L_N\) itself does not descend to \(Y_1\): an \(N\)-th root of
  \(L_1\) on \(Y_1\) would need multiplicities \(i^2v/(2N)\) on \(Y_1\).
* **Flagged missing comparison.** One needs an isomorphism between \(\mathcal A_1\), pulled back to \(Y_N\),
  and the toric line \(T_N^{-1}\) (or \(L_N^{-1}\) with doubled grading), compatible with \(\beta\) and with the
  marks. Only this would let the Part 2 sections act as degree-one data of the genuine cover. It requires
  the Part 1 comparison of the formal chain covers with the genuine finite étale covers of the
  original curve, which is not completed. So it is **open**.

## 3. Full base action with coefficients \(\sigma\) and geometric deck \(\delta\)
With \(q_N\mapsto\zeta q_N\), \(x_i\mapsto\delta\zeta^ix_i\), \(y_i\mapsto\delta^{-1}\zeta^{1-i}y_i\), all checked in any
commutative group:
* `node_compat`: \(x_iy_i\mapsto\zeta\,x_iy_i\), consistent with \(x_iy_i=q_N\).
* `multiplier_pos`, `multiplier_neg`: both local equations transform by \(\zeta^{1+i-i^2}\delta^{-(2i+1)}\).
* `forced_mul_multiplier`: the forced line factor is \(c_i=\zeta^{i^2-i-1}\delta^{2i+1}\).
* `forced_ratio`: \(c_{i+1}=c_i\,\delta^2\zeta^{2i}\). `forced_ratio_T2`: this equals \((\delta\zeta^i)^2\), the
  square of the degree-one toric ratio, matching \(T_N^2\).
* `glue_condition`: the section-preserving factors \(c_i=f_i/\rho(f_i)\) satisfy the overlap condition
  \(c_{i+1}g_i=\rho(g_i)c_i\) for the transition \(f_i=g_if_{i+1}\). So they **glue** to a semilinear line
  isomorphism.
* `canonical_cocycle`, `forced_cocycle`: group law \(c(hh')=c(h)\,\sigma_h(c(h'))\) for
  \((\zeta,\delta)(\zeta',\delta')=(\zeta\sigma(\zeta'),\delta\sigma(\delta'))\). `forced_inv`: the inverse.
* `canonical_power_compat`: compatibility with the power maps \(\beta\), when \(f_N^{d}=\beta(f_M)\) and the
  action commutes with \(\beta\).

\(\delta\) is kept throughout and never set to \(1\). The parameters \((\zeta,\delta)\) of an element are inputs:
\(\zeta=\sigma(q_N)/q_N\), and \(\delta\) is the deck parameter. Deriving them from the actual root/isogeny
cover of the original curve is part of the open comparison (§5).

## 4. Two lifts on the same liftgroup and their ratio
* **Inherited (graded-cover) action:** an element \((c,g)\) of the liftgroup acts on the degree-one
  summand by \(c\), and on \(L_N=T_N^2\) by the square of the degree-one factors.
* **Canonical action:** preserves the Cartier section \(\tau_N\), with factors \(c_i\) from §3.

These are separate constructions.
* [checked + written] The ratio \(a_N(h)\) is a **global unit**. Both families glue with the same
  adjacent ratio \(\delta^2\zeta^{2i}\) (`forced_ratio`, `forced_ratio_T2`), so their quotient is constant in
  \(i\) on the connected chain.
* [checked] `ratio_cocycle`: \(a_N\) is a semilinear cocycle. `ratio_power_compat`: \(a_N^{N/M}=a_M\)
  follows from the power compatibility of both actions.
* [checked] **`ratio_power_law`**: with \(a_N^{N/M}=a_M\) and \(a_1=\chi\), we get \(a_N(h)^N=\chi(\mathrm{proj}\,h)\).
  `ratio_mu2N`: \(a_N\in\mu_{2N}\) when \(\chi^2=1\). `ratio_muN_ker`: \(a_N\in\mu_N\) on \(\ker\chi\).
* [checked] **`forced_baseline`**: for \(\zeta=\varepsilon\), \(\delta=\alpha_0\), \(\varepsilon^2=\alpha_0^2=1\), every forced
  factor equals \(\varepsilon\alpha_0=\chi\). This is the half-period sign, kept, not set to \(1\).

**Premises identified as missing (not manufactured):**
* (P1) The power compatibility of the inherited actions requires the liftgroup elements to form an
  inverse system along \(\beta\), the "compatible inverse group". This holds for the inverse limit of the
  `Lift` groups under the maps induced by `liftHom_comp`. Its identification with the original group is
  open.
* (P2) \(a_1=\chi\) requires that the inherited level-1 action is the frame-preserving toric action. Then
  `forced_baseline` gives the ratio \(\chi\). This premise is an identification of the original level-1
  line action and is not derived here.

The second lift is never declared equal to the first.

## 5. The original \(H\)
The original \(H\) is the doubled subgroup of the original tempered fundamental group in the kernel of its
graph character, acting through its fibre functor. Its comparison with the liftgroup above requires:
* the genuine marked covers of Part 1;
* the graded / degree-one comparison of §2.

Part 1 is incomplete at the level of formal models (see the Cover report), so **this comparison is left
open**. We do not redefine \(H\), assume \(H\to(\sigma,\delta)\), assume a line action, or assume model or mark
identities. No canonical original \(E\) follows.
