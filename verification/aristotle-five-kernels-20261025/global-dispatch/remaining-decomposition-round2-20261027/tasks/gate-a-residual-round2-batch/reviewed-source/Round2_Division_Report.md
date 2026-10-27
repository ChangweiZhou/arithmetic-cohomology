# Gate A residual round 2 — Part 4: higher division–theta multiplication

Kernel: `RequestProject/Round2Division.lean`, namespace `GateAKernels.Round2.Division`.

## Versions, build, hash, axioms
* Lean 4.28.0, Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). **Not** checked
  under the pinned Lean 4.32 toolchain; that needs a separate run.
* `lake build RequestProject.Round2Division` completes with no errors and no warnings. No `sorry`,
  `admit`, `axiom`, `unsafe` or `implemented_by`.
* SHA256 `9cbe54c04bfcbfb862e48dd748fc73175511290ad1961e9ad4770e5f72e20000`.
* Axioms: every theorem listed below depends only on `propext`, `Classical.choice`, `Quot.sound`.
* Reused (not changed): `GateATask1.theta`/`thetaOdd` (pinned \(\theta_q\), \(H_q\)), `ThetaTripleProduct.euler`
  (\(C_q\), \(\|C_q\|=1\)), `DivisionThetaMultiplication.Dmul`, `hasDerivAt_D_one`
  (\(D_q'(1)=C_q^3\)), `H_eq_sigma`, `D_eq_sigma`; `ThetaDuplication.theta_eq_zero_iff` (zero set of \(\theta_q\)).

Setting: \(K\) is any complete, nontrivially normed **ultrametric** field. Characteristic 0 is not needed for
the statements below.
\(X_q(t)=\sum_{m\in\mathbb Z}\frac{q^mt}{(1-q^mt)^2}-2s_1\), \(Y_q(t)=\sum_{m}\frac{(q^mt)^2}{(1-q^mt)^3}+s_1\),
\(s_1=\sum_{k\ge1}\frac{kq^k}{1-q^k}\) (definitions `Xq`, `Yq`, `s1`), and the standard model
\(y^2+xy=x^3+a_4x+a_6\), so \(\psi_2=2Y+X\) (Mathlib's `ψ₂ = 2Y + a₁X + a₃`, see
`DivisionThetaMultiplication.psi_two_eval`).

## 1. Checked: the genuine derivative \(tX_q'(t)=2Y_q(t)+X_q(t)\)
`hasDerivAt_Xq` : for \(0<\|q\|<1\), \(t\neq0\), \(q^mt\ne1\) for all \(m\in\mathbb Z\):
`HasDerivAt (Xq q) ((2 * Yq q t + Xq q t) / t) t`; `mul_deriv_Xq` : `t * deriv (Xq q) t = 2 Yq + Xq`.

The proof does **not** use a real or complex differentiation theorem:
* **Exact rational slope.** `xTerm_sub`: \(\frac{w_1}{(1-w_1)^2}-\frac{w_2}{(1-w_2)^2}=(w_1-w_2)\frac{1-w_1w_2}{(1-w_1)^2(1-w_2)^2}\),
  so \(X_q(s)-X_q(t)=(s-t)\,Q(s,t)\) with the explicit slope series \(Q\) (`slopeTerm`).
* **Explicit ultrametric radius.** `exists_radius`: there is an \(r>0\) with \(r\le\|t\|\) and
  \(r\|q\|^m\le\|1-q^mt\|\) for all \(m\). At most one \(m_0\) has \(\|q^{m_0}t\|=1\); for every other \(m\),
  \(\|1-q^mt\|=\max(1,\|q^mt\|)\). `norm_eq_on_ball`: on \(\|s-t\|<r\), \(\|s\|=\|t\|\) and
  \(\|1-q^ms\|=\|1-q^mt\|\) for **all** \(m\).
* **Summable uniform majorants** over \(\mathbb Z\), depending on \(t\) only (`summable_Bx_Bs`). They decay
  like \(\|q\|^{|m|}\). So \(Q(\cdot,t)\) is continuous on the ball (`continuousOn_tsum`), and the slope
  \(Q(s,t)\to Q(t,t)\).
* **Diagonal value.** `slopeTerm_diag`: \(t\,Q(t,t)\) summand \(=2\,\)`yTerm`\(+\)`xTerm`. The \(s_1\) terms cancel
  (`mul_tsum_slopeTerm_diag`).

## 2. Checked: the multiplied \(\psi_2\)/\(D\) identity by the diagonal limit
The supplied difference lemma is taken as an explicit hypothesis `DifferenceLemma q`, in exactly the
supplied multiplied form:
\(v(X_q(v)-X_q(u))\theta_q(-u)^2\theta_q(-v)^2=C_q^6\theta_q(-uv)\theta_q(-u/v)\) for \(u,v\notin q^{\mathbb Z}\).
It is used as the user-supplied lemma that need not be reproved, not as a multiplication theorem. A
numerical sanity check (complex \(q\), truncated series, scratch only, **not** a verification) agreed to
about 14 digits.

* `continuousAt_theta`: \(\theta_q\) is continuous at every \(z\ne0\). On \(\|w-z\|<\|z\|\) all term norms
  are those at \(z\).
* **`psi2_D_identity`**: for \(t\ne0\), \(t\notin q^{\mathbb Z}\):
  \[(2Y_q(t)+X_q(t))\,D_q(t)^4=-\,C_q^{9}\,t\,D_q(t^2).\]
  Proof: divide the difference lemma by \(v-u\) and let \(v\to u\) inside an explicit ultrametric ball,
  where the lemma applies. The left side tends to \(uX_q'(u)\theta_q(-u)^4\), using §1.
  On the right, \(\theta_q(-u/v)=\frac vu D_q(u/v)\) and \(D_q(u/v)=(u/v-1)\cdot\mathrm{slope}_1 D_q\), using
  \(D_q(1)=0\) and the proved \(D_q'(1)=C_q^3\). The identity is multiplied, so it holds where
  \(D_q(t^2)\) and \(\psi_2\) **both** vanish (e.g. \(t=-1\)). No \(\psi_2\neq0\) assumption is used.
* **`psi2_H_identity`** (\(t=u^2\), \(u^2\notin q^{\mathbb Z}\)):
  \(C_q^{9}H_q(u^2)=-\psi_2(X_q(u^2),Y_q(u^2))\,H_q(u)^4\). This is the \(n=2\) analogue, with sign \(-1\).

## 3. Checked: the Weierstrass three-term relation (no division by \(\psi_2\))
* `diff_H`: \((X_q(b^2)-X_q(a^2))H_q(a)^2H_q(b)^2=C_q^6H_q(ab)H_q(a/b)\) for \(a^2,b^2\notin q^{\mathbb Z}\).
* **`three_term_H`**: \(H(ab)H(a/b)H(c)^2+H(bc)H(b/c)H(a)^2+H(ca)H(c/a)H(b)^2=0\) for
  \(a^2,b^2,c^2\notin q^{\mathbb Z}\). It follows from the difference lemma and \(C_q\ne0\) alone.
  With \(a=u^m,b=u^n,c=u\) this is the elliptic-net relation for \(H_k=H_q(u^k)\).
* `thetaOdd_inv`: \(H_q(u^{-1})=-H_q(u)\). `thetaOdd_ne_zero`: \(H_q(u)\ne0\) for \(u^2\notin q^{\mathbb Z}\).
  `multiplication_n_one`: the case \(n=1\).
* **`W3_formula`**: \(C_q^{24}H_q(u^3)=\psi_2(P)^2\,(X_q(u^2)-X_q(u^4))\,H_q(u)^9\) for
  \(u^2,u^4\notin q^{\mathbb Z}\), where \(P=(X_q(u^2),Y_q(u^2))\).

## 4. The odd multiplication theorem: exact partial scope
Target: \(C_q^{3(n^2-1)}H_q(u^n)=\psi_n(X_q(u^2),Y_q(u^2))H_q(u)^{n^2}\) for odd \(n\) and \(u^2\notin q^{\mathbb Z}\).

**Proved:** \(n=1\); the \(n=2\) analogue (§2); and the full elliptic-net recurrence for
\(W_n=C_q^{3(n^2-1)}H_q(u^n)/H_q(u)^{n^2}\) at points where the \(u^{2k}\) involved avoid \(q^{\mathbb Z}\) (§3).
\(W\) is invariant under the quadratic rescaling, because the exponents in the relation are symmetric.

**Not proved (open input, isolated precisely):** the identification of the initial terms
\(W_3=\psi_3(P)\) and \(W_4=\psi_4(P)\), where \(P=(X_q(u^2),Y_q(u^2))\).
The checked `W3_formula` gives
\[W_3=\psi_2(P)^2\,\big(X_q(u^2)-X_q(u^4)\big)\]
for \(u^2,u^4\notin q^{\mathbb Z}\). So \(W_3=\psi_3(P)\) is the classical identity \(\psi_3=\psi_2^2(x(P)-x(2P))\). It
requires knowing that \(X_q(u^4)\) is the \(x\)-coordinate of \(2P\) on the standard model. So one needs:
* (a) the Weierstrass equation \(Y_q^2+X_qY_q=X_q^3+a_4X_q+a_6\) with Tate's \(a_4,a_6\). This is
  Tate's theorem, written proof in Silverman, *Advanced Topics*, V.3. It is **not** formalized here; a
  numerical scratch check agreed to about \(10^{-14}\), which is not a verification.
* (b) the duplication formula for \(X_q(u^4)\) in terms of \(P\), a consequence of (a) and the group law.

Given (a) and (b), the rest is standard. Both \(W_n\) and \(\psi_n(P)\) satisfy the same normalized
recurrences with \(W_1=1\), \(W_2=-\psi_2\), \(W_3,W_4\) matching, and the sign of \(W_2\) is absorbed into the
even-index convention. So they agree at every \(u\) with \(\psi_2(P)\neq0\) and \(u^{2k}\notin q^{\mathbb Z}\) for
all \(k\). The recurrence divides by \(\psi_2\) only at such generic points.

**Extension to all \(u^2\notin q^{\mathbb Z}\), including the common zero** (written argument):
* Both sides are continuous in \(u\) on the open set \(u^2\notin q^{\mathbb Z}\). \(H_q\) is continuous by
  `continuousAt_theta`. \(X_q\) and \(Y_q\) are continuous: \(X_q\) is differentiable by §1, and \(Y_q\) by
  the same majorants. \(\psi_n\) is a polynomial.
* The excluded set \(\{u:\exists k\ge1,\ u^{2k}\in q^{\mathbb Z}\}\cup\{\psi_2(P(u))=0\}\) is countable.
* Nonempty open subsets of a complete nontrivially normed field are uncountable.

So equality extends by density. This covers the 2-torsion point and the original common zero. Only
(a) and (b) remain genuinely unformalized. This is **not** a completed proof of the odd theorem.

## 5. Original consumer (unchanged, still conditional)
The consumer algebra \(r^{2\ell}=z^{2\ell}=q\), \(\tau^2=-1\), \(p_0=r^\ell\), \(v_j=\tau^\ell z^j\),
\(x_j=v_j/r^j\), \(P_j=(X_q(v_j^2),Y_q(v_j^2))\) is in `DivisionThetaMultiplication`
(`chart_value_tau_corrected`). It keeps Euler factors, \(\varepsilon=r^\ell/z^\ell\) and the residual
\(q^j\); it never sets \(r=z\) or \(P(x_j)=P_j\). It still takes the multiplication identity at \(v_j\) as a
named hypothesis, and §4 does not discharge it.

At \(j=0\), \(v_0^2=\tau^{2\ell}=-1\), so \(P_0\) is the nonzero 2-torsion point. There `psi2_H_identity`
holds with both sides \(0\), since \(H_q(-1)=-\theta_q(-1)=0\). Nothing here is native hJoint for the
original \(E\): no source, line or mark comparison is made.
