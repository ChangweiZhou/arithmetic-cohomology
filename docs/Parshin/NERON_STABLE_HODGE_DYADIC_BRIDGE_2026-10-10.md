# Dyadic Néron–stable-Hodge bridge: geometric proof and Lean boundary

Date: 2026-10-10. Target: **rational double-conic pencil only**, not general genus-three arithmetic BMY. Branch base: codex/parshin-ramification at c557f3c.

## Actual geometric theorem (paper-level, invoking Raynaud/Cais)

For \(\displaystyle C_a:(XZ-Y^2)^2=a^2(X^4+Z^4)\), \(a=u/v\in\mathbf Q^\times\), choose a common finite \(K/\mathbf Q_2\) over which \(C_a\) is semistable and its three genus-one quotients \(Q_0,Q_-,Q_+\) have good reduction. Write \(R=\mathcal O_K\), \(\mathcal J\) for the Néron model of \(J=\operatorname{Jac}C_a\), \(\mathcal E_i\) for the good elliptic models, and
\[
  \Lambda=H^0(\mathcal J,\Omega^1_{\mathcal J/R})_{\rm inv},
  \quad H_i=H^0(\mathcal E_i,\Omega^1_{\mathcal E_i/R})_{\rm inv}.
\]
Raynaud's relative Picard comparison and Grothendieck duality identify
\[
  \Lambda\simeq H^0(\mathcal X,\omega_{\mathcal X/R})
\]
**integrally**, for a regular semistable resolution \(\mathcal X\) of the stable curve model. This comparison agrees with curve/Jacobian invariant differentials on the generic fibre. This is the needed **actual stable Hodge lattice**, not the abstract module of an algebraic toy model.

**Reference:** Bryden Cais, *Canonical extensions of Néron models of Jacobians*, Algebra & Number Theory 4 (2010), Theorems 1.1 (Raynaud) and 1.2, https://msp.org/ant/2010/4-2/ant-v4-n2-p01-s.pdf . See also Bosch–Lütkebohmert–Raynaud, *Néron Models*, §§9.5, 9.7.

The actual degree-two quotient maps induce Jacobian homomorphisms \(j_i=f_i^*:E_i\to J\), \(n_i=\operatorname{Nm}_{f_i}:J\to E_i\). The Néron mapping property extends them uniquely to \(\mathcal j_i,\mathcal n_i\). On invariant differentials, the **direction must be**
\[
  P_i=\mathcal n_i^*:H_i\longrightarrow\Lambda,\qquad
  T_i=\mathcal j_i^*:\Lambda\longrightarrow H_i.
\]
Both maps are integral; extending the potentially singular curve maps is unnecessary. For the involutions \(\tau:(X,Y,Z)\mapsto(X,-Y,Z)\), \(\sigma:(X,Y,Z)\mapsto(Z,Y,X)\), the norm/pullback identities are
\[
  P_0T_0=1+\tau^*,\quad P_-T_-=1+\sigma^*,\quad
  P_+T_+=1+(\tau\sigma)^*.
\]
The residue basis \((\eta,y\eta,z\eta)\), with \(\eta=dz/(4yw)\) and \(y^2=z-aw,w^2=1+z^4\), yields
\[
  \tau^*(\alpha_X,\alpha_Y,\alpha_Z)=(-\alpha_X,\alpha_Y,-\alpha_Z),\quad
  \sigma^*(\alpha_X,\alpha_Y,\alpha_Z)=(-\alpha_Z,-\alpha_Y,-\alpha_X).
\]
Consequently \(1+\tau^*+\sigma^*+(\tau\sigma)^*=0\) over the generic field; torsion-freeness extends it integrally, so
\[
\boxed{P_0T_0+P_-T_-+P_+T_+=2\,\mathrm{id}_{\Lambda}.}
\]
For \(B=\sum_iP_i(H_i)\) this proves the **actual lattice sandwich**
\[
  \boxed{2\Lambda\subseteq B\subseteq\Lambda},\qquad
  0\le \theta:=\frac{\operatorname{length}_R(\Lambda/B)}{v_R(2)}\le3.
\]
No division by 2 or implicit integral character projector occurs.

## Explicit residue and elliptic computations

The quotient forms are:
\[
Q_0:w^2=1+z^4,\quad\beta_0=dz/(2w),
\]
\[
t_-=(1+z)/y,\quad r_-=-[w+2a(1+z+z^2)]/y^2,\quad
Q_-:r_-^2=(1+2a^2)t_-^4-4t_-^2+2,
\]
\[
t_+=(1-z)/y,\quad r_+=[w-2a(1-z+z^2)]/y^2,\quad
Q_+:r_+^2=(1+2a^2)t_+^4+4t_+^2+2.
\]
The three actual pullbacks satisfy
\[
f_0^*\beta_0=2\alpha_Y,\quad f_-^*\beta_-=\alpha_X-\alpha_Z,\quad
f_+^*\beta_+=-\alpha_X-\alpha_Z;
\quad f_0^*\beta_0\wedge f_-^*\beta_-\wedge f_+^*\beta_+=4e.
\]
The quotients have elliptic cubic discriminants
\[
\Delta_0=2^{12},\quad
\Delta_\pm=2^{15}(1+2a^2)(1-2a^2)^2,\quad
v_2(j_i)=6.
\]
Thus they acquire good reduction after a finite extension. Writing \(\beta_i=c_i\mu_i\) in a good elliptic Hodge generator, \(\operatorname{ord}(c_i)/v_R(2)=-v_2(\Delta_i)/12\); the **negative sign** is essential. With \(v_2(a)=-k<0\), the orders are
\[
d_0=-1,\quad d_\pm=
\begin{cases}-5/4,&v_2(a)\ge0,\\-3/2+k/2,&v_2(a)=-k<0.\end{cases}
\]
The determinant/length identity gives \(d_C(e)=d_0+d_-+d_++\theta-2\).
Hence for the **actual** stable Hodge correction,
\[
\boxed{\frac{\kappa_2(a)}{\log2}=
\begin{cases}
-11/2+\theta,&v_2(a)\ge0,\\
-6+\theta,&v_2(a)<0,
\end{cases}\qquad 0\le\theta\le3,}
\]
so \(-6\log2\le\kappa_2(a)\le-(5/2)\log2\). This completes the non-analytic dyadic bound *on paper*, citing established geometric theorems.

## Lean provenance and remaining work

Added module: **RequestProject/Parshin/DoubleConicNeron/IntegralSandwich.lean**.
It contains the algebraic integral norm identity, the 2-image submodule inclusion, and the **explicit** Klein-four character calculation. It is not an end-to-end geometric Lean formalization: its data record includes the integral maps and norm identities as fields to be instantiated, and Mathlib currently lacks a ready-made Néron/Jacobian semistable-dualizing API. **No new Lean axiom or sorry should be silently inserted to bypass this gap.**

Remaining kernel-checked geometry is precise: construct the Jacobian and its Néron model, extend the three norm/pullback morphisms, prove their invariant-differential functoriality, formalize the Raynaud/Cais + Grothendieck duality comparison with the actual stable Hodge module, and prove the base-change identification with the specified residue frame. The paper theorem imports exactly these classical facts; it does not claim Lean has verified them.

Exact symbolic checker for quotient relations and differential pullbacks is delivered separately in the conversation. No claim of a successful \`lake build\` is made without a matching CI receipt.