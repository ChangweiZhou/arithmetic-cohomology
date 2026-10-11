# Néron–stable-Hodge comparison and the dyadic Klein-four sandwich

**Date:** 10 October 2026. **Scope:** the rational double-conic genus-three pencil; not the full genus-three BMY claim. This is a paper-level proof that invokes standard Néron/Picard theorems. The accompanying Lean file verifies the *integral linear-algebra consequence* once the geometric norm maps and the comparison are supplied; it is **not** a Lean formalization of Raynaud's/Cais's theorems.

## Theorem (non-analytic dyadic input)

Let \(a=u/v\in\mathbf Q^\times\), \(\gcd(u,v)=1\), \(v>0\), and
\[
C_a:\ (XZ-Y^2)^2=a^2(X^4+Z^4).
\]
Fix the ordered residue differentials on \(X=1\)
\[
\eta=\frac{dy}{2w-4az^3}=\frac{dz}{4yw},\qquad
(\alpha_X,\alpha_Y,\alpha_Z)=(\eta,y\eta,z\eta),\qquad
 e=\alpha_X\wedge\alpha_Y\wedge\alpha_Z,
\]
where \(y^2=z-aw\) and \(w^2=1+z^4\). Let \(\kappa_2(a)\) be the normalized order of \(e\) in the *actual stable Hodge lattice* above 2, minus \(v_2(v)\log2\), with that fixed frame.

Then there exists \(\theta(a)\in[0,3]\) such that
\[
\boxed{\ \frac{\kappa_2(a)}{\log2}=
\begin{cases}-\frac{11}{2}+\theta(a),&v_2(a)\ge0,\\-6+\theta(a),&v_2(a)<0,\end{cases}\quad 0\le\theta(a)\le3.\ }
\]
Consequently \(-6\log2\le\kappa_2(a)\le-\tfrac52\log2\), independently of \(a\). The proof does not determine \(\theta(a)\) exactly.

### 1. Geometric input: a semistable curve and its Néron differential lattice

Choose one finite extension \(K/\mathbf Q_2\) over which the stable reduction theorem gives a stable model of \(C_a\), all three elliptic quotients have good reduction, and any needed quotient basepoints are rational. Put \(R=\mathcal O_K\) and \(e_K=v_K(2)\), where \(v_K\) takes integer values. Take a **regular semistable resolution** \(\mathcal X\to\operatorname{Spec}R\) of the stable model; contracting the rational exceptional chains does not alter \(H^0(\omega)\). Let \(J=\operatorname{Jac}(C_a)\), with Néron model \(\mathcal J/R\).

The identification of integral lattices is canonical:
\[
\tag{NH}\boxed{\ H^0(\mathcal X,\omega_{\mathcal X/R})
 \simeq H^0(\mathcal J,\Omega^1_{\mathcal J/R})_{\mathrm{inv}}.\ }
\]
Its proof requires geometry, **not** an abstract rank-three module. Raynaud identifies \(\operatorname{Pic}^0_{\mathcal X/R}\) with \(\mathcal J^0\), since the model is regular with reduced connected fibers over a DVR with perfect residue field. The Lie algebra of \(\operatorname{Pic}^0\) is \(R^1 f_*\mathcal O_{\mathcal X}\), and relative Grothendieck duality gives \((R^1f_*\mathcal O_{\mathcal X})^\vee\simeq f_*\omega_{\mathcal X/R}\). Evaluating invariant differentials at the identity gives the dual of \(\operatorname{Lie}(\mathcal J^0)\), yielding (NH) as an integral isomorphism; it agrees with the usual Jacobian/curve differential identification over \(K\). This compatibility is important for the specific residue frame, not only the isomorphism class of the abstract lattice.

Primary precise references: Bryden Cais, *Canonical extensions of Néron models of Jacobians*, Algebra & Number Theory **4** (2010), Theorem 1.1 (Raynaud) and Theorem 1.2 (comparison with \(f_*\omega\)); <https://msp.org/ant/2010/4-2/ant-v4-n2-p01-s.pdf>. Raynaud's original Jacobian/Néron comparison is also discussed in Bosch–Lütkebohmert–Raynaud, *Néron Models*, §§9.5, 9.7. For the special fiber with nodes of thickness \(n>1\), passing to the regular semistable resolution avoids incorrectly assuming the stable surface itself regular.

### 2. Three actual elliptic quotient maps, not hypothetical summands

The automorphisms \(\tau:(X,Y,Z)\mapsto(X,-Y,Z)\), \(\sigma:(X,Y,Z)\mapsto(Z,Y,X)\) commute. There are three genus-one quotients:
\[
Q_0:\quad w^2=1+z^4,\qquad \beta_0=\frac{dz}{2w},
\]
\[
\begin{aligned}
 t_-&=(1+z)/y,&r_-&=-[w+2a(1+z+z^2)]/y^2,\\
 t_+&=(1-z)/y,&r_+&=[w-2a(1-z+z^2)]/y^2;
\end{aligned}
\]
\[
Q_-:\ r_-^2=(1+2a^2)t_-^4-4t_-^2+2,\quad
Q_+:\ r_+^2=(1+2a^2)t_+^4+4t_+^2+2,
\qquad \beta_\pm=dt_\pm/(2r_\pm).
\]
The three quotient maps are degree two, with deck involutions \(\tau,\sigma,\tau\sigma\). Direct differentiation in \(K(C_a)\) gives
\[
\tag{Q} f_0^*\beta_0=2\alpha_Y,\qquad
 f_-^*\beta_- =\alpha_X-\alpha_Z,\qquad
 f_+^*\beta_+=-\alpha_X-\alpha_Z.
\]
Thus the wedge of the *actual differential pullbacks* satisfies
\[
\tag{det}\boxed{f_0^*\beta_0\wedge f_-^*\beta_-\wedge f_+^*\beta_+=4e.}
\]
The rational identities for \(Q_\pm\) and (Q) are checked by the attached exact SymPy quotient-ring script; it is an algebraic check only.

### 3. The maps really extend integrally: no curve-map extension is needed

Let \(E_i=\operatorname{Jac}(Q_i)\) and identify each with \(Q_i\) after the chosen extension. The generic curve maps give **actual** homomorphisms of abelian varieties
\[
 j_i=f_i^*:E_i\longrightarrow J,
\qquad n_i=\operatorname{Nm}_{f_i}:J\longrightarrow E_i.
\]
By the Néron mapping property *both homomorphisms extend uniquely* to homomorphisms of smooth group schemes
\[
\mathcal j_i:\mathcal E_i\longrightarrow\mathcal J,
\qquad\mathcal n_i:\mathcal J\longrightarrow\mathcal E_i.
\]
The differential functor is contravariant. Hence the **correct orientations** on invariant differentials are
\[
 P_i=\mathcal n_i^*:H_i\longrightarrow\Lambda,\qquad
 T_i=\mathcal j_i^*:\Lambda\longrightarrow H_i,
\]
where \(H_i=H^0(\mathcal E_i,\Omega^1)_{\rm inv}\) and \(\Lambda=H^0(\mathcal J,\Omega^1)_{\rm inv}\). In particular \(P_i\) is the geometric \(f_i^*\) on generic differentials via (NH), and \(T_i\) is the geometric trace. Both maps are **integral** by functoriality of invariant differentials on smooth \(R\)-group schemes. This completely bypasses a nontrivial extension of \(f_i\) to morphisms between singular curve models and avoids illicit division by 2.

For a quadratic Galois cover, the Jacobian relation is \(j_i\circ n_i=1+\iota_i\), where \(\iota_i\) is the corresponding involution. Pulling differential forms back reverses the order, so
\[
\tag{NT} P_0T_0=1+\tau^*,\quad P_-T_-=1+\sigma^*,\quad P_+T_+=1+(\tau\sigma)^*.
\]
The quotient \(C_a/(\mathbb Z/2)^2\) has genus 0. In characteristic zero, the invariant Hodge subspace is zero, equivalently
\(1+\tau^*+\sigma^*+(\tau\sigma)^*=0\).
This can also be verified **without invariant-theory abstractions** in the specific residue basis: \(\tau^*(\alpha_X,\alpha_Y,\alpha_Z)=(-\alpha_X,\alpha_Y,-\alpha_Z)\) and \(\sigma^*(\alpha_X,\alpha_Y,\alpha_Z)=(-\alpha_Z,-\alpha_Y,-\alpha_X)\). Their four-term sum is zero over \(K\), hence, because \(\Lambda\) is a torsion-free \(R\)-lattice, it is zero over \(R\). Consequently,
\[
\tag{2}\boxed{P_0T_0+P_-T_-+P_+T_+=2\,\mathrm{id}_\Lambda.}
\]

### 4. The exact integral lattice sandwich

Define \(B=P_0H_0+P_-H_-+P_+H_+\subseteq\Lambda\). The inclusion \(B\subseteq\Lambda\) is immediate from the **actual Néron morphisms**, and (2) gives \(2\Lambda\subseteq B\). The quotient \(\Lambda/B\) is annihilated by 2. Since \(\Lambda\) is a free rank-three module over the DVR \(R\),
\[
\tag{S}\boxed{2\Lambda\subseteq B\subseteq\Lambda,\qquad
0\le\operatorname{length}_R(\Lambda/B)\le3e_K.}
\]
Set \(\theta(a)=\operatorname{length}_R(\Lambda/B)/e_K\in[0,3]\). This is an *integral lattice* assertion, not a rational decomposition via idempotents \((1+\iota)/2\).

### 5. Elliptic discriminants with their correct sign

Each quartic admits a cubic model of differential \(\pm\beta_i\): for \(r^2=At^4+Bt^2+C\) with \(C=c^2\), put \(x=2c(r+c)/t^2+B\) and \(y_E=2cx/t\), obtaining
\[
y_E^2=x^3-2Bx^2+(B^2-4AC)x,\qquad \frac{dx}{2y_E}=-\frac{dt}{2r}.
\]
Its discriminant is \(256AC(B^2-4AC)^2\). In particular
\[
\begin{aligned}
 E_0:&\quad y_E^2=x^3-4x,\quad \Delta_0=2^{12},\quad v_2(j_0)=6,\\
 E_\pm:&\quad \Delta_\pm=2^{15}(1+2a^2)(1-2a^2)^2,\\
 &j_\pm=2^6\frac{(5+6a^2)^3}{(1+2a^2)(1-2a^2)^2},\quad v_2(j_\pm)=6.
\end{aligned}
\]
All three have potentially good reduction over a finite extension. On a good elliptic model with generator \(\mu_i\), if \(\beta_i=c_i\mu_i\), invariance of \(\Delta\beta^{12}\) yields the **negative sign**
\[
\tag{disc} d_i:=\frac{v_K(c_i)}{e_K}=-\frac{v_2(\Delta_i)}{12}.
\]
Thus \(d_0=-1\) and
\[
d_-=d_+=\begin{cases}-5/4,&v_2(a)\ge0,\\-3/2+k/2,&v_2(a)=-k<0.\end{cases}
\]
No discriminant here is being substituted for the genus-three stable node thickness.

### 6. Reconciliation of the fixed residue frame with the stable lattice

The three good-model differentials \(\mu_i\) generate \(B\) after pullback. From (det) and \(\beta_i=c_i\mu_i\), their wedge is \(4e/(c_0c_-c_+)\). By the standard DVR determinant/length formula,
\[
\tag{index} d_C(e)=d_0+d_-+d_++\theta(a)-2.
\]
Because the Hodge/Picard/Néron comparison (NH) is **integral**, this \(d_C(e)\) is the actual stable Hodge order, not a candidate lattice index. If \(v_2(a)\ge0\), (index) gives \(d_C(e)=-11/2+\theta\). If \(v_2(a)=-k<0\), it gives \(d_C(e)=k-6+\theta\); the previously accounted-for denominator order \(v_2(v)=k\) cancels exactly. This proves the theorem.

## Consequence and scope

Together with the **separately established** uniform complex Hodge-norm lower bound and the odd-place thickness lemma, the upper bound on \(\kappa_2\) closes the non-analytic dyadic factor in the double-conic height estimate. A genus-dependent lower bound for the **genuine** Faltings delta (Wilms) then closes the rational-pencil thickness inequality at paper level, with the prior assumptions and normalizations. Neither this note nor its Lean code proves the general genus-three arithmetic BMY statement.

### Formalization audit

- **Proved in Lean by the new source (assuming it compiles):** the exact `two • Λ` inclusion into the submodule generated by three integral linear maps, from explicit trace/norm and Klein-four identities; a concrete coordinate check of the character sum.
- **NOT yet kernel-checked in Lean:** Néron models, the extension of the three Jacobian maps by their universal mapping property, the integral invariant-differential/Picard–dualizing comparison, the generic-fibre comparison with the fixed residue basis, and the DVR length bound for \(\Lambda/B\). These are invoked as established geometric theorems in the paper argument, not new Lean `axiom`s or silently modeled as a generic matrix lemma.
- **Exact script:** polynomial quotient equations and differential pullbacks, no Lean/Picard geometry.

These distinctions prevent confusing a valid paper proof with a completed end-to-end Lean formalization.
