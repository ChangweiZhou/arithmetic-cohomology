# Genus-three iteration XI: the missing constant CM Prym and the local-symmetry mechanism

**Date:** 2026-10-08  
**Main object:** `C_z : w^4 = 4x^3 + (x+z)^2`, `z ≠ 0, 1/27`.  
**Scope:** An explicit mathematical proof of geometric Prym rigidity and bounded-degree Jacobian splitting, reproducible symbolic/finite-field diagnostics, and a sharpened *conditional* arithmetic Noether prediction. No Lean or complete stable-model certificate is claimed.

## 1. New theorem: the Prym factor is constant, unpolarized

Let `E_z` denote the elliptic quotient `y=w²`, with equation `E_z: y²=4x³+(x+z)²`, and `π:C_z→E_z` the ramified degree-two map. Let `P_z=ker(Nm_π)^0` be its Prym abelian surface. Over `C`, the holomorphic differentials of `C_z` are

\[
\omega_0=dx/w^3,\qquad \omega_1=x\,dx/w^3,\qquad \omega_2=dx/w^2.
\]

The automorphism `σ:(x,w)↦(x,iw)` has eigenvalues `(i,i,-1)` on these forms. The last differential is pulled back from `E_z`; the first two span `H⁰(P_z,Ω¹)` via the standard Prym eigenspace identification. The derivative of `σ|P_z` is therefore the scalar `i` on its two-dimensional complex tangent space. Since `σ²=[−1]` on `P_z`, its period lattice `Λ_z⊂C²` is a torsion-free rank-two module over `Z[i]`. Since `Z[i]` is a PID, `Λ_z` admits a basis over `Z[i]`; because it is a full discrete lattice in `C²`, that basis is complex-linearly independent. Consequently

\[
\boxed{P_z(C)\simeq (C/(Z+iZ))^2 = E_{1728}(C)^2}
\]

as **unpolarized** complex abelian varieties. The isomorphism descends to `Qbar` (although the descent field / twists can depend on `z`). This uses the *actual character dimensions of our explicit forms*, not an externally conjectured Prym decomposition. The induced Prym polarization need not be the product polarization; the statement does not claim a polarized isomorphism.

Since `π` is a **ramified** double cover, `π*:E_z→J(C_z)` is injective and the norm kernel is connected. The map `E_z×P_z→J(C_z)` given by addition is an isogeny with kernel isomorphic to `E_z[2]`; its degree is four. Therefore over `Qbar`

\[
\boxed{J(C_z)\ \xleftarrow{\;\deg 4\;}\ E_z\times E_{1728}^2.}
\]

In the standard *stable* Faltings-height normalization, the classical Faltings–Raynaud degree-of-isogeny estimate yields

\[
\boxed{|h_F(J(C_z))-h_F(E_z)-2h_F(E_{1728})|\le\log 2.}
\]

The genus-three Hodge/Faltings height of `C_z`, with matching standard norm conventions, is that of its Jacobian (up to any fixed normalization constant, independent of `z`). Thus this gives a **uniform height comparison for the entire family** without constructing the stable Hodge lattice by the chart method used in iteration X. This is a substantive reduction: only the elliptic quotient varies.

### Generalization supported by the same proof

For **any** separable cubic `f(x)` over a characteristic-zero algebraically closed field, the smooth genus-three cyclic quartic `w^4=f(x)` has a double-cover quotient `y²=f(x)`, and the identical differential/eigenvalue argument shows its Prym is geometrically `E_{1728}²`. The corresponding Jacobian admits a degree-four isogeny from this varying elliptic quotient times the fixed CM square. This conclusion is specific to the exponent-four cover and its `(2,0)` CM eigensignature, **not** a general assertion about Pryms.

## 2. Arithmetic check: the elliptic j-height determines the Hodge slope

The elliptic quotient invariants are

\[
\Delta(E_z)=z^3(1-27z),\quad c_4(E_z)=1-24z,\quad
j(E_z)=\frac{(1-24z)^3}{z^3(1-27z)}.
\]

Along `z=1/v` with integers `v≥28`:

\[
\boxed{j(E_{1/v})=\frac{v(v-24)^3}{v-27}.}
\]

Modulo `v−27`, the numerator is exactly `27·3³=729`. Thus the gcd of numerator and denominator **always divides 729**. Hence the absolute logarithmic Weil height has the exact asymptotic

\[
h(j(E_{1/v}))=4\log v+O(1).
\]

The crucial distinction is `h(j)∼4 log v` versus the real logarithm `log|j|∼3 log v`: **the latter misses the denominator contribution**. The exact script verifies the gcd calculation and several integer specializations.

Pazuki's reformulation of Silverman's comparison gives `h_ν(E)=h(j)/12+O(1)` with `h_ν(E)=h_F(E)+(1/2)log Im τ_E+log(2π)`, in a reduced period framing. At the real cusp `v→∞`, `j(E_{1/v})∼v³`, so `Im τ_E=(3/(2π)) log v+O(1)`. Therefore

\[
\boxed{h_F(C_{1/v})=\tfrac13\log v-\tfrac12\log\log v+O(1).}
\]

The comparison with `J(C)` is uniformly bounded by the degree-four isogeny. **This Hodge-height asymptotic is justified by the geometric Prym proof and standard stated elliptic-height theorems; it no longer presupposes the genus-three stable Hodge bundle construction.**

**References for imported standard theorems:**
- Pazuki, *Modular invariants and isogenies*, Lemma 3.2 and the Faltings–Raynaud isogeny comparison, <https://arxiv.org/html/1611.01094v5>.
- de Jong, *Faltings delta-invariant and semistable degeneration*, <https://arxiv.org/abs/1511.06567>.

## 3. New structural reason the graph term is favorable: deck symmetry

At `z=0`, exact substitution

\[
z=r^4,\quad x=-r^4+r^6\xi,\quad w=r^3\eta
\]

gives the identity `η⁴=ξ²−4(1−r²ξ)³`. The tail is the genus-one curve `η⁴=ξ²−4`; the normalization of the main component is `4w²=q³−q` with `q=w²/x`, another genus-one curve. The two potential attachment points on the main component satisfy `q=±1`; on the tail they are the two points at infinity distinguished by `lim ξ/η²=±1`.

The same automorphism `σ` sends `q→−q` and `η→iη`, thereby **exchanging the two attachment points on each component**. In any actual stable semistable model extending σ, the two node smoothing thicknesses therefore *must be equal*. This is a geometric reason for symmetry; it is not a fitted equality of graph lengths. Full projective gluing has not been done in this experiment.

For a two-edge genus-one/genus-one banana graph with lengths `a,b`, direct electrical calculation gives

\[
\tau=\frac{a+b}{12},\quad R_{AB}=\frac{ab}{a+b},\quad
\theta=8R_{AB},\quad
\boxed{\epsilon=\frac29(a+b)+\frac43\frac{ab}{a+b}.}
\]

With `a+b=3/2` the interaction term is maximal when `a=b=3/4`. The predicted tame Kummer node thicknesses give exactly this symmetric point, and then

\[
\tau=\tfrac18,\quad\theta=3,\quad\epsilon=\tfrac56,\quad
\rho=\delta+\epsilon=\tfrac73.
\]

The **previous crude Noether budget** is `12a_H−4β=4−2=+2`. Inserting the graph coefficient gives `2−ρ=−1/3`. If the same total edge length `3/2` were extremely imbalanced, the compensation could fail: algebraically

\[
2-\rho=\frac16-\frac43\frac{ab}{a+b},\quad
2-\rho<0\iff\frac{ab}{a+b}>\frac18.
\]

Deck symmetry forces the balanced and favorable configuration. Thus the CM decomposition and graph compensation arise from **the same cyclic-four action**, an explanation missing from iteration X.

**Useful extension to tame simple collisions:** if the cubic branch discriminant has contact order `m` and the standard cyclic-four admissible normalization produces two edge lengths `m/4` (the case of the present two cusps), then

\[
\boxed{\delta=m/2,\qquad\epsilon=5m/18,\qquad\rho=7m/9.}
\]

Our cusps have `m=3` and `m=1`; these formulas reproduce `ρ=7/3` and `ρ=7/9` respectively. The exact rational graph identities have been checked; turning the *conditional tame-cover premise* into an actual globally glued stable model remains necessary.

## 4. What this does and does not close for arithmetic BMY

Suppose the local two-node stable model is constructed for `z→0` and the correct period frame is fixed. The generic Prym rigidity gives only one varying complex-period dimension (the elliptic quotient). Consequently `det Im Ω_C(z) ≍ -log|z|`, which is consistent with the toric rank `b₁=1`.

Applying de Jong's degeneration theorem to the **actually realized stable curve** would then give

\[
\delta_F(C_{1/v})=\tfrac73\log v-6\log\log v+O(1).
\]

The finite arithmetic stable boundary height is expected to satisfy

\[
D(C_{1/v})=\tfrac12\log v+O(1).
\]

For residue characteristics ≥5 the same picture is accessible using explicit tame Kummer charts: `p | v` gives potential good reduction after the infinity rescaling, `p | (v−27)` gives a two-node collision of normalized total thickness `v_p(v−27)/2`, and all other primes give good reduction. The exact all-place comparison, especially at `2,3`, has not been independently built as a global stable arithmetic model here.

Inserting these last **two not-yet-certified geometric/metric bridges** and the now-independent Hodge formula into the arithmetic Noether identity gives

\[
\begin{aligned}
12h_F&=4\log v-6\log\log v+O(1),\\
4D&=2\log v+O(1),\\
\delta_F&=\tfrac73\log v-6\log\log v+O(1),\\
\boxed{W-3D&=-\tfrac13\log v+O(1).}
\end{aligned}
\]

The `log log` terms would **cancel exactly**, strengthening the earlier candidate remainder from `O(log log v)` to `O(1)`. This is a conditional, testable arithmetic prediction. **This file does not certify an unconditional BMY inequality** and does not identify `D` with a bare polynomial discriminant by definition.

## 5. Reproducibility and next task

`verify_cm_prym.py` checks exact discriminants, the j-invariant and gcd, both cusp coordinate substitutions, the full rational graph formulas, all relevant cancellation identities, 289 smooth point-count examples over prime fields `p=3 (mod 4)`, and varying arithmetic twist traces for `p=1 (mod 4)`. The finite-field observations check consistency only; the geometric CM-Prym theorem is proved mathematically above and is not a Lean theorem.

The priority is now precise: construct the **actual two-node semistable model** after `z=r^4`, with two ordinary nodes `UV=r^3` and the action exchanging them; derive the local stable discriminant and apply the genuine graph-metric degeneration comparison. Separately bound or explicitly determine the small-prime vertical corrections at `2,3` for `z=1/v`.

If these are closed, the displayed asymptotic and strict BMY for all sufficiently large `v` should follow without needing to build the full genus-three Quillen spectral determinant machinery from scratch.
