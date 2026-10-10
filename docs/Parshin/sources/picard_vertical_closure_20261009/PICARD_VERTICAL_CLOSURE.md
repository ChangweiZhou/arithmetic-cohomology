# The Picard pencil: global stable geometry, Hodge and Petri lattices, and coefficient-three saturation

**Integrated proof draft — 9 October 2026.**  
**Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `3db42b628278d36c7e665ecf17ed631af36b26cb`.  
**Mathematical status:** This is a unified traditional-algebraic-geometric argument, using standard cited theorems. It is not a Lean-certified proof of the global proper model or relative dualizing sheaf. Exact elementary identities are separately verified. The normalization identification and the use of the Arakelov Noether convention are exposed below so that they can be reviewed independently.

## 0. Principal theorem and the appropriate interpretation

Let `t` be a positive integer with `3 ∤ t`, let

\[C_t:\quad y^3=x^4+x+t,\qquad \Delta_t=256t^3-27>0.\]

For each `p≥5` dividing `Δ_t`, put `k_p=v_p(Δ_t)`. The construction below gives, after a finite extension of `Q_p`, a proper flat *stable* model whose special fibre is a genus-two component and a genus-one component meeting at one node, with Q_p-normalized thickness `k_p/6`. At `p=2` the given plane quartic is smooth; at `p=3` it has potentially good reduction over one fixed degree-24 extension, when `t` is a unit. Hence the thickness-weighted stable boundary is

\[\boxed{D_{\rm st}(C_t)=\tfrac16\log\Delta_t}.\tag{0.1}\]

On the tame stable model the integral Hodge lattice has basis

\[\theta_1=s\frac{dx}{y^2},\qquad \theta_2=(x-r)\frac{dx}{y^2},\qquad \theta_3=\frac{dx}{y},\tag{0.2}\]

with `s^6=d` and `v_p(d)=k_p`. Its determinant is `s` relative to the rational frame `Ω=(dx/y²) ∧ (x dx/y²) ∧ (dx/y)`. On the wild good-reduction model at `3`, the determinant is `9` in the opposite direction, i.e. `Ω=9 Ω_good`.

The same stable tame family has Petri cokernel

\[\boxed{\operatorname{coker}\left(\operatorname{Sym}^2 f_*\omega\to f_*\omega^2\right)\cong(R/(s))^2}.\tag{0.3}\]

Let `G_ε` be the Hodge Gram matrix of the frame `(dX/Y², XdX/Y², dX/Y)` on the smooth complex family `Y³=X⁴+1+εX`, with `ε=t^{-3/4}`. In the metric convention `||Ω||²=det G`, the height calculation is

\[\boxed{h_F(C_t)=\frac23\log t-\frac16\log\Delta_t+2\log3-\frac12\log\det G_{t^{-3/4}}+c_{\rm Hdg}},\tag{0.4}\]

where `c_Hdg` is a single genus/metric-normalization constant (zero if `h_F` is defined by the stated determinant metric without an additional convention-dependent shift). The finite local terms are exact, and `det G_ε` is bounded above and below by positive constants on `0≤ε≤1`.

Using the *same convention* for the arithmetic Noether identity `12h_F=W_Ar+D_st+δ_F-12log(2π)+c_N`, with a single fixed `c_N`, and the continuity of `δ_F` on this compact smooth complex family, we obtain the intrinsic sharpness result

\[\boxed{W_{\rm Ar}(C_t)-3(D_{\rm st}(C_t)+\delta_F(C_t))=O(1)\quad(t\to\infty,\ 3\nmid t).}\tag{0.5}\]

In particular `W_Ar/[3(D_st+δ_F)]→1`. This is **not** a sharpness statement for Parshin's original inequality with the additional number-field discriminant term. Nor is it a universal genus-three BMY theorem. The stronger `O(t^{-3/2})` variation derived in XL-F uses actual `C²` analytic variation and symmetry, and retains the same arithmetic prerequisites.

The proof below is deliberately *vertical*: each local ingredient is used to construct the actual global geometric object before entering the arithmetic ledger. The alternative explicit rational section in §7 bypasses the need to globally descend `χ_9` or `χ_{18}` over the moduli stack.

## 1. An explicit proper projective base and its normalization

Let `K/Q_p` be complete discretely valued, `p≥5`. After an unramified extension, the reduction of `f_t(x)=x⁴+x+t` has exactly one double root and two distinct simple roots, because `f'_t=4x³+1` and `f''_t=12x²`; a triple root or two distinct double roots is impossible for `p≥5`. Hensel factorization gives

\[f_t(x)=((x-r)^2-d)H(x-r),\quad H(z)=z^2+\alpha z+\beta,\quad \beta\in R^\times,\quad \operatorname{disc}(\bar H)\ne0.\]

The discriminant identity is

\[\operatorname{Disc}(f_t)=4d\,(\alpha^2-4\beta)\left((\beta+d)^2-\alpha^2d\right)^2,\]

so `v_p(d)=k_p`. Choose an unramified extension and a tame extension of ramification index `6/gcd(6,k_p)` with a root `s^6=d`. Set `R=O_L` and `n=v_R(s)=e k_p/6`.

Let `B` be the blowup of `P¹_R` in the ideal `(z,s³)` at the specialized double root. This is **proper** over `R`. The two relevant charts have equations

\[B_{\rm tail}: z=s^3X,\qquad B_{\rm main}: zq=s^3,\]

and their overlap is `q=X^{-1}`. The special base fibre consists of two rational components intersecting at the one node. The base node thickness is `3n`.

Let `F=L(C_t)=L(x,y)` with `y³=f_t(x)`, and **define**, rather than merely propose,

\[\mathcal C=\operatorname{Norm}_{F}(B).\tag{1.1}\]

`R` is excellent and Nagata; so `B` is Nagata and normalization in the finite generic function-field extension is finite (Stacks, relative normalization/finite normalization). Consequently `𝒞→B` is finite and `𝒞→Spec R` is proper. Its generic fibre is the original smooth projective `C_t`. Since `𝒞` is integral and its coordinate rings are torsion-free over the DVR `R`, the structure map is flat. There is no assertion that the blowup itself is already the desired cover: **the finite normalization is the actual geometric construction**.

References: Stacks Project, tags [035E](https://stacks.math.columbia.edu/tag/035E) (finite normalization, Lemma 29.55.11); [0AVK](https://stacks.math.columbia.edu/tag/0AVK) (relative normalization); and flatness over a valuation ring.

## 2. The tail and main components, and all omitted chart locations

On the tail affine chart, introduce `y=s²Y` and obtain the **integral** equation

\[Y^3=(X^2-1)H(s^3X).\tag{2.1}\]

Its geometric special fibre `Y³=β(X²−1)` is smooth for `p≥5` and, after projective normalization, has three totally ramified points `X=±1,∞`; hence Riemann–Hurwitz gives genus one. The affine chart is smooth at `X=±1` because the branch roots are simple. The only point missing at tail infinity is handled by the common node chart in §3, not by asserting the affine model is proper.

On the main base component, the special fibre is `y³=z²H(z)`. Its *function-field normalization* is

\[u^3=zH(z)^2,\qquad yH(z)=u^2.\tag{2.2}\]

**Warning:** the affine plane equation `u³=zH²` is not a smooth model at zeros of `H`; it must itself be normalized there. At the two roots of `H`, the original cyclic-cover equation has a simple tame branch, so the normalized cover is smooth. At `z=0` use §3. At infinity, the original projective plane quartic is smooth: its point `[0:1:0]` has `∂F/∂Z=1`. This accounts for all main-component chart locations, instead of quietly treating `(2.2)` as a globally smooth affine curve.

The rational function `zH(z)²` has valuations `1,2,2,-5` at its four branch points (`z=0`, two roots of `H`, and infinity). None is divisible by `3`, so the cyclic cover is geometrically connected and totally ramified over exactly four points. Riemann–Hurwitz yields `2g-2=3(-2)+4·2=2`, so the main component has genus two. (The alternative model `y³=z²H` has valuations `2,1,1,-4` and the same result.)

Each base-component generic residue cover is irreducible (its Kummer defining function is not a cube), hence produces exactly one geometric vertical component of multiplicity one. There can be no extra vertical components away from the base components under the finite normalization. The sole remaining possible singularity is the node analyzed next.

## 3. Completed local ring: **identification with the actual integral closure**

The completion of the base chart at its node is

\[R[[z,q]]/(zq-s^3).\]

Since `H(0)=β` is a unit, set `C=(1-q²)H(z)`. The cover is `y³=z²C` with `zq=s³`. Rather than assuming a normalization, introduce the **finite, birational** algebra generated by `u,v` with

\[zC^2=u^3,\quad q=C^2v^3,\quad yC=u^2,\quad uv=s.\tag{3.1}\]

Indeed the reverse rational functions are `u=y²/z` and `v=s/u`, valid on the dense generic open where `s≠0`. Each new generator is integral, as its cube belongs to the source. The relations recover the original base and covering equations: `zq=(uv)^3=s³` and `y³=z²C`.

There is a useful presentation **without the redundant `y`**:

\[A=R[[z,q,u,v]]/(zC^2-u^3,\ q-C^2v^3,\ uv-s).\tag{3.2}\]

Recover `y=u²/C` because `C` is a unit at the node. With respect to `(z,q)`, the first two equations have Jacobian `diag(β²,1)` at the origin. Formal implicit-function/Hensel elimination expresses `z,q` uniquely as formal power series in `u,v`, so

\[\boxed{A\simeq R[[u,v]]/(uv-s).}\tag{3.3}\]

For `s=π^n·unit`, this is a normal two-dimensional hypersurface: it is Cohen–Macaulay (`S₂`) and smooth outside the closed point (`R₁`); for `n=1` it is regular. The explicitly presented algebra is finite and birational over the completed cover ring and normal, hence is **its integral closure**. This is where the finite candidate of XL-B2 becomes the genuine normalization—one cannot infer that identification from the finiteness theorem alone. Excellent-completion/normalization compatibility lets this completed chart identify the actual normalization `(1.1)` at the node.

The closed fibre of `(3.3)` has two branches `u=0` and `v=0`, with exactly one geometric intersection. Thus the geometric special fibre consists **exactly** of the smooth genus-two main component and smooth genus-one tail, intersecting in one ordinary node. The smoothing thickness over `R` is `n=v_R(s)`. This model is stable because `deg ω|_M=2g(M)-2+1=3>0` and `deg ω|_E=2g(E)-2+1=1>0`.

References: Stacks [0CDB](https://stacks.math.columbia.edu/tag/0CDB) for nodal local models and thickness, [035E](https://stacks.math.columbia.edu/tag/035E) for normalization, and [0E6N](https://stacks.math.columbia.edu/tag/0E6N) for the relative dualizing sheaf. **Geometric review checkpoint:** formula `(3.3)` uses the formal implicit-function theorem and excellent completion. An independent reviewer should verify the resulting finite birational algebra is the saturation of the ideal and that no extra formal branch is introduced; this is a mathematical verification obligation, not a request for another independent family experiment.

## 4. The global relative dualizing sheaf and Hodge basis

Because `𝒞/R` is flat and nodal, it is Gorenstein and its relative dualizing sheaf `ω=ω_{𝒞/R}` is invertible and commutes with base change (Stacks [0E6R](https://stacks.math.columbia.edu/tag/0E6R)). On `(3.3)` its canonical local generator is

\[\eta=du/u=-dv/v.\]

Set `z=x-r`, and consider the rational generic-fibre differentials

\[\theta_1=s\,dz/y^2,\quad \theta_2=z\,dz/y^2,\quad \theta_3=dz/y.\]

XL-C's actual quotient derivation computes, with `M=zC_z-qC_q` and `E=C+2M`,

\[\theta_1=\frac{3Cv}{E}\eta,\quad
\theta_2=\frac{3u^2}{CE}\eta,\quad
\theta_3=\frac{3u}{E}\eta.\tag{4.1}\]

At the node `C(0,0)=E(0,0)=β∈R^×`; so all these sections are regular there. The only vertical codimension-one points are the generic points of the two components, and `(4.1)` proves regularity there. Horizontal codimension-one points lie on the smooth generic curve, where all three original forms are holomorphic. Since `𝒞` is normal and `ω` is invertible, the Hartogs/reflexivity criterion extends each rational section **globally**, not just on the two local charts.

On the tail `z=s³X`, `y=s²Y`: `θ₁|_E=dX/Y²`, `θ₂|_E=θ₃|_E=0`. The tail form is nonzero. On the main component, use the normalized function field `(2.2)`:

\[\theta_2|_M=dz/u,\qquad \theta_3|_M=H(z)dz/u^2,\qquad \theta_1|_M=0.\]

At the attaching point the main forms have orders one and zero, respectively, so they are linearly independent. The normalizations of the components have genera two and one. The residue exact sequence for a **separating** node gives

\[H^0(\mathcal C_0,\omega_{\mathcal C_0})\simeq H^0(M,\omega_M)\oplus H^0(E,\omega_E),\]

of dimension `2+1=3`. Hence the reductions of the three sections are a basis. Cohomology and base change plus Nakayama show `(θ₁,θ₂,θ₃)` is a basis of the free `R`-module `f_*ω`. Its determinant satisfies

\[\boxed{\theta_1\wedge\theta_2\wedge\theta_3=s\Omega},\qquad \Omega=(dz/y²)\wedge(xdz/y²)\wedge(dz/y).\tag{4.2}\]

The local Hodge contribution of the *rational* frame `Ω`, normalized over the original `Q_p`, is `−(k_p/6)log p`. This sign is an arithmetic-degree statement: `Ω=s^{-1}(θ₁∧θ₂∧θ₃)` has pole order `−n` relative to the integral Hodge lattice.

## 5. The actual Petri cokernel

Let `ν:Sym²(f_*ω)→f_*ω²`. Define

\[\begin{aligned}
B_0&=\theta_1^2,& B_1&=\theta_2^2,& B_2&=\theta_2\theta_3,\\
B_3&=\theta_3^2,& B_4&=\theta_1\theta_2/s,& B_5&=\theta_1\theta_3/s.
\end{aligned}\]

The **division by `s`** is justified on the true global normal model. Near the node, `(4.1)` yields

\[B_4=(9u/E²)\eta²,\qquad B_5=(9C/E²)\eta².\tag{5.1}\]

Thus the quotients are regular at the node and both vertical generic points, and rationally regular on the generic fibre. Normality plus invertibility of `ω²` makes them actual global sections (not merely rational symbols).

On the main genus-two component, the restrictions of `B_1,B_2,B_3,B_4,B_5` have respective orders `2,1,0,−1,−2` relative to the local frame `(du)^2`; they are linearly independent and hence form a basis of `H⁰(M,ω_M²(2P))`, which has dimension five. On the elliptic tail, `B_0` is a nonzero regular quadratic differential, while `B_5` carries the required matching double-pole leading term `9/β`; these span the relevant two-dimensional space `H⁰(E,ω_E²(2P))`. The normalization/residue sequence imposes one matching condition, leaving `5+2−1=6` dimensions. Thus the six `B_i` restrict to a basis of `H⁰(𝒞₀,ω²)`, and Nakayama/cohomology-and-base-change give a basis of `f_*ω²`.

Relative to this basis, `ν` has Smith matrix

\[\operatorname{diag}(1,1,1,1,s,s),\qquad \boxed{\operatorname{coker}\nu\simeq(R/(s))^2}.\tag{5.2}\]

Its length is `2n`, agreeing with de Jong's `ord_v χ'₁₈=2 Ind_v+2δ_v`, namely `6n` (de Jong, Proposition 9.3, [published article](https://pmc.ncbi.nlm.nih.gov/articles/PMC6413647/)). **This modular theorem is a consistency check, not needed to prove the main sharpness bound.**

## 6. Good reduction at 2 and wild potential good reduction at 3

At `p=2`, the plane quartic `Y³Z=X⁴+XZ³+tZ⁴` is smooth: in the affine chart `∂f/∂x=4x³+1=1` modulo two, and at the unique infinity point `[0:1:0]` the projective `Z`-partial is nonzero. Thus `D₂^st=0` and `Ω` is integral (`3` is a unit).

At `p=3`, assume `3∤t`. XL-E supplies a fixed totally ramified local extension

\[L=\mathbf Q_3(\alpha,\lambda),\qquad \alpha^3=2,\quad\lambda^8=3,\quad [L:\mathbf Q_3]=24.\]

The degree `3` subextension is Eisenstein after translating `α+1`, and the degree `8` subextension is Eisenstein; coprime degrees give degree 24 and total ramification. Every unit `t` has a cube root `a∈O_L^×`. The coordinate change

\[x=-1+\lambda^3X,\qquad y=a+\lambda^4W-\lambda^3X\]

produces the integral plane quartic of XL-E, with the only apparently divided coefficient `(1−a²)/λ`. Because `v₃(a²−1)≥1/3>1/8=v₃(λ)`, this coefficient lies in the maximal ideal. Its geometric special fibre is the smooth plane quartic

\[W³T+WT³-X⁴=0\qquad(\operatorname{char}=3).\]

Its projective partial derivatives have no common nonzero zero. The projective hypersurface is flat and proper over `O_L`, and smoothness of both geometric fibres implies a smooth proper model. Hence `D₃^st=0`.

The plane-quartic adjunction residue basis gives an integral Hodge frame `Ω_good`, and the direct coordinate comparison yields

\[\boxed{\Omega=9\Omega_{\rm good}}.\tag{6.1}\]

Therefore the rational frame `Ω` has local Hodge **zero/pole order `+2`** at `3` (a zero of order two relative to the good integral frame), contributing `+2log3` to the normalized Hodge degree. This is a fixed local constant and must not be discarded. It cancels in the explicitly normalized discriminant section in §7.

## 7. The arithmetic integration **without a modular-form descent theorem**

Here is the main shortcut over the original roadmap. The nonzero rational frame `Ω` trivializes the generic Hodge determinant line `λ_H=det f_*ω`, so for each `C_t` we can define the *explicit rational ninth-power Hodge section*

\[\boxed{\Sigma_t=3^{-18}\Delta_t^2\Omega^{\otimes9}\in\lambda_H^{\otimes9}\otimes_{\mathcal O_{K_t}} K_t.}\tag{7.1}\]

No global moduli-stack section or square-root descent is asserted. The section exists because all its ingredients are explicit nonzero rational quantities on the fixed `C_t`. Its normalized finite local divisor is *calculated directly from the actual integral Hodge lattices*:

| Prime | `ord_p(Ω)` relative to stable integral Hodge lattice | `ord_p(Σ)` |
|---|---|---|
| `p=2` | `0` | `0` |
| `p=3`, `3∤t` | `+2` | `−18+9·2=0` |
| `p≥5`, `p|Δ_t` | `−k_p/6` | `2k_p−9k_p/6=k_p/2` |
| all remaining primes | `0` | `0` |

Orders at tame primes are Q_p-normalized; they become integers after the chosen stable base change. Thus

\[\boxed{\deg_{\rm fin}\operatorname{div}(\Sigma_t)=\tfrac12\log\Delta_t=3D_{\rm st}(C_t).}\tag{7.2}\]

The arithmetic-degree formula for a metrized line bundle, with the Hodge metric described below, is therefore

\[\boxed{9h_F(C_t)=3D_{\rm st}(C_t)-\log\|\Sigma_t\|_\infty+c_9}.\tag{7.3}\]

Any fixed metric-convention constant `c₉` has no `t`-dependence. **Equation (7.3) is the integration point:** it uses the actual global stable Hodge determinant and exact finite valuations, and bypasses the entire unbuilt moduli form descent apparatus. The Petri cokernel `(5.2)` supplies a separate consistency check of the modular divisor formula.

## 8. Archimedean compactness; arithmetic Noether; precise stopping condition

For `t≥1` set `ε=t^{-3/4}`. The complex isomorphism

\[x=t^{1/4}X,\qquad y=t^{1/3}Y\]

identifies `C_t(C)` with `Y³=X⁴+1+εX`. Its quartic discriminant is `256−27ε⁴≥229`, so the family is smooth over the compact parameter interval `[0,1]`. Let

\[G_\epsilon=\left(\frac{i}{2}\int_{C_\epsilon}\nu_j\wedge\bar\nu_k\right)_{j,k},\quad (\nu_1,\nu_2,\nu_3)=(dX/Y²,XdX/Y²,dX/Y).\]

Its determinant is strictly positive and continuous; it has positive minimum and finite maximum. The Faltings delta-invariant is likewise continuous on this compact smooth family, hence bounded; the user's analytic-torsion estimates can be used to make a one-sided bound explicit, but are not needed for qualitative boundedness.

The rescaling gives `Ω=t^{-2/3}(ν₁∧ν₂∧ν₃)` and `Δ_t=t³(256−27ε⁴)`, hence

\[\boxed{\|\Sigma_t\|_\infty=3^{-18}(256-27\epsilon^4)^2\bigl(\det G_\epsilon\bigr)^{9/2}}\]

in the determinant metric, up to a fixed convention-dependent factor. Therefore `log ||Σ_t||∞` is uniformly bounded. Substitute `(7.3)` into arithmetic Noether:

\[12h_F(C_t)=W_{\rm Ar}(C_t)+D_{\rm st}(C_t)+\delta_F(C_t)-12\log(2\pi)+c_N.\]

The stable-boundary coefficient cancels *exactly*:

\[\boxed{W_{\rm Ar}(C_t)-3\bigl(D_{\rm st}(C_t)+\delta_F(C_t)\bigr)=12\log(2\pi)-\tfrac43\log\|\Sigma_t\|_\infty-4\delta_F(C_t)+c.}\tag{8.1}\]

Since the two right-hand variable terms are bounded for `0≤ε≤1`, the sharp intrinsic coefficient-three inequality is proved by this *paper-level integrated argument*. Moreover `D_st=(1/6)logΔ_t=(1/2)log t+O(1)`, so the leading ratio tends to one. With the XL-F symmetry/analytic regularity theorem, the defect converges to a finite limit at rate `O(t^{-3/2})`.

**Stopping condition:** The traditional mathematics is now organized around a concrete proper normal finite cover and standard external theorems, rather than a list of unrelated equalities. The end-to-end Lean milestone is still a *separate deliverable*: it requires implementing the normalization-of-blowup model, finite birational normality identification `(3.2)→(3.3)`, global dualizing sheaf, cohomology/base change and the actual arithmetic-degree/Noether statements. Nothing in the present paper should be relabeled as Lean-certified. A referee should also verify the excellent-completion normalization interchange and the selected adelic metric convention before accepting numerical constants.

## 9. Dependency/verification ledger

| Claim | Source / method | Mathematical obligation now addressed | Lean state as of cited branch |
|---|---|---|---|
| Actual proper family | normalization in generic function field of proper blowup | finiteness via Nagata/excellence, flatness via torsion-free over DVR | not constructed globally |
| Node completion | finite birational algebra + unit Jacobian + Serre `R₁+S₂` | identifies actual normal local ring `uv=s` | chart algebra and Jacobian proved; completion not |
| Two components | tame Kummer irreducibility, smoothness, RH | genus `(2,1)`, one separating node | partial algebra |
| Hodge basis | normal Hartogs, nodal dualizing, normalization exact seq, Nakayama | actual determinant frame `s` | determinant/coefficient algebra proved, sheaf not |
| Petri cokernel | global divided sections by normality, residue matching | `(R/(s))²` | previous symbolic packet; actual sheaf not |
| Wild prime 3 | smooth integral quartic after fixed extension | potential good; determinant `9` | coordinate/derivative/constant proved; smooth scheme not |
| Rational section Σ | finite Hodge divisor from integrated models | `deg_fin div Σ=3D` without global χ descent | only scalar normalizations proved |
| Arithmetic bound | Hodge degree + Noether + compact smooth complex family | bounded coefficient-three defect | normalized algebra and conditional consumers proved |

**Citations:** Stacks [035E](https://stacks.math.columbia.edu/tag/035E), [0AVK](https://stacks.math.columbia.edu/tag/0AVK), [0CDB](https://stacks.math.columbia.edu/tag/0CDB), [0E6R](https://stacks.math.columbia.edu/tag/0E6R); de Jong [Proposition 9.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC6413647/). Existing repository sources: `RequestProject/Parshin/PicardXLB*`, `PicardXLC`, `PicardXLD`, `PicardXLE`, `PicardXLF`, `PicardXLG`. User analytic torsion manuscripts supply quantitative delta bounds, and are not recomputed.
