# ERRATUM — the proposed Ciani–Yuan upper-bound transfer is invalid

**Status:** 2026-10-10. This correction supersedes any interpretation of `GENUS3_TROPICAL_THETA_2_BASIS.md` as progress towards a uniform upper bound for the Arakelov self-intersection of the relative dualizing sheaf. It is a **retraction of the claimed height transfer**, not a retraction of the independently proved elementary graph identities.

## The precise error

The research target is the Arakelov self-intersection on a semistable arithmetic surface

\[
  \langle \bar\omega_{\mathrm{Ar}},\bar\omega_{\mathrm{Ar}}\rangle.
\]

Yuan's admissible Poincaré–Deligne and translated Abel–Jacobi identities use the different adelic metric

\[
  \langle \bar\omega_a,\bar\omega_a\rangle.
\]

In the standard conventions of Zhang and de Jong, these satisfy the exact relation

\[
\boxed{\langle\bar\omega_{\mathrm{Ar}},\bar\omega_{\mathrm{Ar}}\rangle
 =\langle\bar\omega_a,\bar\omega_a\rangle
 +\sum_{v\nmid\infty}\epsilon(\bar\Gamma_v)\log Nv.}
\]

When arithmetic intersections are normalized by the degree of the number field, divide the whole equality by that degree. **The epsilon term is not an arbitrary bounded correction**: it is homogeneous of degree one in the edge lengths of the polarized metrized stable reduction graph, and may grow proportionally to node thickness. The epsilon term is nonnegative for polarized metrized graphs in this setting.

Reference: R. de Jong, *On the height of Gross–Schoen cycles in genus three*, Research in Number Theory 4 (2018), §4, equation (4.4), https://pmc.ncbi.nlm.nih.gov/articles/PMC6413647/ . See Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), Theorem 5.5, for the original comparison.

## Explicit failure of the toric shortcut

Let the special fibre have two components of genera 1 and 2, joined at one separating node of thickness \(\ell\). Its stable graph is a tree, hence \(H_1(\Gamma,\mathbb Z)=0\) and its toric period matrix and all toric face-cycle energies vanish. Nevertheless the polarized graph has nontrivial admissible epsilon. Using the admissible measure \(\mu=(\delta_{v_1}+2\delta_{v_2})/3\), the Green diagonals are \(g_\mu(v_1,v_1)=4\ell/9\) and \(g_\mu(v_2,v_2)=\ell/9\). The canonical divisor is \(K=v_1+3v_2\), and the standard formula
\[
\epsilon=\int_\Gamma g_\mu(x,x)\left((2g-2)\mu(x)+\delta_K(x)\right)
\]
yields
\[
\epsilon(\bar\Gamma)=\frac{4\ell}{9}\left(\frac43+1\right)+\frac{\ell}{9}\left(\frac83+3\right)=\frac53\ell.
\]
Thus the purported control by the toric trace cannot control the missing comparison term: the former is **zero**, the latter is **positive and unbounded as \(\ell\) grows**.

## Exactly what is retracted

1. **Retracted:** the identification of genus-three tropical toric energy with a replacement for Ciani's simultaneous discriminant estimate in an upper-bound proof for \(\bar\omega_{\mathrm{Ar}}^2\).
2. **Retracted:** any statement that Yuan's \(\bar\omega_a\)-formulas plus Hadamard identities plus the planar face-cycle bound establish, or nearly establish, the desired genus-three Arakelov upper bound with coefficient two.
3. **Unchanged, but insufficient:** for \(b_1(\Gamma)\le3\), a planar face-cycle basis gives \(\operatorname{tr}Q_\Gamma\le2\delta_0(\Gamma)\). This is a basis-dependent combinatorial statement about the **toric monodromy pairing**, not a bound for \(\epsilon\), for the complete Jacobian height, or for the desired \(\bar\omega_{\mathrm{Ar}}^2\).
4. **Unchanged, but insufficient:** the Hadamard/tight-frame identities are tautological consequences of a quadratic height, and provide no strict height saving or Arakelov upper bound.

## The genuine remaining mathematical obligation

Any valid approach through Yuan's admissible height must prove a **signed quantitative estimate** for
\[
  \langle\bar\omega_a,\bar\omega_a\rangle
  +\sum_{v\nmid\infty}\epsilon(\bar\Gamma_v)\log Nv,
\]
with the **precise full-thickness coefficients** required by the target. This cannot be replaced by control of the toric period matrix alone. The Ciani elliptic-quotient argument gets the upper bound by the entirely different pair of inputs: actual elliptic stable discriminant lengths and a bounded-degree isogeny comparison of the true Faltings Hodge height. The general Jacobian lacks this independent elliptic modular-discriminant upper-bound step.

**Proof status:** the comparison identity above is a published theorem. The old note never proved the needed signed bound; no end-to-end Lean or paper proof of general-genus-three \(\bar\omega_{\mathrm{Ar}}^2\) upper bounds follows from it.
