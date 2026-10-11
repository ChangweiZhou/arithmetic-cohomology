# Genus-three Petri excess: a first-jet/Wronskian boundary theorem

**Research iteration — 10 October 2026.** Repository checked: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `77a523e6fa16866b99927cfbfbeb9b83361d9ad3`. The result below does **not** invoke any special genus-three modular-form formula, hyperelliptic-divisor theorem, or Petri-index formula of Robin de Jong. Allowed inputs: relative dualizing sheaves on nodal families, cohomology and base change, standard Riemann–Roch, determinant of cohomology / Deligne pairing.

## 1. Geometric setup and exactly what is proved

Let `R` be a complete DVR with uniformizer `π`, residue field `k` algebraically closed of characteristic different from `2` (for uniform compatibility with the Picard project assume characteristic `p≥5`), and `s∈R` of positive valuation `n`. Consider a flat proper stable genus-three family `f:X→Spec R` with smooth, **nonhyperelliptic** generic fibre and special fibre `X_k=M∪_P E`, smooth genus-two and genus-one components intersecting transversely at one separating node. At the completed node assume the actual local equation

```
    R[[u,v]]/(uv-s),        η=du/u=−dv/v.
```

The *split-boundary lifting hypothesis* means that the rank-three locally free Hodge module has a basis `θ_e,θ_1,θ_2` whose restrictions to the separating nodal family modulo `(s)` come respectively from the elliptic and genus-two components. Equivalently, at the node, one can write

```
    θ_e=v A(u,v) η,       θ_j=u B_j(u,v) η   (j=1,2),
```

with `A(0,0)∈R×` and `B_j(u,0)du` reducing to a basis of `H⁰(M,K_M)`. This holds in the standard versal smoothing with split components and is precisely the sheaf/base-change condition to instantiate in the **actual** Picard or general family; it must not be inferred solely from an abstract rank-three free module.

**Theorem (local Petri Wronskian test, conditional only on the stated geometric realization).** Define `ν:Sym² f_*ω→f_*ω²`. Then its determinant has a factor `s²`. In a compatible integral trivialization one has

```
    det(ν) = s² h,    h∈R,
    h mod π = unit · Wr_M(P),
```

where `Wr_M(P)` is the canonical Wronskian of the two genus-two differentials. In particular:

* If `P` is **not** Weierstrass, `h∈R×` and `length_R coker ν = 2n`.
* If `P` **is** Weierstrass, `h∈πR` and `length_R coker ν ≥2n+1`, provided the generic Petri map is an isomorphism (so length finite). The exact additional length is **not determined** by the special fibre; it depends on the deformation (including the approach of the attaching point and the node-smoothing parameter).

No claim `length≥3n` or `4n` is made for an arbitrary arithmetic DVR family: when `n>1`, the pointed genus-two component can itself approach the Weierstrass locus with first-order `π`-contact. Such a family can have excess of order `1`, not order `n`.

## 2. Independent proof: normalize the quadratic sheaf and compute principal parts

The normalization sequence at a separating node gives

```
 0→H⁰(X_k,ω²)→ H⁰(M,K_M²(2P)) ⊕ H⁰(E,K_E²(2P)) → k→0,
```

where the final arrow is the **difference of double-pole coefficients** at the two branches (sign irrelevant for quadratic differentials). Standard genus-two/elliptic Riemann–Roch gives dimensions `5`, `2` and `6` for the kernel. Restriction to the main component is surjective; its one-dimensional kernel is the regular elliptic quadratic differential. Moreover `Sym²H⁰(M,K_M)→H⁰(M,K_M²)` is an isomorphism: both sides have dimension `3`, and the products `e₀²,e₀e₁,e₁²` are independent, since the canonical map of a genus-two curve is a double cover of `P¹`.

Thus the four ordinary quadratic products `θ_e²,θ_1²,θ_1θ_2,θ_2²` span precisely the three main **holomorphic** quadratic forms plus the elliptic regular quadratic form. The quotient of the six-dimensional bicanonical space by their span is identified with the **two-dimensional principal-part space**

```
H⁰(M,K_M²(2P)) / H⁰(M,K_M²) ≅ k·(du)²/u² ⊕ k·(du)²/u.
```

At the node, `uv=s` implies

```
     θ_e θ_j / s = A(u,v) B_j(u,v) η².
```

These quotients are regular at the node. Away from it they are regular because one of their two factors vanishes along the appropriate component modulo `(s)`; the generic fibre poses no problem since `s` is invertible. Normality plus the reflexive extension criterion give global sections `T_j=θ_e θ_j/s` of `ω²` on the *actual* total space. This extension is a geometric obligation when formalizing the theorem, not a property of the abstract six-coordinate model alone.

Write

```
A(u,0)=a₀+a₁u+…,
B₁(u,0)=b₁₀+b₁₁u+…,
B₂(u,0)=b₂₀+b₂₁u+…,
```

and let `a₀ mod π≠0`. The two principal-part columns of `T_j` are the columns of

```
                   j=1                   j=2
  u^(-2)       a₀ b₁₀                a₀ b₂₀
  u^(-1)  a₀ b₁₁+a₁b₁₀       a₀ b₂₁+a₁b₂₀ .
```

Its determinant is **exactly**

```
   a₀²(b₁₀b₂₁ − b₂₀b₁₁) = a₀² Wr_M(P).
```

The derivative of the common elliptic factor `A` cancels automatically. This is invariant under every change of canonical basis or local parameter up to a unit, so its zero locus is intrinsic.

Choose a basis of `f_*ω²` whose special fibre consists of four lifts of the ordinary products and two lifts of principal-part directions. Relative to this basis the columns of the ordinary Petri map have form `[4 ordinary columns; sT_1,sT_2]` and therefore its determinant equals `s²` times the determinant of the six-section packet. The latter reduces modulo `π` to a unit times the displayed 2×2 matrix. The preceding claims follow.

## 3. Wronskian is precisely the genus-two Weierstrass divisor, reduced

Over a field of characteristic ≠2, write any smooth genus-two curve locally/globally in a hyperelliptic model

```
     y²=f(x)  (squarefree sextic),  e₀=dx/y, e₁=x dx/y.
```

Let `u` be a local parameter. The local Wronskian of the coefficient functions of `e₀,e₁` is

```
     Wr = (dx/du)³ / y² · (du)³  = (dx)³/y².
```

At an **unramified** point of the hyperelliptic map, `dx/du` and `y` are nonzero and `Wr` is a unit. At a simple branch point `x=a+u²`, `y=u·g(u)` with `g(0)≠0`, so

```
     Wr = 8u / g(u)² · (du)³,
```

which vanishes to order **exactly one**. There are six such points by Riemann–Hurwitz. Thus `div Wr` is the reduced degree-six Weierstrass divisor.

Concrete independent regression: take `f(x)=∏_{j=0}^5(x-j)`. At the ordinary point `x=6`, `Wr=1/f(6)=1/720`. Near the branch point `x=0`, let `x=u²`; then `Wr=8u / ∏_{j=1}^5(u²-j)=-u/15+O(u³)`. The accompanying SymPy verifier checks both exactly.

**Geometric interpretation.** In the genus-two-plus-elliptic boundary parameter space, the leading coefficient of `detν/s²` cuts out the Weierstrass attaching-point divisor with **multiplicity one in the direction of moving P along M**. This gives a direct mechanism for an excess Petri vanishing order at the Weierstrass boundary. It does *not* prescribe the order in the transverse **smoothing** direction; higher deformation terms must be computed separately.

## 4. Correct general excess divisor and class, with logical scope

Write `D₀` for the nonseparating boundary and `D₁` for the genus-two/elliptic separating boundary (including thickness). Denote by `I` the Petri determinantal divisor for a family with generically nonhyperelliptic genus-three fibres.

* At the generic nonseparating boundary, a canonical integral plane-quartic model shows the Petri map remains an isomorphism: baseline order `0`.
* At the generic separating `2+1` boundary, the first-jet calculation above shows the Petri determinant has **exact** baseline order `2` per unit thickness.
* Hence, in a regular versal deformation base/appropriate moduli stack where `D₁` is Cartier and these are the complete generic boundary components, the residual `H_Petri := I − 2D₁` is an **effective Cartier divisor**. On smooth fibres its support is the hyperelliptic locus; on `D₁` its restriction detects Weierstrass attachments as proved above.

The *right* general excess is `H_Petri=I−2D₁`, not `I−2(D₀+D₁)`. The latter is `H_Petri−2D₀` and can be negative along nonseparating nodes, as it should be.

To recover the class **without any special genus-three theorem**, use standard relative GRR for Gorenstein nodal families and the determinant of cohomology:

```
  12 c₁(λ₁)=κ + D₀ + D₁,
  12 c₁(λ₂)=13κ + D₀ + D₁,
  I = c₁(λ₂)-4c₁(λ₁)=9c₁(λ₁)−D₀−D₁.
```

Therefore the Petri residual divisor has the derived class

```
  [H_Petri] = 9 λ₁ − D₀ − 3D₁.
```

This is a **Chern-class / Cartier divisor identity** under the stated global assumptions. It does not construct a metrized isometry, evaluate its arithmetic degree, or prove a general inequality. The reduced boundary term and the field-discriminant costs of Parshin's original problem remain separate.

The genus-two pointed Wronskian also clarifies the Picard pencil: its main-component Hodge forms have orders `(0,1)` at their attachment point, so `Wr(P)` is nonzero and `I=2D₁`. Conversely, special Weierstrass attachments are precisely where this equality can fail.

## 5. What exactly remains open

1. **Geometric instantiation:** apply the split-boundary lifting, divided-section extension, and normalization-sequence principal-part map to the **actual** family/relative sheaves. Existing Lean modules prove coefficient packets, quotient-ring statements, and basis transport, but not this global node-to-Hodge identification.
2. **Deformation excess:** when `Wr(P)=0`, compute `h=detν/s²` through higher order in a genuinely constructed smoothing. The order of `h` cannot be inferred from the special fibre alone; a claim `I=3D₁` or `4D₁` in every Weierstrass smoothing would be unjustified.
3. **Arithmetic:** bounding `deg H_Petri` in terms of a field discriminant, archimedean metric and other global invariants remains the nontrivial general Parshin step. The finite Petri class formula is not a bound.
4. **Lean:** the genuinely useful next kernel theorem is the *principal-parts/Wronskian determinant on the actual relative bicanonical sheaf*, not another standalone symbolic identity or the prohibited special modular-form formula.

No new full Lean build is claimed here. The attached independent exact-symbolic checks verify the first-jet determinant, invariance under a shared correction, the explicit sextic ordinary and branch computations, and the base Petri `s²` determinant.

## Allowed general literature (not proof substitutes)

* Stacks Project, relative dualizing sheaf of Gorenstein curve families, tag 0E6R: https://stacks.math.columbia.edu/tag/0E6R.
* Paolo Dolce, *Explicit Deligne pairing*, European Journal of Mathematics 8 (2022): https://doi.org/10.1007/s40879-021-00482-9.
* Ziv Ran, *Canonical systems and their limits on stable curves*, Journal of Algebra 399 (2014): https://doi.org/10.1016/j.jalgebra.2013.10.012 (background on why separating nodes require distinguished limit canonical systems; the local determinant above is calculated independently).