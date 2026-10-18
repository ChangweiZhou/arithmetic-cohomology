# Genus-three Petri excess: a formal normal form and arbitrary contact orders

**Research iteration:** 10 October 2026  
**Restriction:** Do not use Robin de Jong's genus-three modular-form or special Petri divisor results.  
**Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `cead65c3e4370af742f4dade51f3bcbef023b7be` (the latest head inspected at the start of this iteration).  
**Status:** A paper-level local theorem deduced from a geometric first-jet calculation and the standard versal-deformation theorem for stable curves. The first-jet-to-actual-sheaf identification is a **geometric hypothesis still open in Lean**. The formal algebra of the normal form is proved here; the computation is separately checked. There is no new Lean kernel certificate and no global arithmetic BMY theorem.

## 1. Statement

Let `k` be an algebraically closed field of characteristic `0` or characteristic at least `5`, and let `C_0=M ∪_P E` be a stable genus-three curve with one separating node, `M` a smooth genus-two curve, `E` a smooth elliptic curve, and `P` one of the six Weierstrass points on `M`.

Work on a framed smooth miniversal deformation base `V` of `C_0` (an étale presentation of the stable moduli stack, possibly after rigidifying automorphisms), with completed local ring

    A ≅ k[[s,w,z_1,z_2,z_3,z_4]].

The single node has smoothing parameter `s`, and `w` is the infinitesimal direction moving the attaching point `P` along `M` transverse to its reduced Weierstrass divisor. Choose the actual relative dualizing sheaf, with `E_1=f_*ω`, `E_2=f_*ω²`, and Petri multiplication `ν:Sym² E_1→E_2`.

**Theorem (Petri–Wronskian contact normal form, with explicit geometric input).** Assume that the first-order separating-node calculation is realized for the actual universal dualizing sheaves: the quotient of the first `s`-divided mixed products by the four ordinary products is identified with the two-dimensional principal-parts space on `M`, and its determinant restricts to a unit times the canonical Wronskian `Wr_M(P)`. Then after integral trivialization of the determinant line and an invertible formal coordinate change,

    det(ν) = u · s² · τ,       u ∈ A×,
    A ≅ k[[s,τ,z_1,z_2,z_3,z_4]].                      (1)

Consequently the residual divisor `(τ=0)` is smooth and meets the separating boundary `(s=0)` transversely **on the framed versal base**. Over any DVR test arc `R=k[[π]]` given by `s=π^n`, `τ=aπ^m` for integers `n,m≥1` and `a∈k×`, whose pulled-back family is smooth over the generic point,

    length_R(coker ν) = 2n + m,          D_sep=n,
    I_Petri − 2D_sep = m.                                  (2)

In particular, keeping the thickness `n=1` fixed while letting `m→∞` gives arbitrarily large residual Petri excess for genuine formal smoothings with generic nonhyperelliptic fibre. Thus **no purely local upper bound** `I_Petri ≤ c D_sep + C` with constants independent of the deformation arc can hold on all genus-three families, even with only one separating node. This is NOT a counterexample to a global number-field inequality with field-discriminant, other finite, and archimedean terms.

## 2. Why the determinant factors by s²

For the special fibre `M ∪ E`, the Hodge space decomposes as

    H⁰(C_0,ω) ≅ H⁰(M,K_M) ⊕ H⁰(E,K_E)  (dimensions 2+1).

The quadratic products from the two `M`-forms generate `H⁰(M,K_M²)`, which has dimension 3. The square of the elliptic form generates the one-dimensional elliptic regular summand. The two mixed products vanish on *both* components; hence the special Petri map has rank exactly 4, independently of whether `P` is Weierstrass. Relative cohomology and base change make `E_1` and `E_2` free of ranks 3 and 6 near the central point.

Choose a rank-four invertible minor of `ν`; elementary row and column operations yield a block decomposition

    ν ∼ diag(I_4, C(s,w,z))

with `C` a `2×2` matrix. The matrix `C` reduces to zero on the **entire separating boundary** `s=0`. Since `(s)` is a Cartier ideal, every entry of `C` is divisible by `s`:

    C = s · L,     det(ν) = unit · s² det(L).              (3)

The assertion that `C` vanishes on all of `s=0`, rather than merely at the central point, is essential. It follows from the generic rank-four and component splitting over this boundary, not from rank four at a single closed point.

**A global divisibility improvement (no Hartogs argument is needed).** On an étale-locally split separating boundary, choose relative Hodge lifts `θ_e, θ_1, θ_2` whose restrictions belong to the elliptic and genus-two summands. For `j=1,2`, the actual product `θ_e θ_j` restricts to **zero as a global section of `ω²` on every fibre over `(s)`**, because one factor vanishes on each normalized component. Properness, relative duality and cohomology-and-base-change yield the exact reduction `F/sF ≅ f_{0*}(ω_{C_0}²)` (locally on the boundary). Hence `θ_e θ_j∈sF`. Because `F` is locally free and `s` is regular, division produces unique **global relative bicanonical sections** `T_j` satisfying `s T_j=θ_e θ_j`, even when `P` is Weierstrass. At a Weierstrass point these divided sections need not be a *basis* of the two missing directions—that failure is precisely detected by their Wronskian. This avoids the formerly problematic attempt to extend a rational section by normal-surface Hartogs from one nodal chart.

## 3. First-order principal parts and the Wronskian

At a separating node `uv=s`, choose the nodal dualizing frame `η=du/u=−dv/v` and locally write an elliptic and two genus-two Hodge forms as

    θ_e = v A(u,v) η,    θ_j = u B_j(u,v) η  (j=1,2).

The two mixed products are divisible by `s`, and

    θ_e θ_j / s = A(u,v) B_j(u,v) η².

On the genus-two branch `v=0`, with `A=a_0+a_1u+⋯` and `B_j=b_{j0}+b_{j1}u+⋯`, the second- and first-order principal parts of the divided forms give a `2×2` matrix

           [a_0 b_10,              a_0 b_20            ]
           [a_0 b_11+a_1 b_10,    a_0 b_21+a_1 b_20    ].

Its determinant is

    a_0² (b_10 b_21 − b_20 b_11) = unit · Wr_M(P).        (4)

The terms involving `a_1` cancel. This is the *first-order geometric input* that identifies `det L mod(s)` with the genus-two canonical Wronskian. It has been derived in the previous Petri–Wronskian report, but connecting all maps to an actual universal `f_*ω²` remains an open Lean theorem. Here we do NOT assume that the two divided products themselves form a basis at a Weierstrass point (they do not).

For a genus-two hyperelliptic model `y²=f_6(x)`, the forms `dx/y`, `x dx/y` have Wronskian `(dx)³/y²`. At a simple branch point `x=a+u²`, `y=u g(u)`, one has

    Wr = 8u/g(u)² · (du)³,

hence a *simple* zero. Therefore, for a local parameter `w` moving the attaching point through this Weierstrass point,

    det L (0,w,z) = ε(w,z) · w,        ε(0,0)≠0.           (5)

## 4. Formal implicit function theorem: no need to compute a coordinate-dependent Kodaira–Spencer coefficient

Let `h=det L`. Since `∂h/∂w` at the origin is invertible by (5), the formal mapping

    (s,w,z) ↦ (s,τ=h(s,w,z),z)

is an automorphism of the completed regular local parameter ring. Consequently the exact local factorization is (1), up to the unit generated when choosing determinant frames.

Equivalently, after multiplying by a unit, there exists a unique formal series `φ(s,z)` such that

    h(s,w,z) = unit · (w−φ(s,z)),     φ(0,z)=0           (6)

in an appropriate neighborhood of the pointed Weierstrass locus. The coefficient `∂_s h` is **not invariant by itself**: changing how one extends the boundary coordinate `w` into a smoothing changes the slope `∂_s φ`. The intrinsic invariant is the residual Cartier divisor or its intersection multiplicity with a specified arc. Computing a standalone first Kodaira–Spencer coefficient without a specified trivialization/connection would therefore be misleading.

For any `m,n ≥1`, use the actual miniversal family and specialize `s=π^n`, `τ=π^m`, `z_i=0`. The special fibre remains `M∪E`. Since `s` is nonzero over `k((π))`, the generic curve is smooth; since `τ` is nonzero, the generic Petri determinant is nonzero, so the generic genus-three curve is nonhyperelliptic. The matrix is square of rank six, and its torsion cokernel has DVR length equal to the valuation of its determinant, proving (2). The formal stable family admits algebraization under the standard projectivity/relative-ample dualizing bundle hypothesis (or can be retained as a legitimate formal DVR smoothing).

The existence and smoothness of the stable curve miniversal base are standard *general* deformation theory, not a special genus-three modular-form divisor theorem; see e.g. the deformation discussion in *Moduli stacks of Higgs bundles on stable curves*, 2026, and the foundational Deligne–Mumford deformation theory.

## 5. What this does—and does not—mean for arithmetic BMY

Let `I=div(detν)`. Along the separating locus, the universal formula is `I=2D_1+H_res`, with `H_res=(τ)` locally near the Weierstrass attachment (as Cartier divisors after pullback to a framed versal base). For a DVR arc,

    deg_v H_res = m log #(k_v),

while `deg_v D_1=n log #(k_v)`. The **local excess** can be arbitrarily large even with `n=1`. Consequently the candidate global improvement cannot rely on `I≤2D_1+O(1)` obtained only from the geometry of a single stable node. A number-field theorem would need a globally correlated arithmetic height, resultant/discriminant, archimedean metric or other finite-prime control.

For the Picard pencil, the main attachment is *non-Weierstrass*; hence `τ` is a unit at its separating bad places and `I=2D_1` locally. That is why this pencil is a critical coefficient-three calibration case. The generalization fails exactly on the additional residual Petri divisor, not because the genus-three RR algebra fails.

No implication for the strong contracted-node inequality is claimed. The boundary `D_1` here is **thickness-weighted**; the distinct contracted-node cost has not been substituted.

## 6. Certification boundary and next theorem

Repository changes checked this round: most recent original head `cead65c3...` formalizes iterated formal-series equivalence; prior `bd6e283a...` already constructs the completed character grading and cover injection. This materially advances Theorem A but does not construct the entire global stable Scheme. No new local genus-three Petri theorem was found in the checked head.

**Paper-level conclusions in this note:** (a) the formal algebra of `detν=unit·s²τ`; (b) the Wronskian has simple zeros; (c) arbitrary formal arcs yield Petri cokernel lengths `2n+m`. Item (a)'s application to *actual families* requires the preceding explicitly stated first-jet geometry and the general versal-smoothing theorem. **Not Lean certified:** actual universal dualizing sheaf, principal-parts identification, residual determinant comparison and algebraization.

**Exact Lean target, avoiding fake assumptions:** construct, for the *actual* geometric Petri matrix over the versal base, its invertible `4×4` block, prove the `2×2` Schur-complement entries vanish modulo the separating parameter `s`, identify the quotient matrix mod `(s)` with the first jets of the two actual genus-two differentials, and establish `det L mod(s)=unit·Wr`. Only after these producers exist should the formal implicit-function/arc-length theorem be installed as the consumer.

**References (general, not forbidden special results):**
- General versal deformation parameters: https://doi.org/10.1017/S2949764726100216
- General Wronskian criterion: https://link.springer.com/article/10.1007/s40879-023-00706-0
- Earlier self-contained first-jet derivation in GitHub: `docs/Parshin/PETRI_WRONSKIAN_BOUNDARY_2026-10-10.md` on `codex/petri-wronskian-boundary-20261010`.
