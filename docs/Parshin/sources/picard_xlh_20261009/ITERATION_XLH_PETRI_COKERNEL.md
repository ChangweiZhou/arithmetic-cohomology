# Picard Iteration XL-H — The two missing bicanonical sections and an exact tame Petri index

**Research date:** 9 October 2026  
**Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification` at `3db42b628278d36c7e665ecf17ed631af36b26cb` (XLG audit passed).  
**Curve:** `C_t: y³ = x⁴ + x + t`, `3 ∤ t`; write `Δ_t=256t³−27`.

## Executive result and certification scope

This iteration supplies a **new explicit candidate basis for the relative bicanonical Hodge module** at a tame separating node and computes the associated Petri cokernel. The crucial observation is that two mixed quadratic products become **divisible by the node-smoothing parameter s**, producing exactly the two quadratic differentials missing from the special fibre. This is a more concrete producer for the coefficient 3 than a divisor-class identity alone.

**Theorem (subject to proper stable-model realization).** Let `R` be a complete DVR of residue characteristic `p≥5`, with `v_R(s)=n≥1`. Assume `f:𝒞→Spec R` is a proper flat stable genus-three family with smooth nonhyperelliptic generic fibre, normal total space and exactly one separating node with completed local ring `R[[u,v]]/(uv−s)`. Assume its special fibre consists of smooth genus-two `M` and smooth genus-one `T`, meeting only at the node. Let the global sections `θ₁,θ₂,θ₃` of `f_*ω` be a basis, with the node-chart expressions below, whose restrictions are a canonical basis `(θ₂,θ₃)` on `M` and `(θ₁)` on `T`.

Then the six elements

    θ₁², θ₂², θ₂θ₃, θ₃², (θ₁θ₂)/s, (θ₁θ₃)/s

are global **integral sections** of `f_*ω²` forming an `R`-basis. In these bases, the multiplication `ν:Sym² f_*ω → f_*ω²` is `diag(1,1,1,1,s,s)` (up to ordering). In particular,

    coker ν ≅ (R/(s))²,
    Fitt₀(coker ν)=(s²), Fitt₁(coker ν)=(s), Fitt₂(coker ν)=R,
    Ind_v(f)=2n.

By de Jong's exact formula `ord_v(χ'₁₈)=2 Ind_v(f)+2 δ_v`, and since `δ_v=n`, one gets

    ord_v(χ'₁₈)=6n.

If `k=v_p(Δ_t)` and `e=e(L/ℚ_p)` on the stable extension, the previous tame collision model supplies `n=e k/6`. Therefore

    ord_v(χ'₁₈)/e = k,        δ_v/e = k/6,        Ind_v/e = k/3.

**Scope:** The proof of the Petri basis from the stated global family uses standard normality, the dualizing-sheaf residue sequence, base change, and Nakayama; the polynomial identities and Fitting ideals are independently checked. The *existence of that proper stable family, identification of its dualizing sheaf, and global realization of the Hodge sections are not yet fully certified in Lean*. The result is not advertised as an end-to-end kernel theorem, nor as a proof of Parshin's general inequality.

## 1. Node coefficients and the two divisibilities

In the explicit XL-B2–XL-C node chart write

    z C²=u³,       q=C²v³,       y C=u²,       uv=s,
    C=(1−q²)H(z), H(z)=z²+αz+β, β∈Rˣ,
    M=z C_z−q C_q,       E=C+2M.

At the node `C(0,0)=E(0,0)=β`, so both are units there. Set `η=du/u=−dv/v`, a generator of the relative dualizing module in the nodal chart. The previously derived differentials have coefficients

    θ₁=(3 C v/E) η,
    θ₂=(3 u²/(C E)) η,
    θ₃=(3 u/E) η.

Their quadratic products satisfy the **exact** identities

    θ₁θ₂ = s · (9 u/E²) η²,
    θ₁θ₃ = s · (9 C/E²) η².

Thus, defining `B₄=(θ₁θ₂)/s` and `B₅=(θ₁θ₃)/s`, we have

    B₄=(9u/E²)η²,          B₅=(9C/E²)η².

Neither expression has a pole on the total-space node chart. The only inverses are the already proven units `C,E`.

### Why the quotients extend across the full model

The rational quadratic differentials `B₄,B₅` are regular on the generic fibre, since `s` is invertible there. At a generic point of the main special-fibre component, `u` is a unit and `v=s/u`, so the coefficients above are regular. At a generic point of the tail, `v` is a unit and `u=s/v`, so they are regular there too. The node chart handles the intersection. Hence they are regular at every codimension-one point of the normal total surface.

Because `ω²` is invertible and the total space is normal (`R₁+S₂`), the usual Hartogs/reflexive extension principle extends them uniquely as regular global sections of `ω²`. This is the precise geometrical producer needed; merely knowing that mixed products vanish mod the residue field would give divisibility by the uniformizer once, but would **not** suffice to divide by `s=π^n` when `n>1`.

## 2. Laurent orders on the two components

Define six candidate bicanonical sections, in this order:

    B₀=θ₁²,
    B₁=θ₂²,
    B₂=θ₂θ₃,
    B₃=θ₃²,
    B₄=θ₁θ₂/s,
    B₅=θ₁θ₃/s.

On `M` (where `v=0`), use `η=du/u`. Near the attachment their restrictions are:

| Section | Local coefficient of `(du)²` | Order at P |
|---|---|---:|
| `B₀` | `0` | — |
| `B₁` | `9u²/(C²E²)` | `+2` |
| `B₂` | `9u/(CE²)` | `+1` |
| `B₃` | `9/E²` | `0` |
| `B₄` | `9/(uE²)` | `−1` |
| `B₅` | `9C/(u²E²)` | `−2` |

All five nonzero restrictions have **distinct orders**, proving independence. As `M` has genus two,

    h⁰(M,ω_M²)=3,
    h⁰(M,ω_M²(P))=4,
    h⁰(M,ω_M²(2P))=5.

The five restrictions therefore form a basis of the last space.

On `T` (where `u=0`), use `η=−dv/v`. The only nonzero restrictions are

    B₀ = (9 C²/E²) (dv)²,
    B₅ = (9 C/(v²E²)) (dv)².

The first is regular; the second has a double pole. Their Laurent coefficients at the node are respectively `9` and `9/β`. On the main component `B₅` also has double-pole coefficient `9/β`. The equal coefficients satisfy the gluing condition for a quadratic dualizing differential (the sign disappears when squaring `du/u=−dv/v`).

For the elliptic component,

    h⁰(T,ω_T²)=1,       h⁰(T,ω_T²(2P))=2.

The bicanonical normalization sequence matches the double-pole coefficients and therefore has dimension

    h⁰(C₀,ω_{C₀}²)=5+2−1=6.

Our six sections restrict independently, and so form a basis of the special-fibre bicanonical space. Standard cohomology-and-base-change (`H¹(C₀,ω_{C₀}²)=0`) and Nakayama promote this to a basis of `f_*ω²`.

## 3. Smith form of the actual Petri multiplication map

Order the source basis of `Sym² f_*ω` as

    θ₁², θ₂², θ₂θ₃, θ₃², θ₁θ₂, θ₁θ₃.

Relative to the target basis `B₀,...,B₅`, multiplication has the exact matrix

    diag(1,1,1,1,s,s).

Its Smith invariants are `1,1,1,1,s,s`; thus its cokernel is `(R/(s))²`. The zeroth Fitting ideal is `(s²)` and the second nontrivial Fitting ideal is `(s)`. The Horikawa index is `length_R coker ν =2v_R(s)`.

This gives the concrete geometric meaning of coefficient 3: **two independent missing bicanonical directions each cost one copy of the smoothing thickness**, while the stable boundary itself contributes one. De Jong's formula doubles the Petri index and boundary, giving `2·(2n)+2·n=6n` in weight 18.

## 4. An exact finite-place ledger

At a prime `p≥5` dividing `Δ_t`, write `k=v_p(Δ_t)`. The normalized node thickness is `k/6` and after a stable extension `n=e k/6`. Therefore

    (1/e) ord_v χ'₁₈ = (1/e)(2·2n+2n) = k.

At `p=2` the original plane quartic is smooth, and at `p=3` for `3∤t` XL-E's explicit characteristic-three smooth quartic produces potential good reduction (the model-to-scheme argument is still required by Lean). Both contribute zero to the stable boundary and to the primitive `χ'₁₈` divisor.

Since `Δ_t=256t³−27` is odd and `v₃(Δ_t)=0` for `3∤t`, the normalized arithmetic divisor of `χ'₁₈` is predicted to have degree

    Σ_{p≥5} v_p(Δ_t) log p = log|Δ_t|.

With the Hodge-metric and number-field normalizations of the preceding iterations, the arithmetic degree theorem gives

    18 h_F(C_t) = log|Δ_t| − log ||χ'₁₈(C_t)||_∞.

Here `||χ'₁₈(C_t)||_∞` is the norm of the **intrinsically normalized geometric section** using the chosen Hodge frame. The absolute identity requires precise matching of primitive modular-form and Faltings height conventions; its t-dependent variation is unaffected by multiplying the section by a fixed archimedean constant.

The numerical Noether formula then reduces the intrinsic arithmetic BMY defect to

    W_Ar − 3(D_st+δ_F)
      = 12 log(2π) − (2/3)log||χ'₁₈||_∞ − 4δ_F.

No new analytic torsion calculation is needed. The user's earlier analytic-torsion estimates supply bounds for the last term; compact smooth-family geometry bounds the modular norm on the rescaled archimedean pencil.

## 5. Universal genus-three formula: what is actually dangerous?

De Jong proves (Proposition 9.3) for any semistable nonhyperelliptic genus-three curve:

    ord_v χ'₁₈ = 2 Ind_v + 2δ_v.

Applying the arithmetic Hodge degree and Noether identities yields the **exact normalized defect budget**

    W_Ar−3(D_st+δ_F)
      = (4/3) Σ_v (Ind_v−2δ_v) log Nv / [K:Q]
        − (2/3) A_∞(χ'₁₈) − 4δ_F + 12log(2π),

where `A_∞(χ'₁₈) = [K:Q]⁻¹ Σ_{σ}log ||χ'₁₈||_{Hdg,σ}` with the conventional complex weights.

The further formula (de Jong Proposition 9.6)

    Ind_v = mult_v(Ḣ₃) + 2δ_{1,v}

therefore gives

    Ind_v−2δ_v = mult_v(Ḣ₃)−2δ_{0,v}.

Thus there is a fully identified *local mechanism* for the positive geometric budget: hyperelliptic-closure contact beyond twice the nonseparating-node thickness. The Picard pencil lies at equality (`δ₀=0`, `multḢ₃=0`), so the entire finite-place surplus vanishes.

This is a mechanism-level interpretation of the earlier `κ₁−3δ = (4/3)(H−2δ₀)` relation and highlights which families deserve the next dangerous-regime test.

## 6. Source verification and remaining tasks

**Independently checked in `verify_xlh.py`:** the exact two node-product divisibilities, all component Laurent leading coefficients, matching double-pole coefficient, dimension ledger, six-by-six Petri matrix, three Fitting ideals, six sample tame-ramification cases, the normalized modular order and the Noether/de Jong defect algebra.

**Literature inputs:**

- R. de Jong, *On the height of Gross–Schoen cycles in genus three*, §8–9, especially Propositions 9.3 and 9.6 (https://link.springer.com/article/10.1007/s40993-018-0131-0).
- I. Bouw, A. Koutsianas, J. Sijsling, S. Wewers, *Conductor and discriminant of Picard curves*, §2.1, ternary-quartic discriminant `−3^9 Δ_t²` (https://doi.org/10.1112/jlms.12323).
- G. Lachaud, C. Ritzenthaler, A. Zykin, *Jacobians among abelian threefolds: A formula of Klein and a question of Serre*, exact `2^28` normalization relating weight-18 theta product and square of the plane-quartic discriminant (https://doi.org/10.4310/MRL.2010.v17.n2.a11).

**Precise Lean producer obligations:**

1. Build actual `ω²` and its normalization/residue sequence on the proper stable family, reusing XL-B2 node completion and XL-C derivation.
2. Produce the two global divided mixed sections via normality/reflexive extension, not by assuming `s ∣ θ₁θ₂` at module level.
3. Prove the six reductions are independent, using the five distinct main Laurent orders and the nonzero elliptic-tail regular section.
4. Prove `ν` is represented by `diag(1,1,1,1,s,s)` and its cokernel is `(R/(s))²`; re-use existing generic Fitting/row-minor infrastructure but do not mistake `Petri_branch_2`'s **different K4 quartic family** for the Picard family.
5. Instantiate de Jong's modular-form order theorem and compatible arithmetic Hodge-degree / Noether metric normalizations. External named theorems should remain explicit unless they are genuinely formalized.

**Verdict:** XL-H solves the missing bicanonical-basis *calculation* and supplies an exact Petri torsion model for the tame separating degeneration. It does **not** resolve scheme-level construction or end-to-end Lean certification. It establishes a testable, reusable bridge from local stable geometry to the precise modular order and the coefficient-3 arithmetic budget.
