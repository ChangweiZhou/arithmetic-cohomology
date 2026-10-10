# short_cut_round: canonical primitive-form thickness route

User-requested name: **short_cut_round**. The supplied PDF and Python file are preserved byte-for-byte in `sources/short_cut_round/`, together with the complete extracted text and SHA256 receipt. Source recommendations to stop or retire a research route are treated as statements in the document; no earlier formalization is deleted.

## What the shortcut changes

The mathematical chain can use the primitive weight-18 form directly. This eliminates dependence of the final conditional compactness argument on a bespoke ninth-power section presentation, Petri Smith form, numerical period integrals or analytic torsion evaluation. It does **not** remove the actual stable-model, canonical-basis, moduli-section and metric realization tasks. Those premises are visible in the new theorem signatures, not installed as axioms.

The literature check supports the proposed divisor coefficients. De Jong’s Proposition 9.3 relates primitive order to Horikawa index and total thickness; Proposition 9.6 and its proof’s equation (9.2) give the hyperelliptic and separating contributions. His equations (4.2)–(4.3) and Section 8 use the Hodge-metric arithmetic degree and the ordinary Arakelov self-intersection, with the archimedean shift `delta_F − 4g log(2pi)`. Thus for genus three the fixed shift is `−12 log(2pi)`. These are [published inputs](https://link.springer.com/article/10.1007/s40993-018-0131-0), not new Lean proofs of moduli geometry or arithmetic Noether.

## New formal results

### CanonicalOrders

The module uses **actual formal power series**, formal differentiation and Mathlib’s order valuation. With `z = X³g`, it proves

`z' = X² (3g + Xg')`.

For `g(0) = beta^(-2)`, `H(0) = beta`, `beta != 0`, and `3 != 0`, the regular differential coefficients

`eta1 = X (3g + Xg')`, `eta2 = H (3g + Xg')`

have orders **1 and 0**. `leading_coefficient_from_branch` derives the coefficient `g(0) = beta^(-2)` directly from the formal branch equation `X³ = (X³g)H²`, using cancellation in the power-series domain; `canonical_orders_from_branch` therefore does not assume that expansion coefficient. Existence and geometric identification of the local parametrization are still separate. More strongly, every combination `a eta1 + b eta2` with `(a,b) != (0,0)` has order 0 or 1. Therefore no nonzero element of this entire span has order 2. This handles possible cancellation rather than merely listing the orders of two selected vectors.

`not_weierstrass_of_span` is an explicit geometric bridge: a supplied Weierstrass criterion requiring an order-two vector in this span contradicts the produced result. It does not identify the series span with `H^0(K_M)`, prove that these forms are a global basis, or formalize the stable hyperelliptic-attachment classification. Those identifications remain open.

### ModularBudget

`primitiveOrder` retains all three terms `2 hyper + 2 nonsep + 6 sep`. Given the divisor identification, vanishing hyperelliptic/nonseparating contact, node equations `6n = e k`, and the local degree identity `sum e f = d`, `primitive_local_budget` derives

`(log p / d) sum ord_v f_v = k log p`,

`(log p / d) sum n_v f_v = (k/6) log p`.

The result ranges over all places above a rational prime and permits arbitrary ramification and residue-degree weights. `global_primitive_degree` aggregates finite local contributions. `contact_correction` records the terms that would be lost by setting hyperelliptic or nonseparating contact to zero without evidence. The classifying morphism, actual Cartier-divisor pullback, finite-place support and identification of the sum with `log Delta` are not constructed here.

### CanonicalMetric

Starting from the explicitly assumed same-model formulas

`18h = 6D − log N + c18`,

`12h = W + D + delta − 12 log(2pi) + cN`,

`primitive_noether_identity` derives

`W − 3(D + delta) = 12 log(2pi) − (2/3) log N − 4 delta + (2/3)c18 − cN`.

Positive continuous `N` and continuous `delta` on `[0,1]` produce a genuine compact two-sided bound, a strictly positive attained minimum of `N`, a delta minimum, the stated explicit upper bound, and a limit along any parameter sequence tending to zero inside the interval. These bounds are **proved from continuity and positivity**, not assumed as walls. `canonical_arithmetic_limit` applies the exact identity to the full defect. `canonical_uniform_arithmetic_bound` assembles a uniform bound over an arbitrary parameter set, so the actual O(1) consumer is a single theorem rather than only a collection of profile lemmas. The actual primitive-form norm and Faltings delta functions must still instantiate the analytic premises.

`squared_norm_profile` checks compatibility with the previous ninth-power profile when the norm is squared and its convention constant doubled. It asserts no geometric identification between separately normalized sections.

### Growth

The explicit expression `parameterThickness(t) = log(256t³−27)/6` tends to infinity as `t -> +infinity`. The rescaling `t^(-3/4)` lies in `[0,1]` for `t >= 1`; its limit uses the already proved real-power limit.

`picard_canonical_bound` assembles the uniform defect bound for the explicit polynomial-thickness expression, without needing parameter growth. `picard_canonical_ratio` combines these producers with the primitive-degree/Noether identities to prove

`W / [3(parameterThickness + delta)] -> 1`.

The denominator is exactly the coefficient-three denominator from the source, not `D` alone. This is a conditional theorem for the arithmetic functions in its signature. The equation `parameterThickness = actual stable thickness` remains geometric; the elementary growth theorem must not be relabeled as such an identification.

## Certification boundary

Unconditional algebra/analysis consequences: power-series differentiation, coefficient and span orders, normalized finite-sum identities from the displayed local equations, compactness from positive continuous functions, polynomial-log growth, and the algebraic cancellation.

Uninstantiated geometric inputs: actual proper stable model and its components; canonical basis and local expansion; non-Weierstrass and stable hyperelliptic classification; actual primitive modular section and Cartier divisor; same-metric Hodge arithmetic degree and arithmetic Noether; identification and continuity of the actual Hodge norm and Faltings delta. No record of assumed final conclusions is presented as an end-to-end construction.

The target uses **thickness**, not contracted node count. Replacing `D_th` by `R_red` requires the additional `3(D_th − R_red)` correction, already formalized in `ThicknessErratum`. Nothing here establishes a general genus-three inequality or controls that reduced-boundary correction.

## Validation

The supplied `check_shortcut.py` passed in the existing Sympy environment. It checks exact discriminants, small ramification-normalization cases, symbolic leading coefficients, numerical Riemann–Hurwitz arithmetic, and the ledger cancellation; it does not prove scheme, genus, Weierstrass-classification or analytic theorems. New Lean producers strengthen the finite order and metric conclusions beyond this Python test.

The focused build/axiom receipt is stored beside this report. All generated declarations in the four new modules are recursively audited; source closure, configuration, compiler chain and archived inputs are frozen for the verification run.

Final focused verification passed: **3,150 build jobs**, **49 generated declarations** across the four new modules, and only `propext`, `Quot.sound`, `Classical.choice` in the recursive axiom closure. The 13-file local import closure, configuration, compiler execution chain and archived sources remained unchanged for the complete run. No proof escapes were found.
