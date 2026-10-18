# DRR CP2: two-unit composition on original nodal charts

Date: 2026-10-11. Branch: codex/drr-branch. STATUS: mathematical source candidate; Lean compilation pending.

## Original algebra and strict chart composition

Let R be any commutative ring, t∈R, e∈ℕ, and u,v∈Rˣ. Use the original nodal ring A_π=R[x,y]/(xy−π). The original unit chart map F_u(t,e) sends x↦u^e x and y↦y.

Composing F_v(u*t,e):A_(v*(u*t))^e→A_(u*t)^e with F_u(t,e):A_(u*t)^e→A_t^e gives F_(v*u)(t,e). Expressions v*(u*t) and (v*u)*t are mathematically equal but not definitionally identical in Lean. start_eq_direct and sourceAssoc transport the equality of the ACTUAL equations through quotient algebra equivalence, and sourceAssoc_mk shows it fixes all literal polynomial residue classes.

The new composed_x and composed_y compute the maps on true nodal generators. composed_ring then applies MvPolynomial.algHom_ext to the compositions with the original quotient projection, and concludes equality of the COMPLETE algebra morphisms:

    F_u ∘ F_v = F_(v*u) ∘ sourceAssoc.

This is strictly stronger than a chosen frame-scalar or a Picard-class equality.

## Original adjunction tensor and its dual

The existing NodeIntrinsicUnitAdjunction constructs the original K⊗Alt2(E) tensorUnit and its dual omegaFramePullback on NodeOmega = Hom_A(K⊗Alt2(E),A). The two-unit source proves:

    tensorFrame(T_u(T_v(z))) = F_u(F_v(tensorFrame(z)))
    omega_u(omega_v(phi))(T_u(T_v(z))) = F_u(F_v(phi(z)))

for EVERY original tensor z and dualizing functional phi. It also proves two-step compatibility with the original nodal canonical differential map nodeCanonicalMap: Ω_(A/R)→ω_(A/R).

NodeMixedUnitSwap covers the complementary mixed branch-exchange/unit coordinate diamond. These are independent local-cocycle requirements for the actual nodal atlas.

## Remaining critical path

(1) Kernel verification first: this source and its upstream CP2 modules remain UNCOMPILED. No Lean/Lake executables, Mathlib cache or Github clone access is available in the container. An audit file with #print axioms has been supplied but NOT executed. No GitHub Actions minutes consumed.

(2) Extension from the two explicit elementary chart changes to arbitrary étale nodal overlaps, including residue extensions and the actual global scheme's original cotangent-complex sheaf, remains open.

(3) Identify the global cotangent determinant with the discriminant and construct the CANONICAL Mumford generic section and its geometric local orders. CP1/CP2 are not complete.

(4) The true Quillen/Deligne/Faltings/Wentworth metric normalization and arithmetic degree identity remain open.

No added axiom, sorry, admit, hypothetical MumfordIso or invented degree function.

## Independent executable regression

tests/drr_node_two_unit_composition_regression.py passed 12,000 exact rational polynomial nodal-chart cases and 2,107 modular unit-pair tests including characteristic 2, checking the parameter reassociation, the strict composite coordinate substitution, inverse-Jacobian cancellation, and dualizing evaluation algebra. These tests are not Lean compilation or global sheaf descent.

Focused commands in a compatible checkout:

    lake build RequestProject.Mumford.NodeTwoUnitComposition
    lake env lean RequestProject/Mumford/NodeTwoUnitCompositionAudit.lean
    python3 tests/drr_node_two_unit_composition_regression.py
