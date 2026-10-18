# DRR CP2: original conormal and alternating-form branch swap

Status (2026-10-11): Lean source candidate, UNCOMPILED. Working branch: codex/drr-branch.

## Existing actual objects

Mumford.NodeCotangentDefect constructs the actual nodal ring A = R[x,y]/(xy-pi),
the free rank-two original NodeForms E with basis ex,ey, and the actual
nodeConormal K = A * df, with df = y ex + x ey. The ORIGINAL dualizing module
is Hom_A(K tensor_A Alt2(E), A). Mumford.NodeBranchSwap previously constructed
the true ring automorphism sigma of A exchanging x and y, its universal
Kaehler pullback and the negative sign on the original dualizing frame.
Those prior sources also await focused Lean compilation.

## New mathematical statements in the original modules

NodeIntrinsicConormalSwap.lean uses the original formsBasis.equivFun and ring
automorphism sigma to construct an explicit semilinear additive involution

    T_E(a ex + b ey) = sigma(b) ex + sigma(a) ey.

It proves T_E(df)=df and derives preservation of the literal nodeConormal
submodule from the repo's original nodeConormal_eq_span theorem. The resulting
conormalSwap is an actual additive equivalence K ≃+ K with
T_K(a*k)=sigma(a)*T_K(k) and T_K(df)=df. It is not a new hypothetical
Mumford line, class, or geometric input.

Crucially, the theorem nodeFormsMap_formsSwap shows that the constructed
semilinear action on E induces precisely the ORIGINAL universal Kaehler
pullback on the quotient Ω_(A/R), so it acts on the actual geometry.

From the original formsBasis.det, not a freely specified Jacobian, it proves
for ALL η,ξ in E

    det(T_E η, T_E ξ) = -sigma(det(η,xi)).

It defines alternatingSwap on the actual alternating-two-form module by its
original alt2Frame coordinate and proves

    (alternatingSwap alpha)(η,xi)
        = sigma(alpha(T_E η,T_E xi))

for every alpha in Alt2(E) and η,xi in E. Thus this formula is the genuine
contravariant alternating-map construction, not merely an assigned -1 on a
chosen generator. Its square is identity. The actual conormal generator has
character +1 and the original alternating determinant character -1.

Consequently, on the original local adjunction generator df tensor det_b of
K tensor_A Alt2(E), the mathematically induced character is -1.

## Exact remaining proof frontier

THIS SOURCE DOES NOT yet construct the semilinear induced morphism on the
ACTUAL tensor product K tensor_A Alt2(E), or prove its dual equals the earlier
omegaSwap on the full original NodeOmega. That tensor/dual comparison is
the next Lean endpoint. Then the compatibility with arbitrary changes of
nodal coordinates, etale descent, actual global cotangent sheaf gluing and
the canonical Mumford generic section remain open. None of the Quillen,
Deligne, Faltings, Wentworth constants or the global arithmetic-degree
identity has been established here.

## Verification limits

No local lean/lake executables, mathlib cache, or GitHub DNS. No Actions job
was started and this proof candidate has NOT been kernel checked.
There are no sorry/admit/new axioms. The code depends on several earlier
CP2 modules also awaiting compilation. Only the mathematical identities
and their exact sanity checks can be reported as passed.

The associated Python script checks 20,000 exact rational-polynomial
specializations of the nodal involution, conormal stability, determinant
covariance, alternating-map formula and cotangent-map sign, plus 5,400
modular sign examples including characteristic two.

Focused checks in a compatible checkout:

    lake build RequestProject.Mumford.NodeIntrinsicConormalSwap
    lake env lean RequestProject/Mumford/NodeIntrinsicConormalSwapAudit.lean
    python3 tests/node_intrinsic_conormal_swap_regression.py
