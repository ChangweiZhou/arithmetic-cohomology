# Faltings iteration 75 — true original affine-scheme quotient fibres

2026-10-13; existing branch `codex/faltings-branch`.
Reverse endpoint: nonaffine global quotient universal property needed for
`Sym²(X_ℂ)` and descending the real universal effective Cartier double.

## New original-source theorem

The iteration-74 fixed-ring lemma is now transferred to the EXACT
original affine scheme map
`q_U : B_U = U×_ℂ U → Spec Γ(B_U, O)^{τ_U}`.

The source `ComplexFibreOriginalSymmetricPairQuotientFibreOrbit.lean`
identifies the genuinely geometric swap on all B_U scheme points via
`Scheme.isoSpec_hom_naturality`. It then proves that
`q_U(x)=q_U(y)` forces `x=y` or `x=τ_U(y)`, using the real
`B_U.isoSpec` and the checked-at-source prime contraction theorem,
not an affine-line fixture. Consequently every *actual* τ_U-invariant
Zariski open O of B_U is saturated:
`q_U^{-1}(q_U(O))=O`.

The primary difference from iteration 74 is that the theorem now talks
about genuine **scheme points** x,y in the original curve's product B_U
and the exact original **scheme morphism** q_U, not only ideals of an
abstract involution algebra. The sources remain uncompiled U.

## Remaining gaps — updated after iteration 75

| ID | First missing concrete proof | State |
| --- | --- | --- |
| G0 | Iterations 9–75 Lean parser/elaboration/kernel/axiom/source-bound acceptance | U, not run |
| S2c-top | Same original q finite, surjective, quotient topology; conditional saturated-open descent | U-73 |
| S2c-prime | Integral fixed-ring prime-fibre orbit and original affine ring specialization | U-74 |
| **S2c-affine** | **Actual original B_U points have swap-orbit q_U fibres and all τ_U-invariant original opens are saturated** | **U-75** |
| **S2c-global** | **Lift x,y over any same global q-point into SAME original q_U chart via iteration-70/71 chart preimage and exact i_U open embedding; conclude global swap-orbit fibres, global invariant-open saturation** | **M next** |
| S2c-nonaffine | Descend arbitrary target-affine opens and the ringed-space morphism/overlap data; prove categorical quotient into all schemes | M |
| S2c-target | Original quotient target separated/proper; actual branch/diagonal ramification | M |
| S3/S4 | Descend real ordered finite-flat length-two Cartier family to quotient and twisted restriction sequences | M |
| I1–I4 | Actual H¹/Čech/S6 insertion squares, analytic norm, swap, theta | M |
| M1–M4 | Smooth original global O(p) Green metric, canonical area, Bergman comparison | M |
| R1–R4 | Horizontal/vertical/infinite/principal arithmetic RR and divisor generation | M |
| V/H | Height, Haar volume, vertical components and effectivity | M |
| N1/N2 | Global Mumford same section, Noether, Quillen/η/δ normalizations | M |
| Z1–Z4 | Actual effective divisors ↔ H⁰/unit, fixed-class positive zeta pole, covers | M |
| D1–D3 | 2021 moving semistable Green, periods, δ, plumbing | M |

No Lean, Lake, GitHub Actions, parser, elaborator or kernel audit. This
is a source amendment **not a claim of completed Faltings RR**.
