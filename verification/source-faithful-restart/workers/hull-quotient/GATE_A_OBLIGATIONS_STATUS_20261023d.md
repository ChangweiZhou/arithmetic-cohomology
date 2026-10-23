# Gate A — closing premises of `JointNativeAt` (status, 2026-10-23d)

**Gate A is NOT closed.** No term of `JointNativeAt h27 D htwo w hw z` has been built without
hypotheses. The consumer (`ActualOriginalThetaJointPacket.JointNativeAt` / `branches_exist`, i.e.
`native_joint_branch_family`) is unchanged, and so are the original `h27, D, w`, the root `z` and `ℓ`.
No `sorry`, `admit`, `axiom` or `implemented_by` was added, and no field is assumed. Every
`#print axioms` in the modules below reports only `propext, Classical.choice, Quot.sound`.

**Check scope.** Targeted isolated checks only. The import closure was compiled with
`scripts/gate_a_build.py` into the git-ignored build directory. Targets checked:
`GateADoubleOriginal`, `GateAPointSquare`, `GateAPointFixed`, `GateAPointEval`, `GateAPointValue`,
`GateAPointContainment`, `GateAJointAssembly`, `GateAEtaTorsor`, `GateAEtaObjects`. All PASS.
No full default build was run.

## Premise table

| Premise | Status | Term |
|---|---|---|
| `A` | **constructed** | `ActualConstructedArithmeticProjection.projection h27 D w htwo hw` |
| `C` | **constructed** | `GateAGraphCharacter.graphCharacter h27 D htwo w hw z`: the deck character of the Tate `ℤ`-cover on the ORIGINAL `Π_X`. For the original presentation (`pm = false`) the acting group is the actual group, and it is trivial. |
| `H` | **constructed** | `GateADoubleOriginal.doubledH h27 D htwo w hw z`: `Π_Ÿ` of the doubled cover `Ÿ = Y ×_X X'` on the original ring, with `Π_Ÿ ⊆ ker C` and `[Π_Y : Π_Ÿ] ≤ 2` |
| `tau` | **constructed** | `GateAJointAssembly.tauScalar` = `⟨fourthRootUnit, fourthRootUnit_sq⟩`. This is the scalar `τ² = −1` and is kept distinct from the line sections `τ_N`. |
| `S0`, `S i` | **constructed** | `originalPointResidue h27 D w htwo hw z j` |
| `gamma0`, `gamma i` | **constructed** | `GateAPointLift.markedGamma … j` |
| `P0`, `P i` | **constructed** (for this `C` and this `H`) | `GateAPointContainment.doubledPointLift … j`. Containment in `H` is DERIVED, not assumed (see below). |
| `E` | **conditional** | `GateAEtaObjects.ThetaRootObjects.etaSystem` produces `E` from a tower of theta-root objects of the original tempered category. That tower (the covers `Ÿ_N`) is not yet constructed. |
| `hJoint` | **open** | depends on the actual `E` |

`GateAJointAssembly.jointNativeAt_of E hJoint` builds the unchanged `JointNativeAt` from all the
constructed premises above. Only `E` and `hJoint` are hypotheses, and they are stated for exactly
these `A, C, H, tau, S, gamma, P`. `branches_exist_of` applies the existing consumer to that packet.

## New this session

### Derived `H`-containment of the marked point sections (`GateAPointValue`, `GateAPointContainment`)
1. `nativeToDivision_presXG`, `eval_presXG`: at EVERY marked residue, the native evaluation of the
   generic `x` of the original presentation is `x(μ₋)`. The path is: residue → division
   normalization → `x(ℓ•P_j)` (`GateAPointEval`) → `ℓ•P_j = μ₋`.
2. `muMinus_tateX`, `eval_presF`: the first chart function `f = u⁻²(x − r) − X(√q)` of the doubled
   cover takes the value `X(−1) − X(√q)` there. This uses `iso_x` of the ORIGINAL Tate structure at
   `u = −1` (`−1 ∉ q^ℤ` is proved) and the original model change `C`.
3. `exists_chart_roots`: there are `a, b ∈ K_v` with `a² = f(P)`, `b² = g(P)`, `ab = y'(P)`. The proof
   uses `GateAPointSquare` (`X(−1) − X(√q)` is a nonzero square, from `τ² = −1` and `‖2‖ = 1`) and
   `y'² = fg`.
4. `exists_fixed_pointFibre`: these constants give a point of the rational tempered fibre of `Ÿ`
   that is fixed by the WHOLE original point action of `G_K`.
5. `pointSection_mem_doubledSubgroup`: for EVERY tempered endpoint path `η`, the point section fixes
   `η(x)`, so it lies in `Π_Ÿ`. Hence `graphSection_mem_doubledH` and `doubledPointLift`.

### Reduction of `E` (`GateAEtaTorsor`, `GateAEtaObjects`)
- `KummerFibreTower` → `CompatibleCoverEtaSystem`. The cocycle `g ↦ ζ_g` (with `g·t_N = ζ_g•t_N`) is
  unique by freeness. The cocycle law comes from semilinearity for `arithmetic A`, continuity from
  open stabilizers, and compatibility from the level maps.
- `ThetaRootObjects`: the same construction where the fibres are fibres of objects `Z N` of the
  ORIGINAL tempered category and `H` acts through `Π_X`. Stabilizers are open, and equivariance of
  the level maps holds by naturality. **Caution:** this structure does not pin the class (a split
  tower gives the trivial system). It turns the actual theta-root objects into `E`; it does not
  construct them.

## First missing concrete theorem

**The theta-root tower `Ÿ_N` as objects of `TempObj (O_K, R, A)` over `Ÿ`** on the original
presentation, with fibre points the `N`-th roots of `Θ̈`. Concretely, this needs:
1. the finite level: the `μ_N`-torsor of `N`-th roots of the section `Θ̈` of `L ≅ M^{⊗N}` over the
   degree-`N` étale cover `Ÿ/Nℤ`, defined over `J_N ⊇ K(μ_N, q^{1/2N})`, as a `FiniteLevel R A`;
2. its Tate model and special-fibre covering space with the residual `ℤ/Nℤ` action (the formal node
   pieces `GateALevel*` / `GateACuspRoot*` are local versions of this);
3. the `μ_N` multiplication on fibres, its semilinearity, the level morphisms, and the marked points
   over the fixed point of `Ÿ` from `GateAPointContainment`;
4. then the Lemma 1.2 `τ_N`-preserving action and its difference from the Prop. 1.1 action, followed
   by `hJoint` through the existing root-germ/Hensel specialization.
