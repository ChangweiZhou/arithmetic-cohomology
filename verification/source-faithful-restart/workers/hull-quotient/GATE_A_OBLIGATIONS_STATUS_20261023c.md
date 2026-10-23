# Gate A — the four fixed obligations (status, 2026-10-23c)

**Gate A is NOT closed.** No term of `JointNativeAt h27 D htwo w hw z` has been constructed. The closing
criterion and its consumer (`ActualOriginalThetaJointPacket.JointNativeAt`, consumed by
`ActualOriginalThetaJointNativeValues.native_joint_branch_family`) are unchanged. The original
`h27, D, w`, the selected root `z`, the retained `ℓ`, and all earlier root choices are unchanged as well.
No `sorry`, `admit`, `axiom`, replacement object or assumed target field was introduced. All earlier
modules are preserved; this session edited only the three new modules listed below and the build script.

**Check scope (operational limitation).** The sandbox again contained compiled artifacts for Mathlib
only. The import closure needed by the targets (1462 modules, about 1100 of them compiled from source)
was therefore rebuilt into a git-ignored build directory, using the project's targeted builder
`scripts/gate_a_build.py`. This session changed that builder so it keeps going after an unrelated
failure and reuses stamped modules. The targets were `GateADeckLaws`, `GateAMarking`, `GateAPointLift`
and the unchanged consumer `ActualOriginalThetaJointPacket`. All four compile, and the closure
compiled with no failure. Every `#print axioms` in the three new modules reports only
`propext, Classical.choice, Quot.sound`, and no new file contains `sorry`, `admit` or `axiom`.
The full default build, the historical cache checker and the Properties table were not rerun.

## Consumer premises: exact state

`JointNativeAt` is the Σ-type `A, C, H, E, tau, S0, gamma0, P0, S, gamma, P, hJoint`.

| Premise | State after this session |
|---|---|
| `A : ArithmeticProjection` | **available** (existing, unchanged): `ActualConstructedArithmeticProjection.projection h27 D w htwo hw` |
| `S0`, `S i` (residues) | available (existing): `originalPointResidue h27 D w htwo hw z j`, the SAME marked points |
| `gamma0`, `gamma i` (paths) | **constructed (new)**: `GateAPointLift.markedGamma … j`, the étale path induced by a marked tempered endpoint path |
| `P0`, `P i : NativeCoverPointLift … A C H … S gamma` | **constructed (new)** for `A = projection`, for EVERY `C : GraphCharacter` and EVERY `H ≤ PiY C` containing the image of the point section (`nativeCoverPointLift_of_le`). For `H = ⊤` no condition is needed (`nativeCoverPointLift_top`). |
| `C : GraphCharacter` | **open** (library gap, see obligation 3) |
| `H` | open. This is the marked doubled subgroup, which must be compatible with `E`. The `P`-construction already accepts any `H` containing the point image. |
| `E : CompatibleCoverEtaSystem A C H` | open (needs the source `H`-action on the theta-root covers, obligation 3) |
| `tau` | not addressed this session |
| `hJoint` | open (obligation 4, which depends on `E`) |

So the premises discharged as TYPES are `A`, `S0/S`, `gamma0/gamma` and `P0/P`, the last relative to
an `H` that contains the point image. `C`, the source `H`, `E` and `hJoint` remain open.

## Obligation 1 — marking adapter (closed for constants/coefficients)

Module `GateAMarking` (new; compiles).
- **Definition check.** `PadicAlgCl p` is Mathlib's `AlgebraicClosure ℚ_[p]`. It is already
  algebraically closed, so no closure equivalence was constructed. The tower is built inside
  `Ω := PadicAlgCl p` itself, with `K_v → Ω` the ORIGINAL `completionEmbedding` (`emb`). This is the
  embedding that defines `localField` and `GK`.
- **Selected root `z`.** `zInt` is the selected `z ∈ rootFiber`, shown to be integral, with
  `zInt_pow : z^{2ℓ} = q` (the original Tate parameter). The tower `markedTower` runs through `z`, not
  through the auxiliary `qrootOf`/`parameter`. `markedTower_q_twoEll_val` shows that its level-`2ℓ`
  node parameter is exactly `emb z`. `markedLevelOneIso` identifies level one with the original
  cusp root cover over `(O_{K_v}, m_v, q)`.
- **Standard marking.** `toKAut : GK → Aut_{K_v}(PadicAlgCl)` is a homomorphism. On `μ_N`,
  `galoisRoot_eq_galoisMu` holds by `rfl`, so the action is EXACTLY the retained `galoisMu` on
  `Mu h27 D w N`. `norm_galois` shows the action is isometric for the spectral norm, so valuations
  are respected.
- **Kummer character.** `kumMu`, with cocycle law `kumMu_cocycle` in the SAME convention as
  `CoverMuCocycle`. Level compatibility is `kumMu_compat`. Triviality at level `2ℓ` (`kumMu_twoEll`)
  is the marking by `z`.
- **Semilinearity (category check).** `galoisO` is the action on `O_{K_N}`. It is `K_v`-linear, but it
  moves the constants: `galoisO_qElt : σ q_N = kum(σ)·q_N` and `galoisO_qElt_eq_iff`. So `σ` is NOT
  `O_{K_N}`-linear unless its Kummer character is trivial at level `N`. This confirms the review:
  the true source action is semilinear over the constants. It does NOT act by `O_{K_N}`-linear
  automorphisms of a fixed integral model.

## Obligation 2 — geometric deck action laws (closed); NOT the Prop 1.1 / Lemma 1.2 action

Module `GateADeckLaws` (new; compiles).
- Group laws: `deckMap_comp`, `deckMap_one`, `cuspDeckMap_comp/one/inv`, `cuspDeckIso`.
- Compatibility with the level maps: `nodeLevel_deck`, `patchLevel_deck`, `levelMap_deck`,
  `cuspLevelMap_deck`.

**Corrections to the 23b status (accepted).**
1. The component-index shift lives in the `PiX/PiY` graph quotient. It does NOT live in `PiY`, so the
   23b phrase "geometric part generated by `cuspGlobalShift`" was wrong for `PiY`. The intended order
   is: a semilinear `PiX` action, then the graph character `C`, the constants action
   (obligation 1), and only then restriction to `PiY` and to the marked doubled `H`.
2. The deck/shift commutator (`GateAFullAction.deckMap_shift`) is theta-group geometry. It is neither
   the `tau_N`-preserving second action of EtTh Lemma 1.2 nor that action's difference from the
   Prop 1.1 action. The Prop 1.1 action needs the extension `J_N` of `K_N = K(μ_N, q_N)` (and its
   doubled version). `K_N` does not contain it. `cuspDeckMap_shift` / `cuspGlobalShift` are
   conditional on `u^N = -1`.

## Obligation 3 — comparison bottleneck: source/category check and exact boundary

**Source category (inspected).** `PiX h27 D w` is `temperedPi1 = FibreAut (tempFibre)` of the
characteristic-zero Galois presentation `Genuine.orbifold E ℓ M ±`. Here `R` is the integral closure
of `k[x]` in `L_X ⊆ Ω E`, `A = H/H_L`, and the generic geometric point is `R ⊆ Ω E`. A `TempObj` is a
`FiniteLevel R A` (a coded finite étale `R`-algebra `B` with `H ≤ SemilinearAut R A B` surjecting
onto `A`), a projective `O`-model with an `H`-action and an equivariant `j`, and an equivariant
covering space of the special fibre. So the natural route is **algebraic Kummer gluing on the
original curve**, not general algebraization:
- the finite levels are finite étale `R`-algebras;
- `Pi1.Orbifold.GaloisData.Level` + `Induced` already turn an open normal subgroup `U ⊴ H`, `U ≤ H_L`,
  containing inertia, into an `EquivEtale R A` object with a marked fibre element `f₀`;
- the infinite `ℤ`-direction is carried by covering spaces of special fibres, so Grothendieck
  existence for the infinite chain is NOT needed. We do not claim that a cuspidally ramified cover
  is finite étale on the compactification, because the levels live over the punctured `Spec R`.

**First comparison map (constructed).** Module `GateAPointLift` (new; compiles) works directly on the
original library objects.
- `shiftPath`, `transport_shiftPath`: changing a tempered endpoint path by `g ∈ PiX` conjugates
  the transport by `g`.
- `exists_marked_endpointPath`: removes the constant defect of an arbitrary endpoint path by an element
  of `PiX` with prescribed arithmetic image. This gives an EXACT arithmetic section at the original
  residue of label `j`.
- `pointSection_comparison`: under the ORIGINAL `tempToEtale`, the transported point action is the
  `etaleDecomposition` of the SAME residue and path.
- `compact_character_trivial` (reusing the existing `compact_to_graph_trivial`) and `graphSection`:
  the section lands in `PiY C` for EVERY graph character.
- `nativeCoverPointLift_of_le` / `_top`: the consumer's `NativeCoverPointLift` at the same marked
  points.

**Exact dependency boundary (library infrastructure still to be proved; not a gap in IUT).**
1. *Graph character `C` on the ORIGINAL presentation.* The library's concrete `ℤ`-cover
   (`TateObject.X₀`, its `deck` torsor and `character`) is built only for a TRIVIAL acting group and a
   reduced `K`-algebra with a point on `y² + xy = x³ + π²b₄x + π²b₆`. Applying it to the original
   presentation needs two things:
   - (a) a Weierstrass change of variables `E_{K_v} ≅ E_q`. The data supplies only
     `tateJ_eq : j(E_q) = j(E)`; the twist/split identification is not formalized.
     `v(q) ≥ 2`, needed for `a₄, a₆ ∈ π²O`, does follow from `zInt_pow`.
   - (b) passage from the trivial-group category over `R` to `TempObj (R, A)`, or restriction to
     the open subgroup on which `A` acts trivially, compatibly with fibre functors.
   The library's Theorem B docstring states that the comparison with the Galois presentation and the
   Weierstrass-model change are not formalized there.
2. *Theta-root covers as `TempObj` objects.* For each `N`, the cover requires:
   - a finite level: the finite quotient of the `μ_N`-root cover of `Ÿ`, as an `EquivEtale R A`
     object, for instance through `GaloisData.Level` once its open subgroup is identified;
   - its model and special-fibre covering space;
   - its marking by `f₀` at the SAME geometric point.
   Identifying the finite level algebraically needs either the Kummer class of an algebraic function
   on the finite quotient or a p-adic Riemann-existence statement for finite étale covers. Neither is
   formalized. Only once these objects exist does the fibre functor make the ORIGINAL `PiX`, and
   hence `H`, act on them. That action is the source action from which `E` is read off.
3. *Prop 1.1 / Lemma 1.2 actions.* These need the `J_N` constant extension and the
   `tau_N`-preserving second action. Neither is constructed.

The formal root covers and their deck, shift and μ_N laws (obligations 1–2) give the expected
geometric model of item 2. They are NOT identified with any `TempObj`, and no record assuming such an
identification was created.

## Obligation 4 — Hensel/root-germ ⇒ `hJoint` ⇒ `JointNativeAt`

Not started. It consumes `E`, which needs the source `H`-action of obligation 3, items 1–3.

## Files (all under `verification/source-faithful-restart/workers/hull-quotient/`)

- `GateAMarking.lean` (obligation 1)
- `GateADeckLaws.lean` (obligation 2)
- `GateAPointLift.lean` (obligation 3, first map)
- `scripts/gate_a_build.py` (project root; targeted builder)
