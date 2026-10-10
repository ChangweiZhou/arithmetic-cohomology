# End-to-end Lean acceptance gates for Picard XL-B/D/H/G

**Base:** `codex/parshin-ramification@41507b0c3884578d7efa46e243df4b5f20648c42`.

The accompanying mathematics report proves the traditional-geometric argument with external theorems. No existing Codex-focused build is evidence for the following *scheme-level* claims until they are actually implemented. The status of each gate is **OPEN IN LEAN**.

| Gate | Target object and acceptance criterion | Existing foundation | External published fact |
|---|---|---|---|
| B1 | `B = blowup(P1_R, (z,s^3))` as a proper scheme | `PicardXLB.ClusterDiscriminant` | Properness of blowup |
| B2 | Finite relative normalization `C -> B` of the actual degree-3 generic cover, plus flatness | `PicardXLB2.CoverPresentation`, `FiniteNormalization`, `GenericRecovery` | Excellence/Nagata finite normalization; DVR torsion-free flatness |
| B3 | Completion isomorphism of actual normal local rings `O^_C,P ≃ R[[u,v]]/(uv-s)` | `PicardXLB2.Jacobian`, `NormalizationRelations`, `Overlap` | Henselian implicit function; Serre R1+S2; completion-compatibility |
| B4 | Smooth genus-2 / genus-1 components, unique separating node, thickness `v_R(s)` and proper stable family | `PicardXLD.MainCoverBasis`, `TailJacobian` | Kummer normalization, Riemann-Hurwitz; nodal stable criterion |
| D1 | Genuine relative dualizing sheaf omega and node residue generator `du/u` | `PicardXLC.IdealDescent`, `DifferentialCoefficients` | Gorenstein relative duality; base change |
| D2 | Actual global `f_*omega` with basis `(s dz/y²,z dz/y²,dz/y)` | `PicardXLC.DeterminantFrame`, `PicardXLD.GenericMain` | Codimension-one extension on normal surfaces, Nakayama |
| H1 | Actual `f_*omega²` with six global bicanonical sections | `PicardXLH.NodeProducts` | Duality normalization sequence; Serre vanishing/base change |
| H2 | Geometric Petri map identified with `diag(1,1,1,1,s,s)` | `PicardXLH.Cokernel`, `Presentation`, `Length` | Geometric realization of sheaf multiplication |
| E1 | Actual smooth integral wild model at 3 and Hodge determinant `9` | `PicardXLE.Coordinates`, `Frame`, `UnitCubes` | Finite local valued extension; projective Jacobian; adjunction |
| G1 | Adelic Hodge line, rational section `3^-18 Delta² Omega^9`, actual finite divisor `3 D_th` | `PicardXLG.Normalization`, `PicardVerticalClosure.Ledger` | Arakelov degree of metrized line bundle |
| G2 | Apply arithmetic Noether with stable thickness from regular resolution, and conclude uniform defect bound | `ThicknessErratum.Ledger`, `PicardVerticalClosure.Integration` | Crepant resolution of `uv=pi^n`; arithmetic Noether |

**Do not substitute** a structure whose fields assume `proper`, `normal`, `HodgeBasis`, `PetriCokernel` or `Noether` for a completed producer. Hypotheses may appear in an intermediate bridge theorem, but final acceptance must instantiate them from actual geometric objects. Mathematical and Lean proof status must be reported separately.

**Separate target:** Parshin's original formula uses a contracted/reduced node count and field-discriminant contribution. No result about `D_th` should be restated as a reduced-node theorem without adding the exact correction `3(D_th-R_red)`.
