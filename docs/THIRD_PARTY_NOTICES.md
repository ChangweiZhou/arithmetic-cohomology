# Third-party notices for scoped Mathlib backports

Selected S3A compatibility lemmas are adapted from Mathlib, which is distributed under the Apache License 2.0. The complete license text is retained in `LICENSES/Apache-2.0.txt`. This notice concerns those backports; it does not assign a license to unrelated project material.

The original copyright/authorship notices are retained beside the adapted code. Current upstream sources consulted include:

- `Mathlib/Topology/Sheaves/Over.lean`: Joël Riou
- `Mathlib/Topology/Sheaves/Module.lean`: Andrew Yang
- `Mathlib/AlgebraicGeometry/Modules/Sheaf.lean`: Joël Riou and Andrew Yang
- `Mathlib/Algebra/Category/ModuleCat/Basic.lean`: Robert A. Spencer and Markus Himmel
- Affine localization and tilde compatibility backports identify their pinned upstream commit and original authors in the source headers

Upstream repository: https://github.com/leanprover-community/mathlib4

The adaptations live in the project's `RequestProject/ClosedImmersion` compatibility modules. The pinned Mathlib dependency itself is unchanged. Retained references to the upstream `LICENSE` file denote the Apache-2.0 text copied above.
