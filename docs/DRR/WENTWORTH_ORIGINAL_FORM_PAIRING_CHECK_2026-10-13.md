# Original smooth line-form pairing: checked 2026-10-13

Three existing source bodies were checked unchanged from Wentworth `fda9c1a0881be10497d1c0ecdd85a1f6562c6eca`:

- `ComplexFibreLineL2Pairing`
- `ComplexFibreGradedLineDolbeault`
- `ComplexFibreLineOneL2Pairing`

`WentworthOriginalFormPairingAudit` passes six ordinary-import recursive axiom reports, all using only `propext`, `Classical.choice`, and `Quot.sound`. The bounded gate checked these three producers and the audit, with no prerequisite builds.

The original objects are a projective flat relative curve over a number field, a complex embedding, a smooth relative-dimension-one generic fibre, a coefficient sheaf module, its actual finite frame partition and smooth coefficient metric. The line-valued (0,1)-form pairing is the finite sum of partition-weighted Hermitian coefficient integrals against ordinary complex-plane Lebesgue measure. Conjugate symmetry and strict positivity on nonzero original smooth forms are proved; the graded Dolbeault complex and its degree-one vanishing are also checked.

The supplied partition and coefficient metric remain explicit. This check does not establish partition independence, an intrinsic cotangent-bundle Lp identification, or a Quillen metric comparison. The degree-one Hilbert completion and its scalar-form comparison remain the next source-validation chain. Existing broad compatibility facades remain uncompiled; no full-branch build is claimed.
