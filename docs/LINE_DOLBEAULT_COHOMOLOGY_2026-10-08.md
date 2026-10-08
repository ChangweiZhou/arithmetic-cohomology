# Cohomology of the actual line Dolbeault complex

The new module and plain-import audit passed Lean 4.28.0. All nine named closures are exactly `propext`, `Classical.choice` and `Quot.sound`; the adjacent receipt gives source hashes and commands. No full repository build was run.

Let D be the checked `complexFibreLineDolbeaultComplex C σ hSmooth L`. The new definitions use its actual standard homology objects, rather than declaring new spaces named cohomology.

- `complexFibreLineDolbeaultH0IsoKernel` identifies D.homology 0 with the kernel of the actual global line dbar.
- `complexFibreLineDolbeaultH0IsoHolomorphic` identifies that homology object with the intrinsically defined holomorphic local coefficient subspace, using the already proved kernel characterization.
- `complexFibreLineDolbeaultH1IsoCokernel` identifies D.homology 1 with the full algebraic quotient D.X 1 modulo range (D.d 0 1).hom. The checked differential identity identifies this range with the actual global dbar range. No topological closure, reduced quotient, or additional relation is taken.
- `complexFibreLineDolbeaultH1Class` assigns the class of every actual smooth line-valued one-form and is surjective. Its class is zero exactly when that form is dbar of an actual smooth line section; two classes agree exactly when their difference is such a derivative.
- `complexFibreLineDolbeaultCohomology_isZero` proves Hⁿ vanishes for n at least two from the genuine degree-two form vanishing theorem.

The hypotheses are the established number-field curve, complex embedding, smooth generic fibre and actual coefficient module sheaf. Locally rank-one L supplies the previously checked frame-chart covering property.

These are algebraic descriptions of the constructed analytic section complex. They do not prove H¹ vanishes, finite-dimensionality, topology or Hausdorffness of the quotient, comparison with algebraic sheaf cohomology, harmonic representatives, spectral torsion or a Quillen isometry.
