# Original second-cap rank-one sewing transport

The original `sewingHaarCLM` is the bounded form of the checked physical `theta ↦ phi - theta` Haar pullback. This cut checks `sewingSandwich phi B = S_phi ∘ B ∘ S_phi` on the same complex probability-Haar L² carrier, its operator-norm bound, and its interchange with every norm-convergent operator series.

`sewingSandwich_rankOne` identifies each transported operator exactly as `rankOne (S_phi u) (S_phi† v)`. The adjoint is retained on the source vector: no commutation of geometric harmonic continuation with Fourier modes is assumed. `sewingSandwich_rankOne_mass_bound` and `sewingSandwich_rankOneSeries` prove that the individual rank-one mass and its summability are preserved as upper bounds. These are the precise original interfaces used by the second-cap annulus/transfer sums and the source-written eight-family geometric correction.

Two narrow cores retain all eleven original public declarations. Only the existing linearity proofs needed explicit `map_add` and `RingHom.id_apply` normalization. The old module paths retain all public imports as compatibility facades.

On 2026-10-13, session 9799 checked both producers and the ordinary six-report audit, ending 20:35:28 UTC. All reports use only standard axioms. Lean 4.28.0, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, default heartbeats, 180 seconds/source, 6500 MiB virtual memory and one thread. Three exact original Haar prerequisites were reused with source/config/import-artifact validation. Detailed evidence is retained separately. The inherited source-only comments describe the earlier candidates; this note records acceptance of these exact core bytes.

The broad facades and complete geometric-cap closure were not compiled here. The earlier finite determinant comparison and this operator-series transport are now checked on the same literal sewing map. An infinite determinant construction/convergence estimate and the same global jump-to-primed-zeta identification remain separate analytic requirements.
