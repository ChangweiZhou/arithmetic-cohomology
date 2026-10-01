module

public import RequestProject.Lattice.DeligneRR
public import RequestProject.Lattice.SouleCanonical
public import RequestProject.Lattice.FreyCurve
public import RequestProject.Lattice.QuillenNoGo

/-!
# Semantically explicit names for conditional endpoints (audit)

Several earlier endpoints carry names of geometric theorems although their Lean statements only
prove an algebraic or numerical consequence *from* an input that is taken as a hypothesis (or, for
`quillen_nogo`, from a model formula taken as a definition).  The aliases below expose that
dependency boundary in the name.  The old names are kept (to avoid breaking downstream code); they
should be read as the corresponding `..._from_...` statement.

| old name                  | explicit name                             | input taken as hypothesis |
|---------------------------|-------------------------------------------|---------------------------|
| `relative_drr`            | `relative_drr_from_quadraticity`          | quadraticity with bilinear cross-effect, and Serre symmetry `q(ω - L) = q(L)` |
| `soule_canonical_bounds`  | `soule_canonical_from_soule_input`        | the Soulé inequality `r²W + (m² - 2m)(r a) ≤ m²(ν + 1)` and `W/(4g(g-1)) ≤ a` |
| `frey_genus`              | `frey_genus_from_riemann_hurwitz`         | the Riemann–Hurwitz identity `2g - 2 = 4(2·0 - 2) + 4(4 - 1)` |
| `frey_stability`          | `frey_stability_from_max_subline_input`   | the maximal subline degree equals the maximal branch multiplicity |
| `quillen_nogo`            | `quillen_nogo_from_anomaly_formula`       | the Quillen anomaly is *defined* by the zonal model formula `quillenAnomaly` |
-/

@[expose] public section

namespace ArithCoh

/-- `relative_drr`, named after its actual input: a quadratic function `q` with bilinear
cross-effect `b` satisfying Serre symmetry `q(ω - L) = q(L)` has `2 q(L) = b(L, L) - b(ω, L)`.
No Deligne pairing geometry is involved. -/
alias relative_drr_from_quadraticity := relative_drr

/-- `soule_canonical_bounds`, named after its actual input: the Soulé inequality is a
hypothesis. -/
alias soule_canonical_from_soule_input := soule_canonical_bounds

/-- `frey_genus`, named after its actual input: the Riemann–Hurwitz identity is a hypothesis. -/
alias frey_genus_from_riemann_hurwitz := frey_genus

/-- `frey_stability`, named after its actual input: the identification of the maximal subline
degree with the maximal branch multiplicity is a hypothesis. -/
alias frey_stability_from_max_subline_input := frey_stability

/-- `quillen_nogo`, named after its actual input: the Quillen anomaly is the explicit zonal model
formula `quillenAnomaly` (a definition, not derived from analytic torsion). -/
alias quillen_nogo_from_anomaly_formula := quillen_nogo

end ArithCoh
