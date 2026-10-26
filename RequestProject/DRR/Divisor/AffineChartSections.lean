module

public import RequestProject.DRR.Divisor.PositiveTwist
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.BaseChange
public import RequestProject.DRR.Divisor.AffineChartSectionsCore
public import RequestProject.DRR.Divisor.H0LinearSectionsCore

/-!
# Global sections of chart line bundles on an affine scheme

Let `Y` be an affine scheme with `B = Γ(Y, 𝒪_Y)`, and let `V` be a finite cover of `Y` by
quasi-compact, quasi-separated opens with quasi-compact pairwise intersections (for instance affine
opens). For a chart cocycle `k` on `V`, the global sections `ChartSec V k ⊤` of the chart line
bundle `chartModule V k` are a `B`-module.

* **`chartLoc_isLocalizedModule` (chart sections localize).** If `D(r) ⊆ V l₀`, then taking the
  `l₀`-th coordinate on `D(r)` is a localization of `ChartSec V k ⊤` at `r`. The proof works
  coordinatewise:
  - *vanishing* (`chartLoc_exists_pow`): every coordinate vanishes on `D(r)`, hence is killed by a
    power of `r` on its quasi-compact chart;
  - *extension* (`chartLoc_surj`): the coordinates of `r^n y` extend to the charts, and the
    compatibility defects are killed by a further power of `r`.
  Finitely many charts make both exponents uniform.
* **`chartMul_bijective`.** The coordinatewise product
  `ChartSec V k₁ ⊤ ⊗_B ChartSec V k₂ ⊤ ⟶ ChartSec V (k₁ k₂) ⊤` is bijective. Localized at each `r`
  with `D(r)` inside a chart it is the multiplication `B_r ⊗_B B_r ≅ B_r`, and these `r` generate
  the unit ideal.
* `chartSecTrivEquiv`: for a cocycle with trivial transitions, the global chart sections are `B`.
* **`chartSec_invertible`.** `ChartSec V k ⊤` is an invertible `B`-module, with inverse the chart
  sections of the inverse cocycle.

No quasi-coherence theory or tilde construction is used. The inputs are Mathlib's quasi-compact
vanishing and extension lemmas for the structure sheaf and the local-global principle
`bijective_of_isLocalized_span`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens} (k : ChartCocycle V)
  (r : Γ(Y, ⊤)) (l₀ : ι) (hr : Y.basicOpen r ≤ V l₀)

include hr in
include hr in
include hr in
include hr in
include hr in
section Mul

open scoped TensorProduct

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens}
  {k₁ k₂ k : ChartCocycle V}
  (hk : ∀ i j, k.transition i j = k₁.transition i j * k₂.transition i j)

@[simp] lemma chartMul_tmul (a : ChartSec V k₁ ⊤) (b : ChartSec V k₂ ⊤) :
    chartMul hk (a ⊗ₜ b) = chartSecMul hk a b := rfl

variable (V) in
end Mul


section Invertible

open scoped TensorProduct

end Invertible

end ArithCoh.DRR.Divisor
