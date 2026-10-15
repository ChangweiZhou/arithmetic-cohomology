module

public import RequestProject.Faltings.Calculus.ArakelovSetup
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Faltings "Calculus on Arithmetic Surfaces" — §1 roadmap named inputs

The objects the later sections (§§2–8) construct, as named input
structures. Claims (a)–(d) are stated over these in
`IntroRoadmap_ClaimsAB.lean` / `IntroRoadmap_ClaimsCD.lean`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable (X : ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- Named input for §1(a)/§4: the "volume" cohomology package.
`volH0 L` is the volume-`h⁰` from the axiomatic volume on
`Γ(X,L) ⊗ ℝ / Γ(X,L)` (§1(a)(i)); `volH1 L` the `H¹` correction.
The paper "mostly deals with the first cohomology group H¹ of a line
bundle, while classically the H⁰ plays the main role" (§1). -/
public structure CohomVolumeData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] (S : ArakelovSetup X Div) where
  volH0 : Div → ℝ
  volH1 : Div → ℝ
  vanishBound : ℝ
  vanish : ∀ L : Div, S.deg L > vanishBound → volH1 L = 0

/-- Named input for §1(a)(i): Quillen's analytic-torsion volume and
Arakelov's geometric volume, to be compared with our axiomatic one. -/
public structure VolumeData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] where
  volQuillen : Div → ℝ
  volArakelov : Div → ℝ

/-- Named input for §1(b)/§5 (Theorem 4): finite-place fibre data.
`fibre v` is the fibre `F_v`; `V v` the span of its irreducible
components; `ncomp v` their number; `ntHeight` the Néron–Tate height on
the Jacobian (§1(b): the intersection form "is related to the Néron–Tate
height on the Jacobian"; also obtained by Hriljac). -/
public structure FibreData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] where
  Place : Type
  fintype : Fintype Place
  fibre : Place → Div
  V : Place → Submodule ℝ Div
  fibre_mem : ∀ v, fibre v ∈ V v
  ncomp : Place → ℕ
  ncomp_pos : ∀ v, 0 < ncomp v
  jacRank : ℕ
  ntHeight : Div → ℝ

/-- Named input: the Θ-divisor on the Jacobian
(§1: "Our main tool will be the geometry of the Θ-divisor on the Jacobian
of a curve"). -/
public structure ThetaData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] where
  theta : Div

/-- Named input for §1(c)/§6: `hodgeDeg = deg p_*(ω_X)` is the degree of
the Hodge bundle; `disc` the discriminant contribution `δ`;
`distToDisc` the "distance to the discriminant locus" on complex moduli
space (§1(c): no explicit formula except for elliptic curves, §7). -/
public structure NoetherData (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] where
  hodgeDeg : ℝ
  disc : ℝ
  distToDisc : ℝ
  dist_nonneg : 0 ≤ distToDisc

end ArithCoh.Faltings.Calculus.Formal
