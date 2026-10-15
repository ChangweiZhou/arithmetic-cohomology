module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Degenerating abelian varieties — definitions I (Faltings §2)

Faltings, "Arakelov geometry on degenerating curves"
(J. reine angew. Math. 771 (2021), 65–84), §2 (pp. 66–67).

Mumford degeneration data, the exponential/lattice picture, the analytic
classification of tori, and the quotient torus `B`. Analytic claims are
NAMED hypotheses (opaque `Prop` parameters with proof fields); formal
consequences are proved in `DegAbelianVarieties_Lemma1.lean`. No `sorry`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.DegAbelian

/-- Mumford degeneration data ([4], recalled in Faltings §2, p. 66).

`G → S` semiabelian with generically good reduction; over the formal
completion `Ŝ` at `s`, `G = G̃ / ι(Y)` with `G̃` an extension
`0 → T → G̃ → A → 0` (`T` split torus, `A` abelian variety), `Y ⊂ X`
finite index, `ι = ι₁·ι₂ : Y → G̃(Ŝ)` with `ι₁` from a bilinear form
`b : X ⊗ Y → 𝒪(S⁰, G_m)`. -/
public structure MumfordDegenerationData where
  g : ℕ
  torusRank : ℕ
  abDim : ℕ
  rank_eq : torusRank + abDim = g
  rankY : ℕ
  /-- `Y ⊂ X` is a subgroup of finite index (recorded at rank level). -/
  rankY_le : rankY ≤ torusRank
  /-- `b(y,y)` regular and a nonunit at `s` for `y ≠ 0`. -/
  positivity : Prop
  /-- Ample `M` on `A` pulling back from an ample `L` on `G`, with theta
      series on the formal completion. -/
  ampleExists : Prop

/-- The exponential/lattice picture (§2, p. 67): `Y₀(s) = ker(exp)` free,
`Y₁(s) ⊂ Y₀(s)` the torus sublattice, maximal subtorus `T ⊂ G̃`,
`Y(s)/Y₁(s)` a lattice in `T/T₁`. -/
public structure ExponentialLatticeData (d : MumfordDegenerationData) where
  expKernel_free : Prop
  expKernel_generates : Prop
  sublat_basis : Prop
  maximalSubtorus : Prop
  quotientLattice : Prop

/-- Classification of complex analytic families of tori (§2, p. 67) —
NAMED analytic input. The three atomic claims are opaque `Prop`s; the
named content is that they hold. -/
public structure AnalyticTorusClassification (latLC homLat extTriv : Prop) : Prop where
  latLC_pf : latLC
  homLat_pf : homLat
  extTriv_pf : extTriv

/-- The analytic torus `B = (T/T₁)/(Y/Y₁)` (§2, p. 67) — NAMED. -/
public structure AnalyticTorusQuotient (isTorusClaim : Prop) : Prop where
  isTorus_pf : isTorusClaim

end ArithCoh.Faltings.Degenerating.DegAbelian
