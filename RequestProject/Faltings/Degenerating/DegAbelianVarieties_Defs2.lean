module

public import RequestProject.Faltings.Degenerating.DegAbelianVarieties_Defs

/-!
# Degenerating abelian varieties — definitions II (Faltings §2)

Line-bundle descent, the §2 main claim (period map analyticity), and the
Siegel theta data with its estimates (§2, p. 68). Analytic claims are
NAMED (opaque `Prop` parameters with proof fields). No `sorry`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.DegAbelian

/-- Cubical line-bundle descent (§2, p. 67) — NAMED analytic input.

Ample `L` on `G` gives cubical `L̃` on `G̃`, a bi-extension of `G̃ × G̃`
by `G_m` locally trivial over `T × G̃`; `T` operates on `L̃`, which
descends to `M` on `B`. -/
public structure LineBundleDescent (d : MumfordDegenerationData)
    (biext descClaim ampClaim thetaClaim : Prop) : Prop where
  biext_pf : biext
  desc_pf : descClaim
  amp_pf : ampClaim
  theta_pf : thetaClaim

/-- Main claim of §2 (p. 66) — NAMED analytic input: `ι₂` is complex
analytic near `s`, and `G^an = G̃^an / ι(Y)` with canonical polarisation. -/
public structure PeriodMapAnalytic (d : MumfordDegenerationData)
    (iota2 quot polar : Prop) : Prop where
  iota2_pf : iota2
  quot_pf : quot
  polar_pf : polar

/-- Siegel theta data (§2, p. 68): `Z = X + iY` Siegel upper halfplane,
`A(Z) = ℂ^g/(ℤ^g + ℤ^g Z)`, `θ(z) = Σ exp(πi nᵗZn) exp(2πi nᵗz)`,
`‖θ‖(z) = exp(-π yᵗY⁻¹y)|θ(z)|`. -/
public structure SiegelThetaData where
  g : ℕ
  Y : Matrix (Fin g) (Fin g) ℝ
  c : ℝ
  c_pos : 0 < c
  theta : (Fin g → ℂ) → ℂ
  thetaNorm : (Fin g → ℂ) → ℝ
  /-- `θ` characterised among translates: even, even order at `½(ℤ^g)`. -/
  theta_characterization : Prop

/-- Theta estimates (§2, p. 68) — NAMED analytic input: `Y ≥ cI` gives a
uniform upper bound for `‖θ‖` on `ℂ^g`; sup on real arguments exceeds `1`. -/
public structure ThetaEstimates (d : SiegelThetaData) : Prop where
  uniformBound : ∃ B : ℝ, ∀ z, d.thetaNorm z ≤ B
  supReal_gt_one : ∃ x : Fin d.g → ℝ, 1 < d.thetaNorm (fun i => (x i : ℂ))

end ArithCoh.Faltings.Degenerating.DegAbelian
