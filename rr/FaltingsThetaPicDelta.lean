import FaltingsIfaceDelta
import RequestProject.Theta.Surface.FaltingsThetaPic

/-! # d5 bridge: Faltings' `‖θ‖(P₁ + … + P_g − Q)` on `X_σ` (rows D02/D04, milestone M8c)

d5 (`rr/FaltingsIfaceDelta.lean`) takes `thetaNorm : (Fin g → X_σ) → X_σ → ℝ` as a parameter.
This file supplies it: `xSigmaThetaNormPic h` is `thetaNormJac Ω (AJ(P₁ + … + P_g − Q) + κ)` for the
period matrix `Ω` of the non-degenerate chain marking of `X_σ` (`xSigmaMarking`) and the vector of
Riemann constants `κ` of the classical interface `RiemannClassical` (Riemann's theorem, trivial
stabiliser of `Θ`, Jacobi inversion; Prop fields only).

* `faltingsDeltaXSigma`: d5's `faltingsDelta` at `g = genus`, with this `thetaNorm`; `detNorm`
  (‖det ω_j(P_k)‖ for the Arakelov metric on `Ω¹`, G01/G05) is still a parameter.
* `faltingsDeltaXSigma_change_base`: it does not depend on the base point of the Abel–Jacobi map.
* `xSigmaThetaNormPic_exists_pos`: the θ-part of d5's general position is realised.

Not proved here (remaining D04 work, Faltings' own argument): a `FaltingsDeltaSpec` instance,
i.e. independence of the p.402 ratio from `Q` and the `P_j`; it needs Theorem 1 (T1-Θ, T1-iii).
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta

namespace ArithCoh.Faltings.Noether

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsThetaPicDeltaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsThetaPicDeltaCompact : CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsThetaPicDeltaT2 : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  [Nonempty (ComplexRationalPoint C σ)]

/-- The marking of `X_σ` (follow-up 21). -/
abbrev xSigmaMarkingD :=
  xSigmaMarking (C := C) (σ := σ) (hSmooth := hSmooth) (P := P) hConnected

/-- **`‖θ‖(P₁ + … + P_g − Q)` on `X_σ`** (p.402), from the classical interface. -/
def xSigmaThetaNormPic {p₀ : ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarkingD C σ hSmooth P hConnected).RiemannClassical p₀) :
    (Fin (genus (complexFibrePartitionHolAtlas C σ hSmooth P)) → ComplexRationalPoint C σ) →
      ComplexRationalPoint C σ → ℝ :=
  haveI := hConnected
  NondegChainMarking.thetaNormPic h

/-- **d5's δ(X_σ)** with the concrete `‖θ‖`; `detNorm` remains a parameter. -/
def faltingsDeltaXSigma {p₀ : ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarkingD C σ hSmooth P hConnected).RiemannClassical p₀)
    (detNorm : (Fin (genus (complexFibrePartitionHolAtlas C σ hSmooth P)) →
      ComplexRationalPoint C σ) → ℝ) : ℝ :=
  faltingsDelta C σ hSmooth P A hConnected (genus (complexFibrePartitionHolAtlas C σ hSmooth P))
    (xSigmaThetaNormPic C σ hSmooth P hConnected h) detNorm

/-- `‖θ‖` on `Pic_{g−1}(X_σ)`, hence d5's δ, does not depend on the base point of the
Abel–Jacobi map. -/
theorem xSigmaThetaNormPic_change_base {p₀ : ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarkingD C σ hSmooth P hConnected).RiemannClassical p₀)
    (p₁ : ComplexRationalPoint C σ) :
    xSigmaThetaNormPic C σ hSmooth P hConnected (haveI := hConnected; h.change_base p₁) =
      xSigmaThetaNormPic C σ hSmooth P hConnected h := by
  haveI := hConnected
  funext Pt Q
  exact NondegChainMarking.thetaNormPic_change_base h p₁ Pt Q

theorem faltingsDeltaXSigma_change_base {p₀ : ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarkingD C σ hSmooth P hConnected).RiemannClassical p₀)
    (p₁ : ComplexRationalPoint C σ)
    (detNorm : (Fin (genus (complexFibrePartitionHolAtlas C σ hSmooth P)) →
      ComplexRationalPoint C σ) → ℝ) :
    faltingsDeltaXSigma C σ hSmooth P A hConnected (haveI := hConnected; h.change_base p₁)
      detNorm = faltingsDeltaXSigma C σ hSmooth P A hConnected h detNorm := by
  unfold faltingsDeltaXSigma
  rw [xSigmaThetaNormPic_change_base]

/-- The θ-part of d5's general position: for every `Q`, some `P₁, …, P_g` have
`‖θ‖(P₁ + … + P_g − Q) > 0`. -/
theorem xSigmaThetaNormPic_exists_pos {p₀ : ComplexRationalPoint C σ}
    (h : haveI := hConnected; (xSigmaMarkingD C σ hSmooth P hConnected).RiemannClassical p₀)
    (Q : ComplexRationalPoint C σ) :
    ∃ Pt, 0 < xSigmaThetaNormPic C σ hSmooth P hConnected h Pt Q := by
  haveI := hConnected
  exact NondegChainMarking.exists_thetaNormPic_pos h Q

end ArithCoh.Faltings.Noether
