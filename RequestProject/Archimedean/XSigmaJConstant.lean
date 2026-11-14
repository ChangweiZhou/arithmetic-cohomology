module

public import RequestProject.Archimedean.XSigmaSpinDatum
public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant
public import RequestProject.Archimedean.ComplexFibrePartitionHeatTraceCoefficients
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition

/-!
# `XSigmaJConstant`: Jorgenson's `J` is the same for all number-field curves of genus `g ≥ 3`

The shared cited input **C1**, restricted to number-field curves, for `jorgenson/branch`:

  J(X_σ) = 4 [ log det′Δ_S + ½ (log det*Δ_O − log vol) − log ‖θ[ε]‖²(0, Ω) ]

does not depend on the curve (Deligne, *Le déterminant de la cohomologie*, 11.3, constancy for
`g ≥ 3`; Jorgenson, Theorem 1.2 and (1.14); Moret-Bailly / Faltings (1.7)–(1.10)).
It is **stated, not proved, here.** See the docstring of `XSigmaJConstant` for the normalization.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance xSigmaJConstantTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- `log det′(4 • D*D)` for the repository operator `D*D = ∂̄*∂̄` of `(L, P, A, H)`, zero modes
omitted: `log det′(D*D) + ζ(0) · log 4`, with `ζ(0)` the value at `0` of the continued spectral
zeta function of `D*D` (equal to that of `4 • D*D`). Jorgenson's `Δ` is `4 • D*D`. -/
def xSigmaPaperLogDet (L : C.X.Modules) (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : ℝ :=
  Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) +
    Real.log 4 * (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H 0).re

/-- `‖θ[ε]‖²(0, Ω) = (det Im Ω)^{1/2} |θ[ε/2, ε'/2](0, Ω)|²` (`HalfChar.theta` is `thetaChar`
with characteristic `(ε/2, ε'/2)`); term for term Jorgenson's
`thetaCharNormSq Ω (ε/2) (ε'/2)` (`imMat Ω = Ω.map Complex.im`). -/
def xSigmaThetaCharNormSq {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (ε : ArithCoh.Theta.HalfChar κ) : ℝ :=
  Real.sqrt (Ω.map Complex.im).det * ‖ε.theta Ω 0‖ ^ 2

/-- **Jorgenson's `J` of `X_σ`**, for a spin datum `S` on `L` (frame partition `P`), a symplectic
marking `m` of the frame atlas, an area density `A` of `X_σ`, and a frame partition `PO` of `O`.
* `S`-part: `log det′(4 D*D)` on `L` with area `A` (read on `L`'s charts) and the metric
  `xSigmaSpinMetric S A` determined by `A` through `S`;
* `O`-part: `log det*(4 D*D)` on `O` with area `A` and the canonical unit metric, minus
  `log vol`, `vol = Σᵢ ∫ ρᵢ A` the unnormalized total area;
* θ-part: `Ω = periodMatrix m`, `ε` the spin characteristic of `S` with respect to `m`. -/
def xSigmaJ (L : C.X.Modules) (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (S : XSigmaSpinDatum C σ hSmooth L) (PO : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) κ) : ℝ :=
  4 * (xSigmaPaperLogDet C σ hSmooth L P (xSigmaAreaToLine C σ hSmooth L A)
        (xSigmaSpinMetric S (xSigmaAreaToLine C σ hSmooth L A)) +
      (xSigmaPaperLogDet C σ hSmooth O PO A (complexFibreCanonicalUnitMetric C σ hSmooth) -
        Real.log (complexFibrePartitionHeatAreaIntegral C σ hSmooth O PO A).re) / 2 -
      Real.log (xSigmaThetaCharNormSq (ArithCoh.Theta.periodMatrix _ m)
        (xSigmaSpinCharacteristic S P m)))

/-- **`XSigmaJConstant g` (cited input C1, restricted to number-field curves; NOT proved here).**

There is a constant `a` such that for every number field `K`, every projective flat relative
curve `C` over `𝓞_K` with smooth generic fibre, every embedding `σ : K → ℂ` with `X_σ` connected,
every line `L` on `C.X` with a spin structure `S : L ⊗ L ≅ K_{X_σ}` on `X_σ` (`XSigmaSpinDatum`)
with `h⁰(X_σ, L) = 0`, every frame partition `P` of `L` with `genus = g`, every symplectic marking
`m : SymplecticMarking` (rank `g = genus`) of the frame atlas, every frame partition `PO` of `O`
and **every smooth area density `A` of `X_σ`** (`ComplexFibreSmoothAreaDensity` on `O`: any
smooth positive density transforming by `|T'|²`, i.e. any conformal metric, unnormalized),
`xSigmaJ … = a`, provided `g ≥ 3`.

Sources: Deligne 11.3 (constancy for `g ≥ 3`), Jorgenson Thm 1.2 / (1.14), Moret-Bailly and
Faltings (1.7)–(1.10). This is the shared cited input C1 for `jorgenson/branch`
(`CitedDeligneC1`), restricted to number-field curves.

Nothing inside `xSigmaJ` is free: `ε` is the spin characteristic of `S` w.r.t. `m`
(`xSigmaSpinCharacteristic_spec`/`_unique`), `Ω = periodMatrix m`, the metric on `S` is
`(|h|²/A)^{1/2}` (the square root of the metric `A` induces on `K`), the metric on `O` is the
canonical unit metric, and the same `A` is used for `O` and `S`. Spin structures are those
carried by a line on `C.X` (defined over `K`); since `K` ranges over all number fields, base
change to a finite extension covers every spin structure of `X_σ`. Partitions are quantified over
since the quantities are partition-independent.

**Normalization.** The repository operator is `D*D = ∂̄*∂̄` (degree-0 pairing `∫ρAH|f|²`,
degree-1 pairing `∫ρH|c|²` on the `dz̄` coefficient, `∂_z̄ = ½(∂_x + i∂_y)`), which is `¼` of
Jorgenson's `Δ = −(4/A)∂∂̄` (for `O`; Jorgenson uses the same factor 4 for `S`). We **keep `D*D`
and add the explicit `ζ(0) · log 4` correction** (`xSigmaPaperLogDet`), exactly Jorgenson's
`paperLogDet = log det(4 • Δ_AtlasPort)`. `vol` is the unnormalized total area of `A`
(Jorgenson's `Lemma62Surface.vol`). The θ-term is `(det Im Ω)^{1/2} |θ[ε/2, ε'/2](0,Ω)|²`. Hence
`xSigmaJ` matches `surfacePaperJ` (`4 (paperLogDet_S + (paperLogDet_O − log vol)/2 − log ‖θ‖²)`)
term for term. -/
def XSigmaJConstant (g : ℕ) : Prop :=
  ∃ a : ℝ, ∀ (K : Type) [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
    (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)),
    letI := complexRationalPointTopology C σ
    ConnectedSpace (ComplexRationalPoint C σ) →
    ∀ (L : C.X.Modules), LocallyRankOne L →
    ∀ (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (S : XSigmaSpinDatum C σ hSmooth L),
      (xSigmaLineCocycle C σ hSmooth L P).h0 = 0 →
      ArithCoh.Theta.genus (xSigmaLineHolAtlas C σ hSmooth L P) = g →
    ∀ (m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) (Fin g))
      (PO : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
      (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)),
      3 ≤ g → xSigmaJ C σ hSmooth L P S PO A m = a

/-! ### Non-vacuity of the metric data -/

/-- Smooth area densities of `X_σ` exist, for every curve (no hypothesis). -/
theorem xSigmaJ_areaDensity_nonempty :
    Nonempty (ComplexFibreSmoothAreaDensity C σ hSmooth O) :=
  ⟨complexFibreSmoothAreaDensity C σ hSmooth O (complexFibreUnitLine_locallyRankOne C)⟩

/-- Frame partitions of `O` exist, for every curve. -/
theorem xSigmaJ_unitPartition_nonempty :
    Nonempty (ComplexFibreFiniteFramePartition C σ hSmooth O) :=
  ⟨complexFibreCanonicalUnitPartition C σ hSmooth⟩

/-- Frame partitions of every locally rank-one line exist. -/
theorem xSigmaJ_linePartition_nonempty (L : C.X.Modules) (hL : LocallyRankOne L) :
    Nonempty (ComplexFibreFiniteFramePartition C σ hSmooth L) :=
  complexFibre_exists_finite_frame_partition C σ hSmooth L hL

end ArithCoh.Archimedean
