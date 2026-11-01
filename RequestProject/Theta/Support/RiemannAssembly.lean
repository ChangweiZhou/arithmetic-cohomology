module

public import RequestProject.Theta.Support.RiemannWSubTheta

/-!
# Riemann's theorem, layer R12: assembly

Plan step R12 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). On any compact, Hausdorff, preconnected
surface with a finite holomorphic atlas and `0 < genus S`, for **every** non-degenerate chain marking
`m` and **every** base point `p₀`:

* **`NondegChainMarking.riemannClassical`**: `m.RiemannClassical p₀` (Riemann's theorem
  `riemann_theorem_const`, the trivial stabiliser `theta_stabilizer`, Jacobi inversion
  `jacobi_inversion`);
* **`NondegChainMarking.riemannConstant_eq_riemannConst₀`**: `riemannConstant h = κ₀` for every
  `h : m.RiemannClassical p₀`;
* **`NondegChainMarking.riemannVanishingMult`**: `RiemannVanishingMult h` for every such `h` (no
  genus hypothesis: `h` forces `0 < genus S`).

The `X_σ` corollaries **`xSigma_riemannClassical`**, **`xSigma_riemannVanishingMult`** are the instances
`S = complexFibrePartitionHolAtlas C σ hSmooth P`.
-/

@[expose] public noncomputable section

open Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

/-- **Riemann's theorem, the trivial stabiliser of `Θ` and Jacobi inversion** for every
non-degenerate chain marking and every base point, in positive genus. -/
theorem riemannClassical (m : NondegChainMarking S κ) (p₀ : M) (hg : 0 < genus S) :
    m.RiemannClassical p₀ :=
  ⟨⟨m.riemannConst₀ p₀, riemann_theorem_const m p₀ hg⟩, theta_stabilizer m p₀,
    jacobi_inversion m p₀⟩

theorem genus_pos_of_riemannClassical {m : NondegChainMarking S κ} {p₀ : M}
    (h : m.RiemannClassical p₀) : 0 < genus S :=
  Nat.pos_of_ne_zero fun h0 => not_riemannClassical_of_genus_eq_zero m p₀ h0 h

/-- **The vector of Riemann constants is `κ₀`**, whatever proof of `RiemannClassical` is used. -/
theorem riemannConstant_eq_riemannConst₀ {m : NondegChainMarking S κ} {p₀ : M}
    (h : m.RiemannClassical p₀) : riemannConstant h = m.riemannConst₀ p₀ :=
  (riemannConstant_unique h (riemann_theorem_const m p₀ (genus_pos_of_riemannClassical h))).symm

/-- **Riemann's vanishing theorem with multiplicities** for every proof `h` of `RiemannClassical`. -/
theorem riemannVanishingMult {m : NondegChainMarking S κ} {p₀ : M}
    (h : m.RiemannClassical p₀) : RiemannVanishingMult h := by
  classical
  intro e he
  refine ⟨zeroDivisor e he, ?_, fun p => ?_⟩
  · rw [ajSum_zeroDivisor, riemannConstant_eq_riemannConst₀]
  · rw [← card_zeroDivisor_eq e he p]

end NondegChainMarking

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance riemannAssemblyXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance riemannAssemblyXSigmaCompact :
    CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance riemannAssemblyXSigmaT2 :
    T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **Riemann's theorem on `X_σ`**: for every non-degenerate chain marking and every base point, in
positive genus. -/
theorem xSigma_riemannClassical
    [hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (m : NondegChainMarking (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) κ)
    (p₀ : ArithCoh.Archimedean.ComplexRationalPoint C σ)
    (hg : 0 < genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) :
    m.RiemannClassical p₀ :=
  m.riemannClassical p₀ hg

/-- **Riemann's vanishing theorem with multiplicities on `X_σ`**, for every proof of
`RiemannClassical`. -/
theorem xSigma_riemannVanishingMult
    [hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    {m : NondegChainMarking (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) κ}
    {p₀ : ArithCoh.Archimedean.ComplexRationalPoint C σ} (h : m.RiemannClassical p₀) :
    NondegChainMarking.RiemannVanishingMult h :=
  NondegChainMarking.riemannVanishingMult h

end XSigma

end ArithCoh.Theta
