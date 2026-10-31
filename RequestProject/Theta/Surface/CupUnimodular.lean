module

public import RequestProject.Theta.Surface.CupDegree
public import RequestProject.Theta.Surface.LoopIntersection
public import RequestProject.Theta.Surface.ChordRealize
public import RequestProject.Theta.Surface.MarkingExistenceCharacters

/-!
# L3′: unimodularity of the intersection form, and the marking consequences

* **`cupMatrix_integral`**: under the Hodge input, the cup matrix `Q_rs = ∫ α_r ∧ α_s` of the dual
  character forms of a ℤ-basis of `Λ` is integral (`formWedge_eq_int` with the potentials modulo
  `ℤ` of `dualForm_modPotential`).
* **`loopIntersectionUnimodular_of_hodge`** (L3′): `det E = ±1`, from `Q Eᵀ = 1`
  (`areaMatrix_mul_intersection`) with `Q` and `E` integral.
* `loopArea_of_hodge`: L2 ∧ L3 under the Hodge input (with L2′ `loopIntersectionIntegral_of_hodge`).
* **`nonempty_nondegChainMarking_of_hodge`** (T6a) and `exists_symplecticMarking_of_hodge`
  (T6, still conditional on L6 `PrimitiveEmbeddable`).
* The `X_σ` versions: `loopIntersectionUnimodular_xSigma`, `loopArea_xSigma`,
  **`nonempty_nondegChainMarking_xSigma`**, `exists_symplecticMarking_xSigma`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Matrix
open ArithCoh.Jorgenson.Surface

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

section Hodge

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- **Cup integrality**: the cup matrix of every ℤ-basis of `Λ` is integral. -/
theorem cupMatrix_integral (hH : HodgeDecompositionExistsSmooth S) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (loopPeriods S)) (P : SmoothChartPartition S) :
    ∃ K : Matrix (Fin n) (Fin n) ℤ, K.map ((↑) : ℤ → ℝ) = cupMatrix b P.toChartPartition := by
  have h : ∀ r s, ∃ N : ℤ, cupMatrix b P.toChartPartition r s = N := fun r s =>
    formWedge_eq_int P (dualForm_isClosedForm b r) (dualForm_isClosedForm b s)
      (dualForm_modPotential b hH r).some (dualForm_modPotential b hH s).some
  choose K hK using h
  exact ⟨Matrix.of K, by ext r s; simp [hK]⟩

/-- **L3′**: the intersection matrix of every ℤ-basis of `Λ` is unimodular. -/
theorem loopIntersectionUnimodular_of_hodge (hH : HodgeDecompositionExistsSmooth S) :
    LoopIntersectionUnimodular S := by
  intro b E hE
  obtain ⟨P⟩ := exists_smoothChartPartition S
  obtain ⟨Q, hQ⟩ := cupMatrix_integral hH b P
  have h1 := areaMatrix_mul_intersection b rfl (isRealAreaMatrix_cupMatrix hH b P).2
  have hcast : ∀ (A B : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ),
      (A * B).map ((↑) : ℤ → ℝ) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [← hQ, ← hE, ← Matrix.transpose_map, ← hcast] at h1
  have h2 : Q * Eᵀ = 1 := by
    refine Matrix.map_injective (f := ((↑) : ℤ → ℝ)) Int.cast_injective ?_
    show (Q * Eᵀ).map ((↑) : ℤ → ℝ) = (1 : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ).map (↑)
    rw [h1]
    ext i j
    simp [Matrix.one_apply]
  have := congrArg Matrix.det h2
  rw [det_mul, det_one, det_transpose] at this
  exact isUnit_iff_exists_inv'.2 ⟨_, this⟩

/-- **L2 ∧ L3** under the Hodge input. -/
theorem loopArea_of_hodge (hH : HodgeDecompositionExistsSmooth S) :
    LoopAreaIntegral S ∧ LoopAreaUnimodular S :=
  loopArea_of_intersection hH (loopIntersectionIntegral_of_hodge hH)
    (loopIntersectionUnimodular_of_hodge hH)

variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- **T6a under the Hodge input**: a non-degenerate chain marking of rank `genus S`. -/
theorem nonempty_nondegChainMarking_of_hodge (hH : HodgeDecompositionExistsSmooth S)
    (hκ : Fintype.card κ = genus S) : Nonempty (NondegChainMarking S κ) :=
  nonempty_nondegChainMarking hκ (loopLatticeRank_of_hodge hH) (loopArea_of_hodge hH).1
    (loopArea_of_hodge hH).2

/-- **T6 under the Hodge input**, conditional on L6 (embedded representatives). -/
theorem exists_symplecticMarking_of_hodge (hH : HodgeDecompositionExistsSmooth S)
    (hκ : Fintype.card κ = genus S) (h6 : PrimitiveEmbeddable S) :
    ∃ m : SymplecticMarking S κ, GenusEqMarkingCard S m :=
  exists_symplecticMarking hκ (loopLatticeRank_of_hodge hH) (loopArea_of_hodge hH).1
    (loopArea_of_hodge hH).2 h6

end Hodge

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance cupXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ
local instance cupXSigmaCompact : CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
local instance cupXSigmaT2 : T2Space (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPoint_t2Space C σ

/-- **L3′ on `X_σ`**: the intersection form of the loop lattice is unimodular. -/
theorem loopIntersectionUnimodular_xSigma
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    LoopIntersectionUnimodular
      (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) :=
  loopIntersectionUnimodular_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected)

/-- **L2 ∧ L3 on `X_σ`**. -/
theorem loopArea_xSigma [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)) :
    LoopAreaIntegral (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) ∧
      LoopAreaUnimodular (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) :=
  loopArea_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected)

/-- **T6a on `X_σ`**: a non-degenerate chain marking of rank `genus`. -/
theorem nonempty_nondegChainMarking_xSigma
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ))
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) :
    Nonempty (NondegChainMarking
      (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) κ) :=
  nonempty_nondegChainMarking_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected) hκ

/-- **T6 on `X_σ`**, conditional on L6 (embedded representatives of primitive classes). -/
theorem exists_symplecticMarking_xSigma
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ))
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = genus (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P))
    (h6 : PrimitiveEmbeddable
      (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) :
    ∃ m : SymplecticMarking (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) κ,
      GenusEqMarkingCard (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) m :=
  exists_symplecticMarking_of_hodge (hodgeDecompositionExistsSmooth_xSigma hConnected) hκ h6

end XSigma

end ArithCoh.Theta
