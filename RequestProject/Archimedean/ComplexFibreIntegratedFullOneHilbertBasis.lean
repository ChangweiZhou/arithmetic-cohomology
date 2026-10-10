module

public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneRangeBasis
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteWeakH1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Full actual degree-one Hilbert basis: positive modes plus harmonic modes

The accepted `ComplexFibreIntegratedFiniteWeakH1` proves that the orthogonal
complement of the original closed Dolbeault range is finite-dimensional,
using compactness of the *adjoint* graph. We reuse that theorem; it is NOT
reproved here.

The positive-range basis is the preceding draft producer, which constructs
normalized images of the original degree-zero resolvent Hilbert basis and
proves density in the genuine closed degree-one range. Taking the ordinary
finite orthonormal basis of the proved harmonic complement, the two
orthogonal families combine into a Hilbert basis of the entire original
degree-one integrated form Hilbert space.

No extra compactness, GAGA, sheaf cohomology or Quillen premise is supplied.
The source is a draft: its positive-range dependency and this assembly
must pass focused Lean compilation and logical-dependency audit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance fullOneBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "J" => {i : I // i.1 ≠ 1}
local notation "Q" => LinearMap.range (ContinuousLinearMap.toLinearMap (D))
local notation "V" => Qᗮ
local notation "bPos" => complexFibreIntegratedPositiveOneRangeHilbertBasis C σ hSmooth L P A H
local notation "bHarm" => stdOrthonormalBasis ℂ V

local instance fullOneBasisRangeClosed : IsClosed (Q : Set F) :=
  complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H

local instance fullOneBasisRangeComplete : CompleteSpace Q :=
  (complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth L P A H).completeSpace_coe

local instance fullOneBasisHarmonicFinite : FiniteDimensional ℂ V :=
  complexFibreIntegratedDbarRange_orthogonal_finiteDimensional C σ hSmooth L P A H

/-- The full degree-one Hilbert-space index is the disjoint union of
nonfixed resolvent modes and an actual finite harmonic orthonormal basis. -/
abbrev ComplexFibreIntegratedFullOneIndex :=
  Sum J (Fin (Module.finrank ℂ V))

/-- Both components are original degree-one form vectors, not abstract
symbolic spectral coordinates. -/
def complexFibreIntegratedFullOneVector :
    ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H → F
  | Sum.inl i => ((bPos i : Q) : F)
  | Sum.inr j => ((bHarm j : V) : F)

/-- The positive and harmonic vectors form one orthonormal family of
the actual full integrated degree-one form space. -/
theorem complexFibreIntegratedFullOneVector_orthonormal :
    Orthonormal ℂ (complexFibreIntegratedFullOneVector C σ hSmooth L P A H) := by
  let p := bPos
  let h := bHarm
  constructor
  · intro k
    cases k with
    | inl i =>
        change ‖(p i : Q)‖ = 1
        exact p.orthonormal.norm_eq_one i
    | inr j =>
        change ‖(h j : V)‖ = 1
        exact h.orthonormal.norm_eq_one j
  · intro k l hkl
    cases k with
    | inl i =>
        cases l with
        | inl j =>
            have hij : i ≠ j := by
              intro he
              exact hkl (congrArg Sum.inl he)
            change ⟪p i, p j⟫_ℂ = 0
            exact p.orthonormal.inner_eq_zero hij
        | inr j =>
            change ⟪((p i : Q) : F), ((h j : V) : F)⟫_ℂ = 0
            exact (Q).inner_right_of_mem_orthogonal (p i).property (h j).property
    | inr i =>
        cases l with
        | inl j =>
            change ⟪((h i : V) : F), ((p j : Q) : F)⟫_ℂ = 0
            exact (Q).inner_left_of_mem_orthogonal (p j).property (h i).property
        | inr j =>
            have hij : i ≠ j := by
              intro he
              exact hkl (congrArg Sum.inr he)
            change ⟪h i, h j⟫_ℂ = 0
            exact h.orthonormal.inner_eq_zero hij

/-- Positive components of the full indexed family generate a dense
submodule of the original closed differential image, by the actual
positive-range Hilbert basis. -/
theorem complexFibreIntegratedFullOneVector_range_le_span_closure :
    Q ≤ (Submodule.span ℂ
      (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H))).topologicalClosure := by
  let W : Submodule ℂ F :=
    Submodule.span ℂ (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H))
  let S : Submodule ℂ Q := Submodule.span ℂ (Set.range bPos)
  have hm : S.map (Q).subtype ≤ W := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hd : S.topologicalClosure = ⊤ := (bPos).dense_span
  have hc := Submodule.topologicalClosure_map (Q).subtypeL S
  intro x hx
  have ht : x ∈ S.topologicalClosure.map (Q).subtype := by
    rw [hd]
    exact ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  exact (Submodule.topologicalClosure_mono hm) (hc ht)

/-- The finite harmonic orthonormal basis spans the entire original
orthogonal complement, so every zero-mode direction belongs to the
algebraic span of the full indexed family. -/
theorem complexFibreIntegratedFullOneVector_harmonic_le_span :
    V ≤ Submodule.span ℂ
      (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H)) := by
  let W : Submodule ℂ F :=
    Submodule.span ℂ (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H))
  let S : Submodule ℂ V := Submodule.span ℂ (Set.range bHarm)
  have hm : S.map (V).subtype ≤ W := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  have hd : S = ⊤ := (bHarm).toBasis.span_eq
  intro x hx
  apply hm
  have hxmap : x ∈ S.map (V).subtype := by
    rw [hd]
    exact ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  exact hxmap

/-- Full spectral-family completeness follows from the previously
proved closed-range orthogonal decomposition, not an assumption that
the constructed vectors are complete. -/
theorem complexFibreIntegratedFullOneVector_span_closure :
    (Submodule.span ℂ
      (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H))).topologicalClosure =
        ⊤ := by
  let W : Submodule ℂ F :=
    Submodule.span ℂ (Set.range (complexFibreIntegratedFullOneVector C σ hSmooth L P A H))
  have hpos : Q ≤ W.topologicalClosure :=
    complexFibreIntegratedFullOneVector_range_le_span_closure C σ hSmooth L P A H
  have hharm : V ≤ W.topologicalClosure :=
    (complexFibreIntegratedFullOneVector_harmonic_le_span C σ hSmooth L P A H).trans
      W.le_topologicalClosure
  have hsum : Q ⊔ V = (⊤ : Submodule ℂ F) :=
    (complexFibreIntegratedDbarRange_isCompl_orthogonal
      C σ hSmooth L P A H).codisjoint.eq_top
  apply eq_top_iff.mpr
  rw [← hsum]
  exact sup_le hpos hharm

/-- A complete Hilbert basis for the actual degree-one Hilbert completion:
original positive TT* eigenmodes, plus exactly the finitely many original
harmonic classes. Geometric heat/zeta and GAGA are separate comparisons. -/
def complexFibreIntegratedFullOneHilbertBasis :
    HilbertBasis (ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H) ℂ F :=
  HilbertBasis.mk
    (complexFibreIntegratedFullOneVector_orthonormal C σ hSmooth L P A H)
    (by rw [complexFibreIntegratedFullOneVector_span_closure C σ hSmooth L P A H])

@[simp] theorem complexFibreIntegratedFullOneHilbertBasis_apply
    (i : ComplexFibreIntegratedFullOneIndex C σ hSmooth L P A H) :
    complexFibreIntegratedFullOneHilbertBasis C σ hSmooth L P A H i =
      complexFibreIntegratedFullOneVector C σ hSmooth L P A H i :=
  congrFun (HilbertBasis.coe_mk _ _) i

end ArithCoh.Archimedean
