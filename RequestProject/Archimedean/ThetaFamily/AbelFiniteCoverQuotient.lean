module

public import RequestProject.Archimedean.ThetaFamily.AbelFiniteTransitionSpan

/-! The local Abel lifts glue modulo the finite actual transition span.
A later path telescope uses this explicit global quotient-valued function. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ
local instance abelFiniteQuotientPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Choose an inner disk through the point, then take its actual lift modulo
all compact-overlap transitions from the given finite covering family. -/
def abelCoverQuotientValue (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (hF : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ F,
      q ∈ (D.inner C σ hSmooth).domain C σ hSmooth)
    (q : ComplexRationalPoint C σ) : V ⧸ abelFiniteTransitionSpan C σ hSmooth p F :=
  let D := Classical.choose (hF q)
  let hD := Classical.choose_spec (hF q)
  (abelFiniteTransitionSpan C σ hSmooth p F).mkQ
    (anchoredLocalAbelLift C σ hSmooth p D.outer
      ⟨q, D.core_subset_outer C σ hSmooth (D.inner_subset_core C σ hSmooth hD.2)⟩)

/-- Every compact core of the covering family computes the same quotient value. -/
theorem abelCoverQuotientValue_eq (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (hF : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ F,
      q ∈ (D.inner C σ hSmooth).domain C σ hSmooth)
    (D : AbelCompactChartDisk C σ hSmooth) (hD : D ∈ F)
    (q : ComplexRationalPoint C σ) (hq : q ∈ D.core C σ hSmooth) :
    abelCoverQuotientValue C σ hSmooth p F hF q =
      (abelFiniteTransitionSpan C σ hSmooth p F).mkQ
        (anchoredLocalAbelLift C σ hSmooth p D.outer
          ⟨q, D.core_subset_outer C σ hSmooth hq⟩) := by
  let E := Classical.choose (hF q)
  have hE := Classical.choose_spec (hF q)
  exact anchoredLocalAbelLift_mkQ_eq C σ hSmooth p F D E hD hE.1
    ⟨q, hq, E.inner_subset_core C σ hSmooth hE.2⟩

/-- Compact interval subdivision uses this very finite inner-disk cover. -/
theorem exists_abelFiniteCoverPathSubdivision
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (hF : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ F,
      q ∈ (D.inner C σ hSmooth).domain C σ hSmooth)
    {p q : ComplexRationalPoint C σ} (γ : Path p q) :
    ∃ (t : ℕ → Set.Icc (0 : ℝ) 1) (n : ℕ) (d : Fin n → ↥F),
      t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ j : Fin n, MapsTo γ (Icc (t j.val) (t (j.val + 1)))
        (((d j).val.inner C σ hSmooth).domain C σ hSmooth) := by
  classical
  let U (D : ↥F) : Set (Set.Icc (0 : ℝ) 1) :=
    γ ⁻¹' (D.val.inner C σ hSmooth).domain C σ hSmooth
  have hU (D : ↥F) : IsOpen (U D) :=
    ((D.val.inner C σ hSmooth).isOpen_domain C σ hSmooth).preimage γ.continuous
  have hc : univ ⊆ ⋃ D : ↥F, U D := by
    intro t _
    obtain ⟨D, hD, ht⟩ := hF (γ t)
    exact mem_iUnion.mpr ⟨⟨D, hD⟩, ht⟩
  obtain ⟨t, h0, hmono, ⟨n, hn⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU hc
  choose d hd using fun j : Fin n => hseg j.val
  exact ⟨t, n, d, h0, hn n le_rfl, hmono, hd⟩

end ArithCoh.Archimedean.ThetaFamily
