module

public import RequestProject.Archimedean.ComplexFibreBoundedCoordinates
public import RequestProject.Archimedean.ComplexFibreCoordinateOverlaps
public import Mathlib.Data.Finset.Max

/-!
# Compactness of the actual complex rational point space

Every genuine complex point lies in a standard projective chart. Among the
ratios evaluated there, choose one of maximal norm. The diagonal ratio is
one, so the chosen ratio is nonzero. The actual basic-open identity then
places the same point in the chosen chart. Lifting that point to the common
open and using the two-denominator product identity proves that all ratios
in the chosen chart have norm at most one, including zero numerator ratios.

Thus the finitely many actual images of the unit-bounded coordinate subsets
cover the existing `ComplexRationalPoint` type. Their previously established
compactness gives compactness for the explicitly installed analytic topology
`complexRationalPointTopology`. No topology on the underlying Zariski scheme
is used for this compactness conclusion, and no smoothness, dimension,
Hausdorffness, or compactness assumption is added.

The geometric normalization proof depends explicitly on the separate
`ComplexFibreCoordinateOverlaps` producer. This source must be checked only
after that producer and its dependencies have been accepted and preserved;
its import is not a claim that the producer has already been checked.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Every point of the actual complex fibre belongs to one of the actual
standard opens, by pullback of the finite projective standard-open cover. -/
theorem complexFibreCurveChartOpen_exists (x : complexFibre C σ) :
    ∃ i : Fin (C.dimension + 1), x ∈ complexFibreCurveChartOpen C σ i := by
  have hx : (complexFibreι C σ ≫ C.embedding) x ∈
      (⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨i, ?_⟩
  rw [complexFibreCurveChartOpen_eq_projective_preimage]
  exact hi

/-- Every genuine global complex point is the actual image of a point in a
standard chart whose actual projective-ratio coordinates all have norm at
most one. The change of chart retains the same over-`ℂ` scheme morphism. -/
theorem complexRationalPoint_exists_boundedCoordinates (p : ComplexRationalPoint C σ) :
    ∃ (j : Fin (C.dimension + 1))
      (p' : AffineSchemePoint (complexFibreMap C σ)
        (complexFibreCurveChartOpen C σ j)),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (complexFibreCurveChartOpen C σ j) p' = p ∧
        ∀ k, ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p'
          (complexFibreCurveCoordinateSection C σ j k)‖ ≤ 1 := by
  classical
  obtain ⟨i, hxi⟩ := complexFibreCurveChartOpen_exists C σ (p.val default)
  obtain ⟨pi, hpi⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ i) p.val p.property hxi
  let a : Fin (C.dimension + 1) → ℂ :=
    complexFibreCurveCoordinateEvaluation C σ i pi
  have hai : a i = 1 :=
    complexFibreCurveCoordinateSection_evaluation_self C σ i pi
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖a k‖) ⟨i, Finset.mem_univ i⟩
  have hone : (1 : ℝ) ≤ ‖a j‖ := by
    simpa only [hai, norm_one] using hmax i (Finset.mem_univ i)
  have hpos : 0 < ‖a j‖ := lt_of_lt_of_le zero_lt_one hone
  have hne : a j ≠ 0 := norm_pos_iff.mp hpos
  have hxj : p.val default ∈ complexFibreCurveChartOpen C σ j := by
    have h := (complexFibreCurveCoordinateSection_evaluation_ne_zero_iff C σ i j pi).mp hne
    rw [hpi] at h
    exact h
  obtain ⟨pj, hpj⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ)
    (complexFibreCurveChartOpen C σ j) p.val p.property hxj
  let W : (complexFibre C σ).Opens :=
    complexFibreCurveChartOpen C σ i ⊓ complexFibreCurveChartOpen C σ j
  have hi : W ≤ complexFibreCurveChartOpen C σ i := inf_le_left
  have hj : W ≤ complexFibreCurveChartOpen C σ j := inf_le_right
  have hxW : p.val default ∈ W := ⟨hxi, hxj⟩
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem (complexFibreMap C σ)
    W p.val p.property hxW
  have hqi : AffineSchemePoint.mapOfLE (complexFibreMap C σ) hi q = pi := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ
      (complexFibreCurveChartOpen C σ i)
    apply Subtype.ext
    change (AffineSchemePoint.mapOfLE (complexFibreMap C σ) hi q).1 ≫
      (complexFibreCurveChartOpen C σ i).ι =
        pi.1 ≫ (complexFibreCurveChartOpen C σ i).ι
    rw [AffineSchemePoint.mapOfLE_comp_ι, hq, hpi]
  have hqj : AffineSchemePoint.mapOfLE (complexFibreMap C σ) hj q = pj := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ
      (complexFibreCurveChartOpen C σ j)
    apply Subtype.ext
    change (AffineSchemePoint.mapOfLE (complexFibreMap C σ) hj q).1 ≫
      (complexFibreCurveChartOpen C σ j).ι =
        pj.1 ≫ (complexFibreCurveChartOpen C σ j).ι
    rw [AffineSchemePoint.mapOfLE_comp_ι, hq, hpj]
  refine ⟨j, pj, Subtype.ext hpj, ?_⟩
  intro k
  have hprod : a j * AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) pj
      (complexFibreCurveCoordinateSection C σ j k) = a k := by
    simpa only [hqi, hqj] using
      complexFibreCurveCoordinateSection_evaluation_comp_of_le C σ i j k hi hj q
  have hnorm : ‖a j‖ *
      ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) pj
        (complexFibreCurveCoordinateSection C σ j k)‖ = ‖a k‖ := by
    simpa only [norm_mul] using congrArg (fun z : ℂ => ‖z‖) hprod
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    ‖a j‖ * ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) pj
        (complexFibreCurveCoordinateSection C σ j k)‖ = ‖a k‖ := hnorm
    _ ≤ ‖a j‖ := hmax k (Finset.mem_univ k)
    _ = ‖a j‖ * 1 := (mul_one _).symm

/-- The finitely many actual images of the unit-bounded coordinate subsets
cover the unchanged type of genuine complex rational points. -/
theorem complexFibreCurveBoundedCoordinates_iUnion_eq_univ :
    (⋃ i : Fin (C.dimension + 1),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ
        (complexFibreCurveChartOpen C σ i) ''
        {p : AffineSchemePoint (complexFibreMap C σ)
          (complexFibreCurveChartOpen C σ i) |
          ∀ j, ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
            (complexFibreCurveCoordinateSection C σ i j)‖ ≤ 1}) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨i, q, hq, hb⟩ := complexRationalPoint_exists_boundedCoordinates C σ p
  exact Set.mem_iUnion.mpr ⟨i, ⟨q, hb, hq⟩⟩

/-- The actual complex-rational-point space is compact for its explicit
analytic topology, by the finite cover of compact bounded-coordinate images. -/
theorem complexRationalPoint_isCompact_univ :
    letI := complexRationalPointTopology C σ
    IsCompact (Set.univ : Set (ComplexRationalPoint C σ)) := by
  letI := complexRationalPointTopology C σ
  rw [← complexFibreCurveBoundedCoordinates_iUnion_eq_univ C σ]
  exact isCompact_iUnion fun i =>
    complexFibreCurveBoundedCoordinates_image_isCompact C σ i

/-- A compact-space witness for the existing point type with the analytic
topology explicitly selected. This is not a global topology instance. -/
theorem complexRationalPoint_compactSpace :
    letI := complexRationalPointTopology C σ
    CompactSpace (ComplexRationalPoint C σ) := by
  letI := complexRationalPointTopology C σ
  exact isCompact_univ_iff.mp (complexRationalPoint_isCompact_univ C σ)

end ArithCoh.Archimedean
