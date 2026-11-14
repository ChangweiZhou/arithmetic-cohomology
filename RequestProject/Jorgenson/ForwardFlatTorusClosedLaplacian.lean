module

public import RequestProject.Jorgenson.ForwardFlatTorusDifferentialPolynomial
public import RequestProject.Jorgenson.ForwardHilbertDiagonalSelfAdjoint

/-!
# Closure of the actual finite-trigonometric differential graph

UNCOMPILED CANDIDATE. The initial graph is formed from actual quotient
polynomials and their literal real-coordinate differential values. Its
closure, not a postulated spectral list, defines the operator. The proved
finite-polynomial calculation then identifies its closed graph and yields
self-adjointness. Complex-period geometric metric/volume identification
and the regularized determinant remain separate.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHilbertDiagonal

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev FlatTorusL2 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

theorem flatTorusPolynomial_L2 (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    ContinuousMap.toLp 2 volume ℂ (flatTorusPolynomial s c) =
      ∑ k ∈ s, c k • UnitAddTorus.mFourierLp 2 k := by
  simp only [flatTorusPolynomial, map_sum, map_smul, UnitAddTorus.mFourierLp]

theorem flatTorusDifferentialPolynomial_L2 (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    ContinuousMap.toLp 2 volume ℂ (flatTorusDifferentialPolynomial a b s c) =
      ∑ k ∈ s, (c k * (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) •
        UnitAddTorus.mFourierLp 2 k := by
  rw [flatTorusDifferentialPolynomial_eq, flatTorusPolynomial_L2]

/-- A pair formed from the actual function and its literal differential value. -/
def flatTorusDifferentialPair (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) : FlatTorusL2 × FlatTorusL2 :=
  (ContinuousMap.toLp 2 volume ℂ (flatTorusPolynomial s c),
    ContinuousMap.toLp 2 volume ℂ (flatTorusDifferentialPolynomial a b s c))

theorem flatTorusDifferentialPair_eq (a b : ℝ) (s : Finset FlatTorusFrequency)
    (c : FlatTorusFrequency → ℂ) :
    flatTorusDifferentialPair a b s c =
      ∑ k ∈ s, c k • (UnitAddTorus.mFourierLp 2 k,
        (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) • UnitAddTorus.mFourierLp 2 k) := by
  unfold flatTorusDifferentialPair
  rw [flatTorusPolynomial_L2, flatTorusDifferentialPolynomial_L2]
  rw [prod_mk_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Prod.ext
  · rfl
  · change (c k * (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) •
        UnitAddTorus.mFourierLp 2 k =
      c k • ((flatTorusEigenvalue a b (k 0) (k 1) : ℂ) • UnitAddTorus.mFourierLp 2 k)
    exact (smul_smul _ _ _).symm

/-- The initial differential graph on the actual finite polynomial test domain. -/
def flatTorusDifferentialCore (a b : ℝ) : Submodule ℂ (FlatTorusL2 × FlatTorusL2) :=
  Submodule.span ℂ (Set.range (fun p :
    Finset FlatTorusFrequency × (FlatTorusFrequency → ℂ) =>
      flatTorusDifferentialPair a b p.1 p.2))

/-- Identification of the actual differential core is proved from differentiation. -/
theorem flatTorusDifferentialCore_eq (a b : ℝ) :
    flatTorusDifferentialCore a b =
      Submodule.span ℂ (Set.range (fun k : FlatTorusFrequency =>
        (UnitAddTorus.mFourierLp 2 k,
          (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) • UnitAddTorus.mFourierLp 2 k))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, c⟩, rfl⟩
    change flatTorusDifferentialPair a b s c ∈ _
    rw [flatTorusDifferentialPair_eq]
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hk : flatTorusDifferentialPair a b {k} (fun _ => 1) ∈
        flatTorusDifferentialCore a b :=
      Submodule.subset_span ⟨({k}, fun _ => 1), rfl⟩
    simpa only [flatTorusDifferentialPair_eq, Finset.sum_singleton, one_smul] using hk

theorem flatTorusDifferentialCore_closure (a b : ℝ) :
    (flatTorusDifferentialCore a b).topologicalClosure =
      diagonalGraph (UnitAddTorus.mFourierBasis (d := Fin 2))
        (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) := by
  rw [flatTorusDifferentialCore_eq]
  simpa only [UnitAddTorus.coe_mFourierBasis] using
    diagonalGraph_finite_span_closure (UnitAddTorus.mFourierBasis (d := Fin 2))
      (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ))

/-- The closed operator is defined from the actual differential graph closure. -/
def flatTorusClosedLaplacian (a b : ℝ) : FlatTorusL2 →ₗ.[ℂ] FlatTorusL2 :=
  (flatTorusDifferentialCore a b).topologicalClosure.toLinearPMap

/-- The spectral representation is a theorem about that constructed operator. -/
theorem flatTorusClosedLaplacian_eq_diagonal (a b : ℝ) :
    flatTorusClosedLaplacian a b =
      diagonalOperator (UnitAddTorus.mFourierBasis (d := Fin 2))
        (fun k => (flatTorusEigenvalue a b (k 0) (k 1) : ℂ)) := by
  unfold flatTorusClosedLaplacian
  rw [flatTorusDifferentialCore_closure]
  rfl

theorem flatTorusClosedLaplacian_graph (a b : ℝ) :
    (flatTorusClosedLaplacian a b).graph =
      (flatTorusDifferentialCore a b).topologicalClosure := by
  rw [flatTorusClosedLaplacian_eq_diagonal, diagonalOperator_graph,
    flatTorusDifferentialCore_closure]

/-- The constructed differential closure has the complete Fourier-coordinate graph. -/
theorem flatTorusClosedLaplacian_mem_graph (a b : ℝ) (f g : FlatTorusL2) :
    (f, g) ∈ (flatTorusClosedLaplacian a b).graph ↔
      ∀ k : FlatTorusFrequency,
        inner ℂ (UnitAddTorus.mFourierLp 2 k) g =
          (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) *
            inner ℂ (UnitAddTorus.mFourierLp 2 k) f := by
  rw [flatTorusClosedLaplacian_eq_diagonal, diagonalOperator_graph]
  change (∀ k, inner ℂ (UnitAddTorus.mFourierBasis (d := Fin 2) k) g =
    (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) *
      inner ℂ (UnitAddTorus.mFourierBasis (d := Fin 2) k) f) ↔ _
  simp only [UnitAddTorus.coe_mFourierBasis]

/-- Closedness refers to the actual differentiated-pair closure. -/
theorem flatTorusClosedLaplacian_isClosed (a b : ℝ) :
    (flatTorusClosedLaplacian a b).IsClosed := by
  rw [flatTorusClosedLaplacian_eq_diagonal]
  exact diagonalOperator_isClosed _ _

/-- The actual finite trigonometric domain is dense in the L2 carrier. -/
theorem flatTorusClosedLaplacian_dense_domain (a b : ℝ) :
    Dense ((flatTorusClosedLaplacian a b).domain : Set FlatTorusL2) := by
  rw [flatTorusClosedLaplacian_eq_diagonal]
  exact diagonalOperator_dense_domain _ _

/-- Self-adjointness is produced, with the full closed graph domain. -/
theorem flatTorusClosedLaplacian_selfAdjoint (a b : ℝ) :
    IsSelfAdjoint (flatTorusClosedLaplacian a b) := by
  rw [flatTorusClosedLaplacian_eq_diagonal]
  exact diagonalOperator_selfAdjoint (UnitAddTorus.mFourierBasis (d := Fin 2))
    (fun k => flatTorusEigenvalue a b (k 0) (k 1))

end ArithCoh.Jorgenson.ForwardFlatTorus
