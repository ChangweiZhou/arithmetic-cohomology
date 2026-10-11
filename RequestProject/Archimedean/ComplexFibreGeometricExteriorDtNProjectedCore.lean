module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNShiftRange
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option autoImplicit false

/-!
# Projected Robin solver on the genuine closed positive operator graph

For a closed Green-positive graph G in a complete real Hilbert space,
the actual addition map (u,n) ↦ u+n has closed range and the sharp
lower bound ‖(u,n)‖ ≤ ‖u+n‖. Consequently it has a bounded inverse
onto its range. Orthogonal projection onto that range constructs,
for EVERY datum f, a unique best-approximate graph solution.

The residual is orthogonal to all graph shifts and the solution is
uniformly contractive in the original product graph norm. No
surjectivity or elliptic regularity is assumed.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace ArithCoh.Archimedean.GeometricShiftRange

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Green positivity and graph completeness imply that the exact
shifted graph image is a CLOSED real linear subspace. -/
theorem graphSum_range_isClosed (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2) :
    IsClosed ((graphSum G).range : Set V) := by
  rw [← graphSum_closedRange G hClosed hPositive]
  exact (graphSum G).range.isClosed_topologicalClosure

/-- The original geometric graph sum, as a bounded equivalence onto its
actual CLOSED range (not an unjustified equivalence onto all V). -/
noncomputable def graphSumRangeEquiv (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2) :
    G ≃L[ℝ] (graphSum G).range := by
  letI : CompleteSpace G := hClosed.completeSpace_coe
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  let S : G →L[ℝ] (graphSum G).range :=
    (graphSum G).codRestrict (graphSum G).range
      (fun p => ⟨p, rfl⟩)
  have hinj : S.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    apply (graphSum_antilipschitz G hPositive).injective
    exact congrArg Subtype.val hxy
  have hsurj : S.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ := hy
    refine ⟨p, ?_⟩
    apply Subtype.ext
    exact hp
  exact ContinuousLinearEquiv.ofBijective S hinj hsurj

/-- The exact projected Robin solution is an element of the
ORIGINAL graph closure, not a separately declared extension. -/
noncomputable def projectedGraphPair (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) : G := by
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  exact (graphSumRangeEquiv G hClosed hPositive).symm
    ((graphSum G).range.orthogonalProjection f)

/-- Exact shifted value: the orthogonal projection of the requested
datum onto the genuine closed shifted range. -/
theorem graphSum_projectedGraphPair (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) :
    graphSum G (projectedGraphPair G hClosed hPositive f) =
      ((graphSum G).range.orthogonalProjection f : V) := by
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  have h := (graphSumRangeEquiv G hClosed hPositive).apply_symm_apply
    ((graphSum G).range.orthogonalProjection f)
  exact congrArg Subtype.val h

/-- The norm of the actual closed graph pair is bounded by
the boundary forcing, uniformly over the original geometry. -/
theorem projectedGraphPair_norm_le (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) :
    ‖projectedGraphPair G hClosed hPositive f‖ ≤ ‖f‖ := by
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  calc
    ‖projectedGraphPair G hClosed hPositive f‖ ≤
        ‖graphSum G (projectedGraphPair G hClosed hPositive f)‖ :=
      graphSum_lower G hPositive _
    _ = ‖(graphSum G).range.orthogonalProjection f‖ := by
      rw [graphSum_projectedGraphPair]
    _ ≤ ‖f‖ := (graphSum G).range.norm_orthogonalProjection_apply_le f

/-- The residual of the canonical projected Robin solution
annihilates EVERY original closed-graph boundary/normal sum. -/
theorem projectedGraphPair_residual_orthogonal
    (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (f : V) (p : G) :
    inner ℝ (f - graphSum G (projectedGraphPair G hClosed hPositive f))
      (p.val.1 + p.val.2) = 0 := by
  letI : CompleteSpace (graphSum G).range :=
    (graphSum_range_isClosed G hClosed hPositive).completeSpace_coe
  rw [graphSum_projectedGraphPair]
  exact (graphSum G).range.starProjection_inner_eq_zero f
    (graphSum G p) (LinearMap.mem_range_self (graphSum G).toLinearMap p)

/-- If no shifted defect exists, the projected solver becomes the
exact Robin inverse. This separates an already constructed map
from the sole remaining weak elliptic regularity gate. -/
theorem graphSum_projectedGraphPair_exact_of_surjective
    (G : Submodule ℝ (V × V))
    (hClosed : IsClosed (G : Set (V × V)))
    (hPositive : ∀ p : G, 0 ≤ inner ℝ p.val.1 p.val.2)
    (hSurj : Function.Surjective (graphSum G))
    (f : V) :
    graphSum G (projectedGraphPair G hClosed hPositive f) = f := by
  have hR : (graphSum G).range = ⊤ :=
    LinearMap.range_eq_top.mpr hSurj
  rw [graphSum_projectedGraphPair]
  exact Subtype.ext_iff.mp ((graphSum G).range.orthogonalProjection_starProjection_eq_self
    (by rw [hR]; trivial))

end ArithCoh.Archimedean.GeometricShiftRange

end
