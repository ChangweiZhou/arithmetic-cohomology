module

public import RequestProject.SerreLambda.S3BDualCycleSections

/-! The all-degree incoming map of the original S3B dual sheaf complex,
lifted to its actual cycle sheaf. Its section image is the kernel of the
prescribed Ext-class map, including the actual zero incoming map in degree zero. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The actual incoming differential is annihilated by the actual outgoing
differential, in every degree of the original complex. -/
theorem s3bDualIncomingBoundary_comp (q : ℕ) :
    (s3bDualSheafComplex R N F).d ((ComplexShape.up ℕ).prev q) q ≫
      s3bDualSheafDifferential R N F q = 0 := by
  simpa only [s3bDualSheafComplex_d R N F q] using
    (s3bDualSheafComplex R N F).d_comp_d ((ComplexShape.up ℕ).prev q) q (q + 1)

/-- The literal incoming map of the original complex, lifted through its
actual outgoing kernel. This retains degree zero without a replacement complex. -/
def s3bDualIncomingBoundarySheafMap (q : ℕ) :
    (s3bDualSheafComplex R N F).X ((ComplexShape.up ℕ).prev q) ⟶
      s3bDualCycleSheaf R N F q :=
  kernel.lift (s3bDualSheafDifferential R N F q)
    ((s3bDualSheafComplex R N F).d ((ComplexShape.up ℕ).prev q) q)
    (s3bDualIncomingBoundary_comp R N F q)

/-- Evaluation of the original all-degree kernel lift. -/
def s3bDualIncomingBoundarySection (V : (space R N).Opens) (q : ℕ) :
    Γ((s3bDualSheafComplex R N F).X ((ComplexShape.up ℕ).prev q), V)
      →ₗ[Γ(space R N, V)] Γ(s3bDualCycleSheaf R N F q, V) :=
  ((s3bDualIncomingBoundarySheafMap R N F q).val.app (op V)).hom

/-- Composing with the literal cycle inclusion recovers the original
incoming sheaf differential, with no change of representatives. -/
theorem s3bDualIncomingBoundarySheafMap_ι (q : ℕ) :
    s3bDualIncomingBoundarySheafMap R N F q ≫
      kernel.ι (s3bDualSheafDifferential R N F q) =
        (s3bDualSheafComplex R N F).d ((ComplexShape.up ℕ).prev q) q :=
  kernel.lift_ι _ _ _

/-- The original degree-zero incoming kernel lift is zero. -/
theorem s3bDualIncomingBoundarySheafMap_zero :
    s3bDualIncomingBoundarySheafMap R N F 0 = 0 := by
  apply (cancel_mono (kernel.ι (s3bDualSheafDifferential R N F 0))).mp
  rw [s3bDualIncomingBoundarySheafMap_ι, zero_comp]
  apply (s3bDualSheafComplex R N F).shape
  rw [CochainComplex.prev_nat_zero]
  simp

theorem s3bDualIncomingBoundarySection_zero (V : (space R N).Opens) :
    s3bDualIncomingBoundarySection R N F V 0 = 0 := by
  unfold s3bDualIncomingBoundarySection
  rw [s3bDualIncomingBoundarySheafMap_zero]
  rfl

/-- In positive degrees the all-degree incoming image is exactly the already
checked image of the original consecutive differential's kernel lift. -/
theorem s3bDualIncomingBoundarySection_range_succ (V : (space R N).Opens) (q : ℕ) :
    LinearMap.range (s3bDualIncomingBoundarySection R N F V (q + 1)) =
      LinearMap.range (s3bDualBoundarySection R N F V q) := by
  let incoming (m : ℕ) : (s3bDualSheafComplex R N F).X m ⟶
      s3bDualCycleSheaf R N F (q + 1) :=
    kernel.lift (s3bDualSheafDifferential R N F (q + 1))
      ((s3bDualSheafComplex R N F).d m (q + 1)) (by
        simpa only [s3bDualSheafComplex_d R N F (q + 1)] using
          (s3bDualSheafComplex R N F).d_comp_d m (q + 1) (q + 1 + 1))
  have hindex := congrArg
    (fun m : ℕ => LinearMap.range ((incoming m).val.app (op V)).hom)
    (CochainComplex.prev_nat_succ q)
  change LinearMap.range (s3bDualIncomingBoundarySection R N F V (q + 1)) =
    LinearMap.range ((incoming q).val.app (op V)).hom at hindex
  refine hindex.trans ?_
  have hmap : incoming q = s3bDualBoundarySheafMap R N F q := by
    apply (cancel_mono (kernel.ι (s3bDualSheafDifferential R N F (q + 1)))).mp
    dsimp only [incoming, s3bDualBoundarySheafMap]
    rw [kernel.lift_ι, kernel.lift_ι]
    exact s3bDualSheafComplex_d R N F q
  exact congrArg
    (fun f : (s3bDualSheafComplex R N F).X q ⟶ s3bDualCycleSheaf R N F (q + 1) =>
      LinearMap.range (f.val.app (op V)).hom) hmap

/-- The actual incoming section image is the kernel of the prescribed actual
Ext-class map in every degree. -/
theorem s3bDualIncomingBoundarySection_range (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    LinearMap.range (s3bDualIncomingBoundarySection R N F V q) =
      LinearMap.ker (s3bDualCycleExtMap R N F V hV a ha q) := by
  cases q with
  | zero =>
      rw [s3bDualIncomingBoundarySection_zero, LinearMap.range_zero,
        s3bDualCycleExtMap_ker_zero]
  | succ q =>
      rw [s3bDualIncomingBoundarySection_range_succ, s3bDualCycleExtMap_ker_succ]

end ArithCoh.SerreLambda
