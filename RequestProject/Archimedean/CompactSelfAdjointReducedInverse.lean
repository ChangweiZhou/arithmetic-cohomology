module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactClosedRange
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# A bounded reduced inverse from an actual compact self-adjoint resolvent

The closed range of 1 - R is exactly the orthogonal complement of its kernel.
Its restriction to that complement is a continuous linear equivalence, with
inverse continuity supplied by the proved positive lower bound. Composing the
inverse with R gives the genuine unshifted resolvent equation on the complement.
-/

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] (R : E →L[𝕜] E)

/-- The genuine orthogonal complement of the fixed-point kernel. -/
def compactResolventComplement : Submodule 𝕜 E :=
  (LinearMap.ker (1 - R : E →L[𝕜] E).toLinearMap)ᗮ

theorem compactResolvent_range_defect (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    LinearMap.range (1 - R : E →L[𝕜] E).toLinearMap = compactResolventComplement R := by
  unfold compactResolventComplement
  rw [ContinuousLinearMap.range_eq_orthogonal_ker_adjoint _ hcompact.isClosed_range_one_sub,
    ContinuousLinearMap.adjoint_one_sub, ContinuousLinearMap.isSelfAdjoint_iff'.mp hself]

theorem compactResolvent_defect_mem_complement (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) (x : E) :
    (1 - R : E →L[𝕜] E) x ∈ compactResolventComplement R := by
  rw [← compactResolvent_range_defect R hcompact hself]
  exact LinearMap.mem_range_self _ x

theorem compactResolvent_preserves_complement (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) {x : E} (hx : x ∈ compactResolventComplement R) :
    R x ∈ compactResolventComplement R := by
  have h := (compactResolventComplement R).sub_mem hx
    (compactResolvent_defect_mem_complement R hcompact hself x)
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_sub_cancel] using h

/-- The actual restriction of 1 - R, with both source and target the proved
orthogonal complement. -/
def compactResolventDefectOnComplement (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    compactResolventComplement R →L[𝕜] compactResolventComplement R :=
  ((1 - R : E →L[𝕜] E).comp (compactResolventComplement R).subtypeL).codRestrict
    (compactResolventComplement R)
    (fun x => compactResolvent_defect_mem_complement R hcompact hself x.val)

theorem compactResolventDefectOnComplement_bijective (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    Function.Bijective (compactResolventDefectOnComplement R hcompact hself) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : (x : E) - (y : E) ∈ LinearMap.ker (1 - R : E →L[𝕜] E).toLinearMap := by
      change (1 - R : E →L[𝕜] E) ((x : E) - (y : E)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have ho : (x : E) - (y : E) ∈ compactResolventComplement R :=
      (compactResolventComplement R).sub_mem x.property y.property
    exact (Submodule.orthogonal_disjoint
      (LinearMap.ker (1 - R : E →L[𝕜] E).toLinearMap)).le_bot ⟨hk, ho⟩
  · intro y
    have hy : (y : E) ∈ LinearMap.range (1 - R : E →L[𝕜] E).toLinearMap := by
      rw [compactResolvent_range_defect R hcompact hself]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    let N := LinearMap.ker (1 - R : E →L[𝕜] E).toLinearMap
    letI : CompleteSpace N := (1 - R : E →L[𝕜] E).isClosed_ker.completeSpace_coe
    obtain ⟨n, hn, m, hm, hxm⟩ := N.exists_add_mem_mem_orthogonal x
    refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
    have hn0 : (1 - R : E →L[𝕜] E) n = 0 := hn
    change (1 - R : E →L[𝕜] E) m = (y : E)
    calc
      _ = (1 - R : E →L[𝕜] E) x := by rw [hxm, map_add, hn0, zero_add]
      _ = _ := hx

/-- A continuous linear equivalence proved from compact closed range and
the actual lower bound, without an assumed inverse or coercivity constant. -/
def compactResolventDefectEquiv (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    compactResolventComplement R ≃L[𝕜] compactResolventComplement R := by
  let B := compactResolventDefectOnComplement R hcompact hself
  let e := LinearEquiv.ofBijective B.toLinearMap
    (compactResolventDefectOnComplement_bijective R hcompact hself)
  let c : ℝ := hcompact.exists_pos_bound_on_orthogonal_ker.choose
  have hc : 0 < c := hcompact.exists_pos_bound_on_orthogonal_ker.choose_spec.1
  have hb := hcompact.exists_pos_bound_on_orthogonal_ker.choose_spec.2
  apply e.toContinuousLinearEquivOfBounds ‖B‖ c⁻¹
  · intro x
    exact B.le_opNorm x
  · intro y
    have hbd := hb (e.symm y : E) (e.symm y).property
    have happ : (1 - R : E →L[𝕜] E) (e.symm y : E) = (y : E) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    rw [happ] at hbd
    change ‖(e.symm y : E)‖ ≤ c⁻¹ * ‖(y : E)‖
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hbd

theorem compactResolventDefectEquiv_apply (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) (x : compactResolventComplement R) :
    (compactResolventDefectEquiv R hcompact hself x : E) =
      (1 - R : E →L[𝕜] E) (x : E) := rfl

/-- R acts as an actual bounded linear operator on the same complement. -/
def compactResolventOnComplement (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    compactResolventComplement R →L[𝕜] compactResolventComplement R :=
  (R.comp (compactResolventComplement R).subtypeL).codRestrict
    (compactResolventComplement R)
    (fun x => compactResolvent_preserves_complement R hcompact hself x.property)

/-- The actual bounded operator (1 - R)^{-1} R on the complement. -/
def compactSelfAdjointReducedInverse (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) :
    compactResolventComplement R →L[𝕜] compactResolventComplement R :=
  (compactResolventDefectEquiv R hcompact hself).symm.toContinuousLinearMap.comp
    (compactResolventOnComplement R hcompact hself)

theorem compactSelfAdjointReducedInverse_defect (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) (f : compactResolventComplement R) :
    (1 - R : E →L[𝕜] E) (compactSelfAdjointReducedInverse R hcompact hself f : E) = R (f : E) :=
  congrArg Subtype.val ((compactResolventDefectEquiv R hcompact hself).apply_symm_apply
    (compactResolventOnComplement R hcompact hself f))

/-- This equation will place the reduced output in the actual unbounded
operator graph whenever R is the genuine shifted resolvent. -/
theorem compactSelfAdjointReducedInverse_resolvent (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) (f : compactResolventComplement R) :
    (compactSelfAdjointReducedInverse R hcompact hself f : E) =
      R ((compactSelfAdjointReducedInverse R hcompact hself f : E) + (f : E)) := by
  have hd := compactSelfAdjointReducedInverse_defect R hcompact hself f
  change (compactSelfAdjointReducedInverse R hcompact hself f : E) -
    R (compactSelfAdjointReducedInverse R hcompact hself f : E) = R (f : E) at hd
  calc
    _ = ((compactSelfAdjointReducedInverse R hcompact hself f : E) -
        R (compactSelfAdjointReducedInverse R hcompact hself f : E)) +
        R (compactSelfAdjointReducedInverse R hcompact hself f : E) := by abel
    _ = R (f : E) + R (compactSelfAdjointReducedInverse R hcompact hself f : E) := by rw [hd]
    _ = _ := by rw [map_add]; abel

theorem compactSelfAdjointReducedInverse_unique (hcompact : IsCompactOperator R)
    (hself : IsSelfAdjoint R) (f x : compactResolventComplement R)
    (hx : (x : E) = R ((x : E) + (f : E))) :
    x = compactSelfAdjointReducedInverse R hcompact hself f := by
  apply (compactResolventDefectEquiv R hcompact hself).injective
  apply Subtype.ext
  rw [compactResolventDefectEquiv_apply, compactResolventDefectEquiv_apply,
    compactSelfAdjointReducedInverse_defect]
  change (x : E) - R (x : E) = R (f : E)
  rw [map_add] at hx
  calc
    _ = (R (x : E) + R (f : E)) - R (x : E) := congrArg (fun z => z - R (x : E)) hx
    _ = _ := by abel

end ArithCoh.Archimedean
