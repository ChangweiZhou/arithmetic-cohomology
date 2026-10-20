import TemperedFundamentalGroups.Topology.CoveringCode
import Mathlib.Topology.Homotopy.Lifting

/-!
# Actual covering-code fibre transport along one model path

For the package's ORIGINAL `CoveringCode` objects, a path in the fixed model
special-fibre space induces an equivalence between its actual endpoint fibres.
The transport is natural for the ORIGINAL continuous `CoveringCode.Hom`, also
when its base map is a given continuous map between model spaces. It uses
unique path lifting and retains the topology stored in each covering code.

No new cover category, simplified total space, chosen discrete topology,
valuation extension, or tempered group is introduced. This is a single-path,
single-level primitive. It does not construct a path on a model special fibre,
coherent paths across semistable levels, or a basepoint isomorphism for the
whole tempered fibre functor. Those remain separate source obligations.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalTemperedCoverPath
open TemperedFundamentalGroups

variable {Z : Type u} [TopologicalSpace Z] {G : Type u} [Group G]
  {rho : G →* (Z ≃ₜ Z)}

/-- The actual unique lifted path in the actual cover's stored topology. -/
def pathLift (P : CoveringCode rho) {x y : Z} (gamma : Path x y)
    (e : P.fibre x) : C(unitInterval, P.carrier) :=
  P.isCoveringMap.liftPath gamma e.val (gamma.source.trans e.property.symm)

theorem pathLift_source (P : CoveringCode rho) {x y : Z}
    (gamma : Path x y) (e : P.fibre x) : pathLift P gamma e 0 = e.val :=
  P.isCoveringMap.liftPath_zero _ _ _

theorem pathLift_over (P : CoveringCode rho) {x y : Z}
    (gamma : Path x y) (e : P.fibre x) :
    P.proj ∘ pathLift P gamma e = gamma :=
  P.isCoveringMap.liftPath_lifts _ _ _

/-- Transport of the true endpoint fibre, via covering-space monodromy. -/
def fibreTransport (P : CoveringCode rho) {x y : Z} (gamma : Path x y) :
    P.fibre x → P.fibre y :=
  P.isCoveringMap.monodromy (.mk gamma)

@[simp] theorem fibreTransport_value (P : CoveringCode rho) {x y : Z}
    (gamma : Path x y) (e : P.fibre x) :
    (fibreTransport P gamma e).val = pathLift P gamma e 1 := rfl

/-- Reversal of the path provides actual bijectivity; no bijective fibre map
or topological comparison is assumed. -/
def endpointEquiv (P : CoveringCode rho) {x y : Z} (gamma : Path x y) :
    P.fibre x ≃ P.fibre y :=
  Equiv.ofBijective (fibreTransport P gamma)
    (P.isCoveringMap.monodromy_bijective (.mk gamma))

@[simp] theorem endpointEquiv_apply (P : CoveringCode rho) {x y : Z}
    (gamma : Path x y) (e : P.fibre x) :
    endpointEquiv P gamma e = fibreTransport P gamma e := rfl

/-- Transport depends on the actual path only up to endpoint-fixed homotopy. -/
theorem fibreTransport_homotopic (P : CoveringCode rho) {x y : Z}
    {gamma gamma' : Path x y} (h : gamma.Homotopic gamma') :
    fibreTransport P gamma = fibreTransport P gamma' := by
  have hq : Path.Homotopic.Quotient.mk gamma = .mk gamma' :=
    Path.Homotopic.Quotient.eq.mpr h
  exact congrArg P.isCoveringMap.monodromy hq

section Naturality
variable {Z' : Type u} [TopologicalSpace Z'] {G' : Type u} [Group G']
  {rho' : G' →* (Z' ≃ₜ Z')} {P : CoveringCode rho} {Q : CoveringCode rho'}
  (psi : C(Z,Z')) (r : G →* G') (h : CoveringCode.Hom P Q psi r)

/-- Unique path lifting forces the actual cover map to commute with lifts.
The base path is sent by the specified actual continuous model map. -/
theorem map_pathLift {x y : Z} (gamma : Path x y) (e : P.fibre x) :
    h.toFun ∘ pathLift P gamma e =
      pathLift Q (gamma.map psi.continuous) (h.fibreMap rfl e) := by
  apply (Q.isCoveringMap.eq_liftPath_iff _).mpr
  refine ⟨h.continuous_toFun.comp (pathLift P gamma e).continuous,?_,?_⟩
  · funext t
    change (h.toFun (pathLift P gamma e t)).val.fst = psi (gamma t)
    rw [h.fst_toFun]
    exact congrArg psi (congrFun (pathLift_over P gamma e) t)
  · change h.toFun (pathLift P gamma e 0) = h.toFun e.val
    rw [pathLift_source]

/-- Naturality on every original covering-code morphism, without selecting
components or changing any actual covering space. -/
theorem fibreTransport_natural {x y : Z} (gamma : Path x y) (e : P.fibre x) :
    h.fibreMap rfl (fibreTransport P gamma e) =
      fibreTransport Q (gamma.map psi.continuous) (h.fibreMap rfl e) := by
  apply Subtype.ext
  change h.toFun (pathLift P gamma e 1) =
    pathLift Q (gamma.map psi.continuous) (h.fibreMap rfl e) 1
  exact congrFun (map_pathLift psi r h gamma e) 1

/-- The endpoint equivalence is natural on the same genuine cover arrows. -/
theorem endpointEquiv_natural {x y : Z} (gamma : Path x y) (e : P.fibre x) :
    h.fibreMap rfl (endpointEquiv P gamma e) =
      endpointEquiv Q (gamma.map psi.continuous) (h.fibreMap rfl e) :=
  fibreTransport_natural psi r h gamma e
end Naturality
end Iut.SourceFaithful.LocalTemperedCoverPath
