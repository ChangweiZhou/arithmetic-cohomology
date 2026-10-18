module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Exact original sectionwise line frames and their genuine transition cocycle.
The record contains only module coordinates and restriction naturality. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Curves
open ArithCoh.Geom
universe u
variable {X : Scheme.{u}}

/-- An `𝒪_X`-module `L` is **free of rank one on the opens inside `U`**: `Γ(X, W)`-linear
identifications `Γ(L, W) ≃ Γ(X, W)` for `W ≤ U`, compatible with restriction. -/
structure ModuleTrivialOn (L : X.Modules) (U : X.Opens) where
  /-- The identification of sections (a local frame of `L` on `U`). -/
  e : ∀ W : X.Opens, W ≤ U → (Γ(L, W) ≃ₗ[Γ(X, W)] Γ(X, W))
  /-- Compatibility with restriction. -/
  res : ∀ (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : Γ(L, W)),
    e W' (h.trans hW) (L.presheaf.map (homOfLE h).op s) = resO h (e W hW s)

namespace ModuleTrivialOn
variable {L : X.Modules} {U : X.Opens}
/-- Restriction of a trivialisation to a smaller open. -/
def mono (t : ModuleTrivialOn L U) {V : X.Opens} (h : V ≤ U) : ModuleTrivialOn L V where
  e W hW := t.e W (hW.trans h)
  res W W' hW h' s := t.res W W' (hW.trans h) h' s

end ModuleTrivialOn
end ArithCoh.Curves

namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
section Transitions
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

lemma ModuleTrivialOn.symm_res (A : ModuleTrivialOn F U)
    (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : Γ(X, W)) :
    F.presheaf.map (homOfLE h).op ((A.e W hW).symm s) =
      (A.e W' (h.trans hW)).symm (resO h s) := by
  apply (A.e W' (h.trans hW)).injective
  rw [A.res W W' hW h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Scalar coordinate change on an arbitrary common subopen. -/
def lineTransition (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) : Γ(X,W) :=
  A.e W hU ((B.e W hV).symm 1)

lemma lineTransition_apply (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (s : Γ(F,W)) :
    A.e W hU s = lineTransition A B W hU hV * B.e W hV s := by
  have h : s = (B.e W hV s) • (B.e W hV).symm 1 := by
    apply (B.e W hV).injective
    simp
  calc
    A.e W hU s = A.e W hU ((B.e W hV s) • (B.e W hV).symm 1) := congrArg _ h
    _ = (B.e W hV s) * lineTransition A B W hU hV := by
      rw [map_smul]; rfl
    _ = _ := mul_comm _ _

lemma lineTransition_res (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W W' : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (h : W' ≤ W) :
    resO h (lineTransition A B W hU hV) =
      lineTransition A B W' (h.trans hU) (h.trans hV) := by
  unfold lineTransition
  rw [← A.res W W' hU h, ModuleTrivialOn.symm_res, map_one]

end Transitions
section Cocycle
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))

/-- Scalar transitions come from the given sheaf itself. -/
def lineFrameCocycle : ChartCocycle U where
  transition i j := lineTransition (A i) (A j) (U i ⊓ U j) inf_le_left inf_le_right
  identity i W h := by
    rw [lineTransition_res]
    exact LinearEquiv.apply_symm_apply _ _
  composition i j k W hi hj hk := by
    rw [lineTransition_res, lineTransition_res, lineTransition_res]
    exact (lineTransition_apply (A i) (A j) W hi hj (((A k).e W hk).symm 1)).symm

end Cocycle
end ArithCoh.RelativeCanonical
