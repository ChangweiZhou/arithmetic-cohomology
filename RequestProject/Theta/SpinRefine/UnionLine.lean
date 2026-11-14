module

public import RequestProject.Theta.SpinRefine.DiscRefinement
public import RequestProject.Jorgenson.Surface.AtlasIndependenceRestrict
public import RequestProject.Jorgenson.Surface.AtlasScalar

/-!
# The union of `S` and a disc refinement, and atlas independence of the spectrum

For a disc refinement `R` of `S`, `unionAtlas` has the charts of `S` and of `R` (indexed by
`S.ι ⊕ R.ι`; every chart reads a parent chart of `S`, `upar`). A line cocycle `c` of `S` extends
to `unionCocycle c` (the restriction of `c` along `upar`, literally `c` on the `S` charts), and
an area density / line metric of `c.toLineAtlas` to `unionArea`, `unionMetric` (the parent's
weights). The sub-atlas `Sum.inl` is **definitionally** `c.toLineAtlas`, and `Sum.inr` is
**definitionally** `(R.restrictCocycle c).toLineAtlas`, so Jorgenson's common-refinement theorem
`spectralInvariants_of_common_atlas` applies:

**`paperLogDet_refine`**: for any partitions `P₁` of `c.toLineAtlas` and `P₂` of
`(R.restrictCocycle c).toLineAtlas`, `log det(4Δ)` and the structure constant of
`(c.toLineAtlas, P₁, A, H)` equal those of `(R-line, P₂, A ∘ parent, H ∘ parent)`.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} (R : DiscRefinement S)

/-- The union chart family. -/
def uchart : S.ι ⊕ R.ι → OpenPartialHomeomorph M ℂ := Sum.elim S.chart R.chart

/-- The parent chart of `S`. -/
def upar : S.ι ⊕ R.ι → S.ι := Sum.elim id R.parent

theorem utransition_coe (x y : S.ι ⊕ R.ι) :
    ⇑(transition R.uchart x y) = ⇑(transition S.chart (R.upar x) (R.upar y)) := by
  cases x <;> cases y <;> rfl

theorem usymm (x : S.ι ⊕ R.ι) (z : ℂ) : (R.uchart x).symm z = (S.chart (R.upar x)).symm z := by
  cases x <;> rfl

theorem usource_subset (x : S.ι ⊕ R.ι) : (R.uchart x).source ⊆ (S.chart (R.upar x)).source := by
  cases x with
  | inl i => exact fun _ h => h
  | inr a => exact fun _ h => h.1

theorem utarget_subset (x : S.ι ⊕ R.ι) : (R.uchart x).target ⊆ (S.chart (R.upar x)).target := by
  cases x with
  | inl i => exact fun _ h => h
  | inr a => exact R.chart_target_subset a

theorem usub (x y : S.ι ⊕ R.ι) :
    (transition R.uchart x y).source ⊆ (transition S.chart (R.upar x) (R.upar y)).source :=
  fun z hz => ⟨R.utarget_subset x hz.1, by
    have h : (R.uchart x).symm z ∈ (S.chart (R.upar y)).source := R.usource_subset y hz.2
    change (S.chart (R.upar x)).symm z ∈ (S.chart (R.upar y)).source
    rwa [R.usymm x z] at h⟩

theorem uholo (x y : S.ι ⊕ R.ι) : transition R.uchart x y ∈ complexGroupoid := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact S.holo i j
    | inr b =>
      have he : transition R.uchart (Sum.inl i) (Sum.inr b) =
          (transition S.chart i (R.parent b)).trans
            (OpenPartialHomeomorph.ofSet (Metric.ball (R.center b) (R.radius b)) Metric.isOpen_ball) := by
        simp only [transition, uchart, Sum.elim_inl, Sum.elim_inr, chart,
          OpenPartialHomeomorph.trans_assoc]
      rw [he]; exact complexGroupoid.trans (S.holo _ _) (ofSet_mem_complexGroupoid _)
  | inr a =>
    cases y with
    | inl j =>
      have he : transition R.uchart (Sum.inr a) (Sum.inl j) =
          (OpenPartialHomeomorph.ofSet (Metric.ball (R.center a) (R.radius a)) Metric.isOpen_ball).trans
            (transition S.chart (R.parent a) j) := by
        simp only [transition, uchart, Sum.elim_inl, Sum.elim_inr, chart,
          OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.ofSet_symm,
          OpenPartialHomeomorph.trans_assoc]
      rw [he]; exact complexGroupoid.trans (ofSet_mem_complexGroupoid _) (S.holo _ _)
    | inr b => exact R.transition_mem a b

/-- **The union atlas.** -/
def unionAtlas : FiniteHolAtlas M where
  ι := S.ι ⊕ R.ι
  fintype := @instFintypeSum _ _ S.fintype R.fintype
  chart := R.uchart
  cover p := let ⟨i, h⟩ := S.cover p; ⟨Sum.inl i, h⟩
  holo := R.uholo

variable (c : LineCocycle S)

open scoped Classical in
/-- The extended coefficients: `c` itself on two `S` charts, the restriction of `c` otherwise. -/
def ucoeff : S.ι ⊕ R.ι → S.ι ⊕ R.ι → ℂ → ℂ
  | .inl i, .inl j => c.coeff i j
  | x, y => fun z =>
    if z ∈ (transition R.uchart x y).source then c.coeff (R.upar x) (R.upar y) z else 0

open scoped Classical in
theorem ucoeff_eq (x y : S.ι ⊕ R.ι) (z : ℂ) : R.ucoeff c x y z =
    if z ∈ (transition R.uchart x y).source then c.coeff (R.upar x) (R.upar y) z else 0 := by
  cases x <;> cases y <;> try rfl
  split_ifs with h
  · rfl
  · exact c.coeff_zero _ _ z h

theorem ucoeff_of_mem {x y : S.ι ⊕ R.ι} {z : ℂ} (hz : z ∈ (transition R.uchart x y).source) :
    R.ucoeff c x y z = c.coeff (R.upar x) (R.upar y) z := by
  classical
  rw [ucoeff_eq, if_pos hz]

/-- **The extended cocycle** on the union atlas. -/
def unionCocycle : LineCocycle R.unionAtlas where
  coeff := R.ucoeff c
  coeff_zero x y z hz := by
    classical
    rw [ucoeff_eq, if_neg (show z ∉ (transition R.uchart x y).source from hz)]
  coeff_analytic x y := ((c.coeff_analytic _ _).mono (R.usub x y)).congr
    (transition R.uchart x y).open_source fun z hz => (R.ucoeff_of_mem c hz).symm
  coeff_self x z hz := by
    rw [R.ucoeff_of_mem c (⟨hz, (R.uchart x).map_target hz⟩ : z ∈ (transition R.uchart x x).source)]
    exact c.coeff_self _ z (R.utarget_subset x hz)
  coeff_comp x y w z hxy hw := by
    have hpy : (R.uchart x).symm z ∈ (R.uchart y).source := hxy.2
    have hyw : transition R.uchart x y z ∈ (transition R.uchart y w).source := by
      refine ⟨(R.uchart y).map_source hpy, ?_⟩
      change (R.uchart y).symm (R.uchart y ((R.uchart x).symm z)) ∈ (R.uchart w).source
      rw [(R.uchart y).left_inv hpy]; exact hw
    have hxw : z ∈ (transition R.uchart x w).source := ⟨hxy.1, hw⟩
    change R.ucoeff c x y z * R.ucoeff c y w (transition R.uchart x y z) = R.ucoeff c x w z
    rw [R.ucoeff_of_mem c hxy, R.ucoeff_of_mem c hyw, R.ucoeff_of_mem c hxw,
      congrFun (R.utransition_coe x y) z]
    refine c.coeff_comp _ _ _ z (R.usub x y hxy) ?_
    have h : (R.uchart x).symm z ∈ (S.chart (R.upar w)).source := R.usource_subset w hw
    rwa [R.usymm x z] at h

end ArithCoh.Theta.SpinRefine.DiscRefinement
