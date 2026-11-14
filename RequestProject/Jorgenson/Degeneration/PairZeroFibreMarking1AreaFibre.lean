module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaCollapse
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaPlanarMain
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesRealize
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Loop

/-!
# The area pairing of the plumbed genus-2 fibre as a planar area integral

The `m`-th fibre `pz1Fib m` is cut into five measurable pieces, each in one chart:

* four exterior pieces in the flat charts `(a, b)`: the quarter squares `Qk k` of the fundamental
  square `[1/4, 5/4)²` minus the two closed squares `cSq1`, `cSq2` around the holes;
* one neck piece: the neck region `NR τ` (`z`, `τ/z ∈ [-3/8, 3/8]²`), which is exactly the part
  of the fibre over the two squares and the pure neck.

Every point of the fibre lies in exactly one piece (`pz1_hpart`), so by
`Area.formInner_eq_sum_regions`, **for every chart partition** (`pz1_formInner_planar`)

  `formInner (pz1Fib m) Pt (pz1W m j) (pz1W m k)
     = ∫_{ERc} f_j conj f_k + ∫_{NR} h_j conj h_k`,

with `(f_j, h_j) = toPlanar (pz1Form m j)`. With `Stokes.planar_area` this gives the two area
entries `(1,1)`, `(1,2)` of (β′) (`pz1_area_11`, `pz1_area_12`).
-/

@[expose] public noncomputable section

open Set Filter Topology Complex Metric MeasureTheory
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-! ### The fundamental square and its representatives -/

/-- The half-open fundamental square `[1/4, 5/4)²`. -/
abbrev fundSq : Set ℂ := Ico (1 / 4 : ℝ) (5 / 4) ×ℂ Ico (1 / 4 : ℝ) (5 / 4)

/-- The representative of a torus point in the fundamental square. -/
def fundRep (x : FlatTorus) : ℂ :=
  ((AddCircle.equivIco 1 (1 / 4 : ℝ) x.1 : ℝ) : ℂ) +
    ((AddCircle.equivIco 1 (1 / 4 : ℝ) x.2 : ℝ) : ℂ) * I

theorem fundRep_re (x : FlatTorus) : (fundRep x).re = AddCircle.equivIco 1 (1 / 4 : ℝ) x.1 := by
  simp [fundRep]

theorem fundRep_im (x : FlatTorus) : (fundRep x).im = AddCircle.equivIco 1 (1 / 4 : ℝ) x.2 := by
  simp [fundRep]

theorem fundRep_mem (x : FlatTorus) : fundRep x ∈ fundSq := by
  have h1 := (AddCircle.equivIco 1 (1 / 4 : ℝ) x.1).2
  have h2 := (AddCircle.equivIco 1 (1 / 4 : ℝ) x.2).2
  rw [mem_reProdIm, fundRep_re, fundRep_im]
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

theorem coe_equivIco (y : UnitAddCircle) :
    ((AddCircle.equivIco 1 (1 / 4 : ℝ) y : ℝ) : UnitAddCircle) = y :=
  (AddCircle.equivIco 1 (1 / 4 : ℝ)).symm_apply_apply y

theorem proj_fundRep (x : FlatTorus) : proj 1 one_pos (fundRep x) = x := by
  rw [proj_apply, fundRep_re, fundRep_im, div_one, coe_equivIco, coe_equivIco]

/-- **Uniqueness of the representative.** -/
theorem fundRep_eq {W : ℂ} (hW : W ∈ fundSq) {x : FlatTorus} (hx : proj 1 one_pos W = x) :
    fundRep x = W := by
  have hl := (proj_eq_proj_iff 1 one_pos).mp (hx.trans (proj_fundRep x).symm)
  obtain ⟨a, b, ha, hb⟩ := lat_re_im 1 one_pos hl
  have h1 := fundRep_mem x
  rw [mem_reProdIm] at hW h1
  simp only [sub_re, sub_im, mul_one] at ha hb
  have ha0 : a = 0 := by
    have h3 : (a : ℝ) < 1 := by linarith [hW.1.1, hW.1.2, h1.1.1, h1.1.2]
    have h4 : (-1 : ℝ) < a := by linarith [hW.1.1, hW.1.2, h1.1.1, h1.1.2]
    have : a < 1 := by exact_mod_cast h3
    have : -1 < a := by exact_mod_cast h4
    omega
  have hb0 : b = 0 := by
    have h3 : (b : ℝ) < 1 := by linarith [hW.2.1, hW.2.2, h1.2.1, h1.2.2]
    have h4 : (-1 : ℝ) < b := by linarith [hW.2.1, hW.2.2, h1.2.1, h1.2.2]
    have : b < 1 := by exact_mod_cast h3
    have : -1 < b := by exact_mod_cast h4
    omega
  rw [ha0] at ha
  rw [hb0] at hb
  apply Complex.ext <;> simp at ha hb <;> linarith

/-! ### The four quarter squares -/

/-- The lower corner of a quarter square. -/
def lo : Bool → ℝ
  | false => 1 / 4
  | true => 3 / 4

/-- The quarter square of the flat chart `k`. -/
abbrev Qk (k : Bool × Bool) : Set ℂ := Ico (lo k.1) (lo k.1 + 1 / 2) ×ℂ Ico (lo k.2) (lo k.2 + 1 / 2)

theorem lo_mem_offset (b : Bool) {t : ℝ} (ht : t ∈ Ico (lo b) (lo b + 1 / 2)) :
    offset b < t ∧ t < offset b + 1 := by
  cases b <;> simp only [lo, offset] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]

theorem Qk_subset_target (k : Bool × Bool) : Qk k ⊆ (torusChart 0 1 one_pos k).target := by
  intro W hW
  rw [mem_reProdIm] at hW
  rw [mem_torusChart_target, div_one]
  exact ⟨lo_mem_offset k.1 hW.1, lo_mem_offset k.2 hW.2⟩

theorem Qk_subset_fundSq (k : Bool × Bool) : Qk k ⊆ fundSq := by
  intro W hW
  rw [mem_reProdIm] at hW ⊢
  rcases k with ⟨a, b⟩
  cases a <;> cases b <;> simp only [lo] at hW <;>
    exact ⟨⟨by linarith [hW.1.1], by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩⟩

/-- The quarter of a point of the fundamental square. -/
def quarter (W : ℂ) : Bool × Bool := (decide (3 / 4 ≤ W.re), decide (3 / 4 ≤ W.im))

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem mem_Qk_iff_quarter {W : ℂ} (hW : W ∈ fundSq) (k : Bool × Bool) :
    W ∈ Qk k ↔ quarter W = k := by
  rw [mem_reProdIm] at hW
  rcases k with ⟨a, b⟩
  simp only [mem_reProdIm, quarter, Prod.mk.injEq]
  cases a <;> cases b <;> simp only [lo, mem_Ico, decide_eq_true_eq, decide_eq_false_iff_not,
    not_le] <;> constructor <;> intro h <;>
    first
    | (exact ⟨by linarith [h.1.2], by linarith [h.2.2]⟩)
    | (exact ⟨by linarith [h.1.1], by linarith [h.2.2]⟩)
    | (exact ⟨by linarith [h.1.2], by linarith [h.2.1]⟩)
    | (exact ⟨by linarith [h.1.1], by linarith [h.2.1]⟩)
    | (exact ⟨⟨by linarith [hW.1.1], by linarith [h.1]⟩, ⟨by linarith [hW.2.1], by linarith [h.2]⟩⟩)
    | (exact ⟨⟨h.1, by linarith [hW.1.2]⟩, ⟨by linarith [hW.2.1], by linarith [h.2]⟩⟩)
    | (exact ⟨⟨by linarith [hW.1.1], by linarith [h.1]⟩, ⟨h.2, by linarith [hW.2.2]⟩⟩)
    | (exact ⟨⟨h.1, by linarith [hW.1.2]⟩, ⟨h.2, by linarith [hW.2.2]⟩⟩)

/-- **A torus point lies in the flat chart `k` with coordinate in the quarter square `Qk k`
exactly when its representative lies in `Qk k`.** -/
theorem chart_mem_Qk_iff (k : Bool × Bool) (x : FlatTorus) {R : Set ℂ} (hR : R ⊆ Qk k) :
    (x ∈ (torusChart 0 1 one_pos k).source ∧ torusChart 0 1 one_pos k x ∈ R) ↔ fundRep x ∈ R := by
  constructor
  · rintro ⟨hs, hR'⟩
    have hp : proj 1 one_pos (torusChart 0 1 one_pos k x) = x := by
      rw [← torusChart_symm_eq_proj 1 one_pos k]; exact (torusChart 0 1 one_pos k).left_inv hs
    rw [fundRep_eq (Qk_subset_fundSq k (hR hR')) hp]
    exact hR'
  · intro h
    have ht := Qk_subset_target k (hR h)
    have hx : (torusChart 0 1 one_pos k).symm (fundRep x) = x := by
      rw [torusChart_symm_eq_proj, proj_fundRep]
    refine ⟨hx ▸ (torusChart 0 1 one_pos k).map_target ht, ?_⟩
    rw [← hx, (torusChart 0 1 one_pos k).right_inv ht]
    exact h

/-! ### Geometry of the two marked squares -/

section Geom

open Stokes

theorem pt_add_mem_fundSq {p : ℂ} (hp1 : 1 / 4 + 1 / 16 ≤ p.re) (hp2 : p.re ≤ 5 / 4 - 1 / 16)
    (hp3 : 1 / 4 + 1 / 16 ≤ p.im) (hp4 : p.im ≤ 5 / 4 - 1 / 16) {u : ℂ} (hu : ‖u‖ < 1) :
    p + (1 / 16 : ℂ) * u ∈ fundSq := by
  have h1 := Complex.abs_re_le_norm u
  have h2 := Complex.abs_im_le_norm u
  rw [abs_le'] at h1 h2
  rw [mem_reProdIm]
  simp only [add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
  norm_num
  constructor <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem Pt1_add_mem_fundSq {u : ℂ} (hu : ‖u‖ < 1) : Pt1 + (1 / 16 : ℂ) * u ∈ fundSq :=
  pt_add_mem_fundSq (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) hu

theorem Pt2_add_mem_fundSq {u : ℂ} (hu : ‖u‖ < 1) : Pt2 + (1 / 16 : ℂ) * u ∈ fundSq :=
  pt_add_mem_fundSq (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) hu

theorem pt_add_mem_sq_iff {p : ℂ} {u : ℂ} :
    p + (1 / 16 : ℂ) * u ∈ Icc (p.re - 6 / 256) (p.re + 6 / 256) ×ℂ
      Icc (p.im - 6 / 256) (p.im + 6 / 256) ↔ u ∈ cSqZ := by
  simp only [mem_reProdIm, mem_Icc, add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
    one_re, one_im]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    norm_num at a b c d ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    norm_num at a b c d ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Pt1_add_mem_cSq1_iff {u : ℂ} : Pt1 + (1 / 16 : ℂ) * u ∈ cSq1 ↔ u ∈ cSqZ := by
  rw [cSq1_eq]; exact pt_add_mem_sq_iff

theorem Pt2_add_mem_cSq2_iff {u : ℂ} : Pt2 + (1 / 16 : ℂ) * u ∈ cSq2 ↔ u ∈ cSqZ := by
  rw [cSq2_eq]; exact pt_add_mem_sq_iff

theorem Pt1_add_not_cSq2 {u : ℂ} (hu : ‖u‖ < 1) : Pt1 + (1 / 16 : ℂ) * u ∉ cSq2 := by
  intro h
  have := norm_le_of_cSq2 h
  have h2 := dist_Pt2_of_near_Pt1 (W := Pt1 + (1 / 16 : ℂ) * u) (by
    rw [add_sub_cancel_left, norm_mul]; norm_num; linarith)
  rw [dist_eq_norm] at h2
  linarith

theorem Pt2_add_not_cSq1 {u : ℂ} (hu : ‖u‖ < 1) : Pt2 + (1 / 16 : ℂ) * u ∉ cSq1 := by
  intro h
  have := norm_le_of_cSq1 h
  have h2 := dist_Pt1_of_near_Pt2 (W := Pt2 + (1 / 16 : ℂ) * u) (by
    rw [add_sub_cancel_left, norm_mul]; norm_num; linarith)
  rw [dist_eq_norm] at h2
  linarith

theorem mem_cSqZ_of_norm {w : ℂ} (h : ‖w‖ ≤ 3 / 8) : w ∈ cSqZ := by
  have h1 := (Complex.abs_re_le_norm w).trans h
  have h2 := (Complex.abs_im_le_norm w).trans h
  rw [abs_le] at h1 h2
  rw [mem_reProdIm, mem_Icc, mem_Icc]
  exact ⟨⟨by linarith [h1.1], h1.2⟩, ⟨by linarith [h2.1], h2.2⟩⟩

end Geom

/-! ### The pieces of the fibre -/

section Fibre

variable (m : ℕ)

theorem first_symm_one (u : ℂ) :
    (torusBase 1 one_pos).first.symm u = proj 1 one_pos (Stokes.Pt1 + (1 / 16 : ℂ) * u) := by
  rw [first_symm, eps_one, pt₁_one_Pt1]; push_cast; ring_nf

theorem second_symm_one (u : ℂ) :
    (torusBase 1 one_pos).second.symm u = proj 1 one_pos (Stokes.Pt2 + (1 / 16 : ℂ) * u) := by
  rw [second_symm, eps_one, pt₂_one_Pt2]; push_cast; ring_nf

theorem pz1Fib_inl_apply (i : Idx) (x : (torusBase 1 one_pos).exterior) :
    (pz1Fib m).chart (Sum.inl i) (exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x) =
      (torusBaseAtlas 1 one_pos).chart i x :=
  T1Fib_inl_apply (pzN₁.parameter m) i x

theorem pz1Fib_inr_apply (z : (pzN₁.parameter m).neck) :
    (pz1Fib m).chart (Sum.inr ()) (neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z) = z :=
  T1Fib_inr_apply (pzN₁.parameter m) z

theorem pz1Fib_inl_source (i : Idx) (p : Fiber (torusBase 1 one_pos) (pzN₁.parameter m)) :
    p ∈ ((pz1Fib m).chart (Sum.inl i)).source ↔
      ∃ x : (torusBase 1 one_pos).exterior,
        exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x = p ∧
          (x : FlatTorus) ∈ ((torusBaseAtlas 1 one_pos).chart i).source := by
  change p ∈ (((extAtlas 1 one_pos).chart i).lift_openEmbedding
    (exterior_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).source ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, by simpa [extAtlas, openAtlas, restrictionChart,
      OpenPartialHomeomorph.subtypeRestr_source] using hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, by simpa [extAtlas, openAtlas, restrictionChart,
      OpenPartialHomeomorph.subtypeRestr_source] using hx, rfl⟩

theorem pz1Fib_inr_source (p : Fiber (torusBase 1 one_pos) (pzN₁.parameter m)) :
    p ∈ ((pz1Fib m).chart (Sum.inr ())).source ↔
      ∃ z : (pzN₁.parameter m).neck, neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z = p := by
  change p ∈ (((pzN₁.parameter m).neck.openPartialHomeomorphSubtypeCoe
    (pzN₁.parameter m).neck_nonempty).lift_openEmbedding
    (neck_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).source ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  simp

/-- The exterior region in the quarter square `k`. -/
abbrev Rk (k : Bool × Bool) : Set ℂ := Qk k \ (Stokes.cSq1 ∪ Stokes.cSq2)

theorem mem_piece_inl (k : Bool × Bool) (x : (torusBase 1 one_pos).exterior) :
    exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x ∈
        Area.piece (pz1Fib m) (Sum.inl (Sum.inl k)) (Rk k) ↔ fundRep x ∈ Rk k := by
  rw [← chart_mem_Qk_iff k x diff_subset]
  constructor
  · rintro ⟨hs, hR⟩
    obtain ⟨x', hx', hs'⟩ := (pz1Fib_inl_source m _ _).mp hs
    have := OpenGluing.left_injective _ hx'
    subst this
    rw [pz1Fib_inl_apply] at hR
    exact ⟨hs', hR⟩
  · rintro ⟨hs, hR⟩
    exact ⟨(pz1Fib_inl_source m _ _).mpr ⟨x, rfl, hs⟩, by rw [pz1Fib_inl_apply]; exact hR⟩

theorem mem_piece_inr (R : Set ℂ) (p : Fiber (torusBase 1 one_pos) (pzN₁.parameter m)) :
    p ∈ Area.piece (pz1Fib m) (Sum.inr ()) R ↔
      ∃ z : (pzN₁.parameter m).neck,
        neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z = p ∧ (z : ℂ) ∈ R := by
  constructor
  · rintro ⟨hs, hR⟩
    obtain ⟨z, rfl⟩ := (pz1Fib_inr_source m p).mp hs
    rw [pz1Fib_inr_apply] at hR
    exact ⟨z, rfl, hR⟩
  · rintro ⟨z, rfl, hR⟩
    exact ⟨(pz1Fib_inr_source m _).mpr ⟨z, rfl⟩, by rw [pz1Fib_inr_apply]; exact hR⟩

/-- **The overlap**: an exterior point that is also a neck point `z` lies over the two squares
exactly when `z` lies in the neck region. -/
theorem overlap_NR_iff {x : (torusBase 1 one_pos).exterior} {z : (pzN₁.parameter m).neck}
    (h : exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x =
      neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z) :
    (z : ℂ) ∈ Stokes.NR (pz1τ m) ↔ fundRep x ∈ Stokes.cSq1 ∪ Stokes.cSq2 := by
  have hτs : ‖pz1τ m‖ < 1 / 16 := (pzN₁.parameter m).small
  obtain ⟨hsrc, heq⟩ := (OpenGluing.left_eq_right _ x z).mp h
  have hzA : (z : ℂ) ∈ Stokes.NA (pz1τ m) := ⟨by simpa using z.2.1, by simpa using z.2.2⟩
  rw [overlap_source] at hsrc
  rcases hsrc with hf | hs
  · rw [overlap_first _ _ x hf] at heq
    have hu : (z : ℂ) = (torusBase 1 one_pos).first x := by rw [← heq, firstBranch_apply _ _ x hf]
    obtain ⟨hxs, hu1⟩ := firstBranch_source _ _ x hf
    have hu4 := (torusBase 1 one_pos).exterior_norm_first x hxs
    have hx : (x : FlatTorus) = proj 1 one_pos (Stokes.Pt1 + (1 / 16 : ℂ) * z) := by
      rw [hu, ← first_symm_one, (torusBase 1 one_pos).first.left_inv hxs]
    have hz1 : ‖(z : ℂ)‖ < 1 := by rw [hu]; exact hu1
    have hrep := fundRep_eq (Pt1_add_mem_fundSq hz1) hx.symm
    rw [hrep]
    have hinv : pz1τ m / z ∈ Stokes.cSqZ := by
      apply mem_cSqZ_of_norm
      rw [norm_div, div_le_iff₀ (by rw [hu]; linarith)]
      rw [hu]; nlinarith
    constructor
    · intro hN; exact Or.inl (Pt1_add_mem_cSq1_iff.mpr hN.2.1)
    · rintro (h1 | h2)
      · exact ⟨hzA, Pt1_add_mem_cSq1_iff.mp h1, hinv⟩
      · exact absurd h2 (Pt1_add_not_cSq2 hz1)
  · rw [overlap_second _ _ x hs] at heq
    have hu : (z : ℂ) = pz1τ m / (torusBase 1 one_pos).second x := by
      rw [← heq, secondBranch_apply _ _ x hs]
    obtain ⟨hxs, hv1⟩ := secondBranch_source _ _ x hs
    have hv4 := (torusBase 1 one_pos).exterior_norm_second x hxs
    set v := (torusBase 1 one_pos).second x with hv
    have hx : (x : FlatTorus) = proj 1 one_pos (Stokes.Pt2 + (1 / 16 : ℂ) * v) := by
      rw [← second_symm_one, (torusBase 1 one_pos).second.left_inv hxs]
    have hrep := fundRep_eq (Pt2_add_mem_fundSq hv1) hx.symm
    rw [hrep]
    have hτ0 : pz1τ m ≠ 0 := (pzN₁.parameter m).nonzero
    have hinv : pz1τ m / z = v := by rw [hu, div_div_cancel₀ hτ0]
    have hzsq : (z : ℂ) ∈ Stokes.cSqZ := by
      apply mem_cSqZ_of_norm
      rw [hu, norm_div, div_le_iff₀ (by linarith)]
      nlinarith
    constructor
    · intro hN
      refine Or.inr (Pt2_add_mem_cSq2_iff.mpr ?_)
      rw [← hinv]; exact hN.2.2
    · rintro (h1 | h2)
      · exact absurd h1 (Pt2_add_not_cSq1 hv1)
      · exact ⟨hzA, hzsq, by rw [hinv]; exact Pt2_add_mem_cSq2_iff.mp h2⟩

/-- Neck points outside the neck region are exterior points. -/
theorem exists_ext_of_not_NR {z : (pzN₁.parameter m).neck} (hz : (z : ℂ) ∉ Stokes.NR (pz1τ m)) :
    ∃ x : (torusBase 1 one_pos).exterior,
      exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x =
        neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z := by
  have hzA : (z : ℂ) ∈ Stokes.NA (pz1τ m) := ⟨by simpa using z.2.1, by simpa using z.2.2⟩
  by_cases hq : (z : ℂ) ∈ Stokes.cSqZ
  · have hq' : pz1τ m / z ∉ Stokes.cSqZ := fun h => hz ⟨hzA, hq, h⟩
    have h1 : 1 / 4 < ‖pz1τ m / z‖ := by linarith [Stokes.lt_norm_of_not_cSqZ hq']
    obtain ⟨x, hx, hxb, -, -⟩ := second_point (τ := pzN₁.parameter m) h1
      (inverse_coordinate_lt_one _ z)
    refine ⟨x, ?_⟩
    rw [glue_second _ _ x hxb]
    congr 1
    apply Subtype.ext
    rw [secondBranch_apply _ _ x hxb, hx, div_div_cancel₀ (pzN₁.parameter m).nonzero]
  · have h1 : 1 / 4 < ‖(z : ℂ)‖ := by linarith [Stokes.lt_norm_of_not_cSqZ hq]
    obtain ⟨x, hx, hxb, -, -⟩ := first_point (τ := pzN₁.parameter m) h1 (by simpa using z.2.2)
    refine ⟨x, ?_⟩
    rw [glue_first _ _ x hxb]
    congr 1
    apply Subtype.ext
    rw [firstBranch_apply _ _ x hxb, hx]

/-- Exterior points over the two squares are neck points. -/
theorem exists_neck_of_cSq {x : (torusBase 1 one_pos).exterior}
    (hx : fundRep x ∈ Stokes.cSq1 ∪ Stokes.cSq2) :
    ∃ z : (pzN₁.parameter m).neck,
      exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x =
        neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z := by
  rcases hx with h1 | h2
  · set u : ℂ := 16 * (fundRep x - Stokes.Pt1)
    have hn : ‖u‖ < 1 := by
      have := Stokes.norm_le_of_cSq1 h1
      simp only [u, norm_mul]; norm_num; linarith
    have hsym : (torusBase 1 one_pos).first.symm u = x := by
      rw [first_symm_one, show Stokes.Pt1 + (1 / 16 : ℂ) * u = fundRep x by simp only [u]; ring,
        proj_fundRep]
    have ht : u ∈ (torusBase 1 one_pos).first.target :=
      (torusBase 1 one_pos).first_disk (by rw [mem_closedBall, dist_zero_right]; exact hn.le)
    have hs : (x : FlatTorus) ∈ (torusBase 1 one_pos).first.source := by
      rw [← hsym]; exact (torusBase 1 one_pos).first.map_target ht
    have hfx : (torusBase 1 one_pos).first x = u := by
      rw [← hsym]; exact (torusBase 1 one_pos).first.right_inv ht
    exact ⟨_, glue_first _ _ x (firstBranch_mem_source _ _ x hs (by rw [hfx]; exact hn))⟩
  · set u : ℂ := 16 * (fundRep x - Stokes.Pt2)
    have hn : ‖u‖ < 1 := by
      have := Stokes.norm_le_of_cSq2 h2
      simp only [u, norm_mul]; norm_num; linarith
    have hsym : (torusBase 1 one_pos).second.symm u = x := by
      rw [second_symm_one, show Stokes.Pt2 + (1 / 16 : ℂ) * u = fundRep x by simp only [u]; ring,
        proj_fundRep]
    have ht : u ∈ (torusBase 1 one_pos).second.target :=
      (torusBase 1 one_pos).second_disk (by rw [mem_closedBall, dist_zero_right]; exact hn.le)
    have hs : (x : FlatTorus) ∈ (torusBase 1 one_pos).second.source := by
      rw [← hsym]; exact (torusBase 1 one_pos).second.map_target ht
    have hfx : (torusBase 1 one_pos).second x = u := by
      rw [← hsym]; exact (torusBase 1 one_pos).second.right_inv ht
    exact ⟨_, glue_second _ _ x (secondBranch_mem_source _ _ x hs (by rw [hfx]; exact hn))⟩

end Fibre

/-! ### The partition of the fibre -/

section Partition

variable (m : ℕ)

/-- The indices of the five pieces. -/
abbrev PIdx : Type := (Bool × Bool) ⊕ Unit

/-- The chart of each piece. -/
def pj : PIdx → (pz1Fib m).ι := Sum.elim (fun k => Sum.inl (Sum.inl k)) (fun _ => Sum.inr ())

/-- The region of each piece. -/
def pR : PIdx → Set ℂ := Sum.elim Rk (fun _ => Stokes.NR (pz1τ m))

theorem hpart_neck {z : (pzN₁.parameter m).neck} (hz : (z : ℂ) ∈ Stokes.NR (pz1τ m)) :
    ∃! a, neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z ∈
      Area.piece (pz1Fib m) (pj m a) (pR m a) := by
  refine ⟨Sum.inr (), (mem_piece_inr m _ _).mpr ⟨z, rfl, hz⟩, ?_⟩
  rintro (k | ⟨⟩) hb
  · exfalso
    change _ ∈ Area.piece (pz1Fib m) (Sum.inl (Sum.inl k)) (Rk k) at hb
    obtain ⟨x, hx, -⟩ := (pz1Fib_inl_source m _ _).mp hb.1
    rw [← hx, mem_piece_inl] at hb
    exact hb.2 ((overlap_NR_iff m hx).mp hz)
  · rfl

theorem hpart_ext (x : (torusBase 1 one_pos).exterior) :
    ∃! a, exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x ∈
      Area.piece (pz1Fib m) (pj m a) (pR m a) := by
  by_cases hW : fundRep x ∈ Stokes.cSq1 ∪ Stokes.cSq2
  · obtain ⟨z, hz⟩ := exists_neck_of_cSq m hW
    rw [hz]
    exact hpart_neck m ((overlap_NR_iff m hz).mpr hW)
  · have hq : fundRep x ∈ Qk (quarter (fundRep x)) :=
      (mem_Qk_iff_quarter (fundRep_mem x) _).mpr rfl
    refine ⟨Sum.inl (quarter (fundRep x)), (mem_piece_inl m _ x).mpr ⟨hq, hW⟩, ?_⟩
    rintro (k | ⟨⟩) hb
    · change _ ∈ Area.piece (pz1Fib m) (Sum.inl (Sum.inl k)) (Rk k) at hb
      rw [mem_piece_inl] at hb
      rw [(mem_Qk_iff_quarter (fundRep_mem x) k).mp hb.1]
    · exfalso
      obtain ⟨z, hz, hzN⟩ := (mem_piece_inr m _ _).mp hb
      exact hW ((overlap_NR_iff m hz.symm).mp hzN)

/-- **Every point of the fibre lies in exactly one piece.** -/
theorem pz1_hpart (p : Fiber (torusBase 1 one_pos) (pzN₁.parameter m)) :
    ∃! a, p ∈ Area.piece (pz1Fib m) (pj m a) (pR m a) := by
  rcases fiber_cover _ _ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · exact hpart_ext m x
  · by_cases hz : (z : ℂ) ∈ Stokes.NR (pz1τ m)
    · exact hpart_neck m hz
    · obtain ⟨x, hx⟩ := exists_ext_of_not_NR m hz
      rw [← hx]
      exact hpart_ext m x

/-! ### Measurability, targets, integrability -/

theorem measurableSet_Ico_rect (a b c d : ℝ) : MeasurableSet (Ico a b ×ℂ Ico c d) :=
  (measurable_re measurableSet_Ico).inter (measurable_im measurableSet_Ico)

theorem measurableSet_Rk (k : Bool × Bool) : MeasurableSet (Rk k) :=
  (measurableSet_Ico_rect _ _ _ _).diff
    ((Stokes.measurableSet_rect _ _ _ _).union (Stokes.measurableSet_rect _ _ _ _))

theorem measurableSet_pR (a : PIdx) : MeasurableSet (pR m a) := by
  rcases a with k | ⟨⟩
  · exact measurableSet_Rk k
  · exact Stokes.measurableSet_NR _

theorem le_norm_of_not_orect {W p : ℂ} {a : ℝ}
    (h : W ∉ Stokes.orect (p.re - a) (p.re + a) (p.im - a) (p.im + a)) : a ≤ ‖W - p‖ := by
  rw [Stokes.mem_orect] at h
  by_cases h1 : p.re - a < W.re ∧ W.re < p.re + a
  · have h2 : ¬ (p.im - a < W.im ∧ W.im < p.im + a) := fun h2 => h ⟨h1.1, h1.2, h2⟩
    refine le_trans ?_ (Stokes.im_le_norm_sub W p)
    rw [le_abs]
    by_contra hc
    push_neg at hc
    exact h2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · refine le_trans ?_ (Stokes.re_le_norm_sub W p)
    rw [le_abs]
    by_contra hc
    push_neg at hc
    exact h1 ⟨by linarith [hc.2], by linarith [hc.1]⟩

theorem le_norm_of_not_Sq1 {W : ℂ} (h : W ∉ Stokes.Sq1) : 6 / 256 ≤ ‖W - Stokes.Pt1‖ :=
  le_norm_of_not_orect (by simp only [Stokes.Pt1_re, Stokes.Pt1_im]; norm_num [Stokes.Sq1] at h ⊢; exact h)

theorem le_norm_of_not_Sq2 {W : ℂ} (h : W ∉ Stokes.Sq2) : 6 / 256 ≤ ‖W - Stokes.Pt2‖ :=
  le_norm_of_not_orect (by simp only [Stokes.Pt2_re, Stokes.Pt2_im]; norm_num [Stokes.Sq2] at h ⊢; exact h)

/-- Points of the closed rectangle `[1/4, 5/4]²` away from the holes lie in `Dom`. -/
theorem mem_Dom_of {W : ℂ} (h1 : 1 / 4 ≤ W.re) (h2 : W.re ≤ 5 / 4) (h3 : 1 / 4 ≤ W.im)
    (h4 : W.im ≤ 5 / 4) (hq1 : W ∉ Stokes.Sq1) (hq2 : W ∉ Stokes.Sq2) : W ∈ Stokes.Dom :=
  ⟨by rw [Stokes.mem_orect]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩,
    by linarith [le_norm_of_not_Sq1 hq1], by linarith [le_norm_of_not_Sq2 hq2]⟩

theorem pz1Fib_inl_target (i : Idx) :
    ((pz1Fib m).chart (Sum.inl i)).target = ((extAtlas 1 one_pos).chart i).target := by
  change (((extAtlas 1 one_pos).chart i).lift_openEmbedding
    (exterior_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).target = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target]

/-- The closed quarter square minus the open squares. -/
abbrev Kk (k : Bool × Bool) : Set ℂ :=
  (Icc (lo k.1) (lo k.1 + 1 / 2) ×ℂ Icc (lo k.2) (lo k.2 + 1 / 2)) \ (Stokes.Sq1 ∪ Stokes.Sq2)

theorem isCompact_Kk (k : Bool × Bool) : IsCompact (Kk k) :=
  (Stokes.isCompact_rect _ _ _ _).diff
    ((Stokes.isOpen_orect _ _ _ _).union (Stokes.isOpen_orect _ _ _ _))

theorem Rk_subset_Kk (k : Bool × Bool) : Rk k ⊆ Kk k := by
  rintro W ⟨h1, h2⟩
  rw [mem_reProdIm] at h1
  refine ⟨?_, fun h => h2 ?_⟩
  · rw [mem_reProdIm]; exact ⟨Ico_subset_Icc_self h1.1, Ico_subset_Icc_self h1.2⟩
  · rcases h with h | h
    · exact Or.inl (Stokes.Sq1_subset_cSq1 h)
    · exact Or.inr (Stokes.Sq2_subset_cSq2 h)

theorem lo_mem_offset' (b : Bool) {t : ℝ} (ht : t ∈ Icc (lo b) (lo b + 1 / 2)) :
    offset b < t ∧ t < offset b + 1 := by
  cases b <;> simp only [lo, offset] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]

theorem Kk_subset_target (k : Bool × Bool) :
    Kk k ⊆ ((pz1Fib m).chart (Sum.inl (Sum.inl k))).target := by
  intro W hW
  rw [pz1Fib_inl_target]
  obtain ⟨h1, h2⟩ := hW
  rw [mem_reProdIm] at h1
  have hb : W ∈ (baseChart 1 one_pos (Sum.inl k)).target := by
    change W ∈ (torusChart 0 1 one_pos k).target
    rw [mem_torusChart_target, div_one]
    exact ⟨lo_mem_offset' k.1 h1.1, lo_mem_offset' k.2 h1.2⟩
  refine openAtlas_mem_target 1 one_pos hb ?_
  rw [flat_inl]
  have hr : 1 / 4 ≤ W.re ∧ W.re ≤ 5 / 4 ∧ 1 / 4 ≤ W.im ∧ W.im ≤ 5 / 4 := by
    rcases k with ⟨a, b⟩
    cases a <;> cases b <;> simp only [lo] at h1 <;>
      exact ⟨by linarith [h1.1.1], by linarith [h1.1.2], by linarith [h1.2.1], by linarith [h1.2.2]⟩
  exact dom_mem_ext (mem_Dom_of hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 (fun h => h2 (Or.inl h))
    (fun h => h2 (Or.inr h)))

/-- The compact annulus containing the neck region. -/
abbrev KN : Set ℂ := {z : ℂ | ‖z‖ ≤ 3 / 4 ∧ 4 / 3 * ‖pz1τ m‖ ≤ ‖z‖}

theorem isCompact_KN : IsCompact (KN m) := by
  have : KN m = closedBall 0 (3 / 4) ∩ {z | 4 / 3 * ‖pz1τ m‖ ≤ ‖z‖} := by
    ext z; simp [mem_closedBall, dist_zero_right]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem NR_subset_KN : Stokes.NR (pz1τ m) ⊆ KN m := by
  intro z hz
  refine ⟨Stokes.norm_le_of_cSqZ hz.2.1, ?_⟩
  have hzp : 0 < ‖z‖ := by have := hz.1.1; simp only [sub_zero] at this; linarith [norm_nonneg (pz1τ m)]
  have := Stokes.norm_le_of_cSqZ hz.2.2
  rw [norm_div, div_le_iff₀ hzp] at this
  linarith

theorem KN_subset_target : KN m ⊆ ((pz1Fib m).chart (Sum.inr ())).target := by
  intro z hz
  have ht : 0 < ‖pz1τ m‖ := norm_pos_iff.mpr (pzN₁.parameter m).nonzero
  apply NA_subset_neck
  exact ⟨by simp only [sub_zero]; linarith [hz.2], by simp only [sub_zero]; linarith [hz.1]⟩

theorem integrableOn_holForm_mul {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M}
    (f g : ArithCoh.Theta.holForms S) (i : S.ι) {R K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ (S.chart i).target) (hRK : R ⊆ K) :
    IntegrableOn (fun z => f.1 i z * conj (g.1 i z)) R :=
  ((((f.2.1 i).continuousOn.mul (continuous_conj.comp_continuousOn (g.2.1 i).continuousOn)).mono
    hKt).integrableOn_compact hK).mono_set hRK

theorem pR_subset_target (a : PIdx) : pR m a ⊆ ((pz1Fib m).chart (pj m a)).target := by
  rcases a with k | ⟨⟩
  · exact (Rk_subset_Kk k).trans (Kk_subset_target m k)
  · exact (NR_subset_KN m).trans (KN_subset_target m)

theorem integrableOn_pR (f g : ArithCoh.Theta.holForms (pz1Fib m)) (a : PIdx) :
    IntegrableOn (fun z => f.1 (pj m a) z * conj (g.1 (pj m a) z)) (pR m a) := by
  rcases a with k | ⟨⟩
  · exact integrableOn_holForm_mul f g _ (isCompact_Kk k) (Kk_subset_target m k) (Rk_subset_Kk k)
  · exact integrableOn_holForm_mul f g _ (isCompact_KN m) (KN_subset_target m) (NR_subset_KN m)

end Partition

/-! ### The area pairing as a planar integral -/

section Planar

variable (m : ℕ)

theorem pz1W_inl (j : Unit ⊕ Unit) (k : Bool × Bool) {z : ℂ}
    (hz : z ∈ ((pz1Fib m).chart (Sum.inl (Sum.inl k))).target) :
    (pz1W m j).1 (Sum.inl (Sum.inl k)) z = (toPlanar (pz1Form m j)).f z := by
  rw [ArithCoh.Theta.differentialToHolForm_apply_of_mem _ _ hz]
  change coefficient (extRes (pz1Form m j)) (Sum.inl k) z = flatF (extRes (pz1Form m j)) z
  rw [coefficient_eq_flatCoeff _ (Sum.inl k) (by rwa [pz1Fib_inl_target] at hz)]
  simp [flatCoeff, flat, chartScale, chartShift]

theorem pz1W_inr (j : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ ((pz1Fib m).chart (Sum.inr ())).target) :
    (pz1W m j).1 (Sum.inr ()) z = (toPlanar (pz1Form m j)).h z := by
  rw [ArithCoh.Theta.differentialToHolForm_apply_of_mem _ _ hz]
  rfl

/-- The exterior region inside the half-open fundamental square. -/
abbrev ER : Set ℂ := fundSq \ (Stokes.cSq1 ∪ Stokes.cSq2)

theorem iUnion_Rk : (⋃ k, Rk k) = ER := by
  ext W
  simp only [mem_iUnion, mem_diff]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨Qk_subset_fundSq k h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨quarter W, (mem_Qk_iff_quarter h1 _).mpr rfl, h2⟩

theorem pairwise_disjoint_Rk : Pairwise (Function.onFun Disjoint Rk) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro W h h'
  have hW := Qk_subset_fundSq k h.1
  exact hkk' (((mem_Qk_iff_quarter hW k).mp h.1).symm.trans ((mem_Qk_iff_quarter hW k').mp h'.1))

theorem volume_re_eq (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have e : {z : ℂ | z.re = c} = measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e, (volume_preserving_equiv_real_prod).measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem volume_im_eq (c : ℝ) : volume {z : ℂ | z.im = c} = 0 := by
  have e : {z : ℂ | z.im = c} = measurableEquivRealProd ⁻¹' (univ ×ˢ {c}) := by
    ext z; simp [measurableEquivRealProd_apply]
  rw [e, (volume_preserving_equiv_real_prod).measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The half-open and the closed exterior regions differ by a null set. -/
theorem setIntegral_ER_eq (f : ℂ → ℂ) : ∫ W in ER, f W = ∫ W in Stokes.ERc, f W := by
  symm
  apply setIntegral_eq_of_subset_of_ae_diff_eq_zero Stokes.measurableSet_ERc.nullMeasurableSet
  · rintro W ⟨h1, h2⟩
    rw [mem_reProdIm] at h1
    exact ⟨by rw [mem_reProdIm]; exact ⟨Ico_subset_Icc_self h1.1, Ico_subset_Icc_self h1.2⟩, h2⟩
  · have h0 : volume ({z : ℂ | z.re = 5 / 4} ∪ {z : ℂ | z.im = 5 / 4}) = 0 :=
      measure_union_null (volume_re_eq _) (volume_im_eq _)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with W hW hd
    exfalso
    apply hW
    obtain ⟨⟨h1, h2⟩, h3⟩ := hd
    have h1' := Stokes.mem_fRect.mp h1
    by_contra hc
    simp only [mem_union, mem_setOf_eq, not_or] at hc
    apply h3
    refine ⟨?_, h2⟩
    rw [mem_reProdIm]
    exact ⟨⟨h1'.1.1, lt_of_le_of_ne h1'.1.2 hc.1⟩, ⟨h1'.2.1, lt_of_le_of_ne h1'.2.2 hc.2⟩⟩

/-- **The area pairing of the `m`-th fibre as a planar area integral**, for every chart
partition: the exterior part over the fundamental rectangle minus the two squares, and the neck
part over the neck region. -/
theorem pz1_formInner_planar (Pt : ArithCoh.Theta.ChartPartition (pz1Fib m)) (j k : Unit ⊕ Unit) :
    ArithCoh.Theta.formInner _ Pt (pz1W m j) (pz1W m k) =
      (∫ W in Stokes.ERc, (toPlanar (pz1Form m j)).f W * conj ((toPlanar (pz1Form m k)).f W)) +
        ∫ z in Stokes.NR (pz1τ m),
          (toPlanar (pz1Form m j)).h z * conj ((toPlanar (pz1Form m k)).h z) := by
  rw [Area.formInner_eq_sum_regions (pz1Fib m) Pt _ _ (pj m) (pR m) (measurableSet_pR m)
    (pR_subset_target m) (integrableOn_pR m _ _) (pz1_hpart m), Fintype.sum_sum_type]
  simp only [pj, pR, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  · have e : ∀ k' : Bool × Bool, (∫ z in Rk k', (pz1W m j).1 (Sum.inl (Sum.inl k')) z *
        conj ((pz1W m k).1 (Sum.inl (Sum.inl k')) z)) =
        ∫ z in Rk k', (toPlanar (pz1Form m j)).f z * conj ((toPlanar (pz1Form m k)).f z) := by
      intro k'
      refine setIntegral_congr_fun (measurableSet_Rk k') fun z hz => ?_
      have ht := Kk_subset_target m k' (Rk_subset_Kk k' hz)
      rw [pz1W_inl m j k' ht, pz1W_inl m k k' ht]
    rw [Finset.sum_congr rfl fun k' _ => e k', ← integral_iUnion_fintype measurableSet_Rk
      pairwise_disjoint_Rk, iUnion_Rk, setIntegral_ER_eq]
    intro k'
    refine (integrableOn_pR m (pz1W m j) (pz1W m k) (Sum.inl k')).congr_fun (fun z hz => ?_)
      (measurableSet_Rk k')
    have ht := Kk_subset_target m k' (Rk_subset_Kk k' hz)
    change (pz1W m j).1 (Sum.inl (Sum.inl k')) z * conj ((pz1W m k).1 (Sum.inl (Sum.inl k')) z) = _
    rw [pz1W_inl m j k' ht, pz1W_inl m k k' ht]
  · refine setIntegral_congr_fun (Stokes.measurableSet_NR _) fun z hz => ?_
    have ht := KN_subset_target m (NR_subset_KN m hz)
    rw [pz1W_inr m j ht, pz1W_inr m k ht]

end Planar

end ArithCoh.Jorgenson.Degeneration.PairZero
