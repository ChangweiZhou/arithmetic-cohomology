module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1LatticePlanar
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesRealize

/-!
# (γ′) Lattice periods of the plumbed genus-2 fibre

On the `m`-th plumbed fibre `pz1Fib m` of member 1 of the (2,1) pair, let
`Λ = pz1Lat m = {p + q Ω | p, q ∈ ℤ²} ≤ ℂ²` (the period lattice of Codex's normalized Fay
forms, `pz1LatHom`). The four planar period vectors `A₁, A₂, B₁, B₂` of the Fay forms
(`toPlanar (pz1Form m j)`) lie in `Λ` (A-normalization and the definition of `Ω`).

The planar primitive modulo `Λ` (`planar_qprim`) descends to a function
`pz1Phi m : Fiber → ℂ² ⧸ Λ` (an Abel–Jacobi map of the fibre):

* on the exterior, `x ↦ Ψ₀(W)` for any lift `W ∈ Ucov` of `x` (well defined by the periodicity of
  `Ψ₀`; every exterior point has such a lift: `exists_lift`, `far_of_ext`);
* on the neck, `z ↦ Ψ_N(z)`; the two agree on the gluing overlaps by the hole compatibilities.

It is, in every chart of `pz1Fib m`, a primitive modulo `Λ` of the Fay forms
(`pz1Phi_qprim`), so by `chain_mem_of_qprim` the Fay period vector of every closed chart chain
lies in `Λ`:

**`pz1_latticePeriods (m : ℕ) : PZ1LatticePeriods m`**, for every `m`; hence
**`pairZeroSyncFayCore_I₁Prop_of_area`**: `I₁` follows from (β′) `PZ1AreaBasis` alone.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex Metric
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open Lattice Stokes

attribute [local instance] pzCS pzMan

/-! ### The period lattice -/

/-- `(p, q) ↦ p + q Ω`. -/
def pz1LatHom (m : ℕ) : ((Unit ⊕ Unit → ℤ) × (Unit ⊕ Unit → ℤ)) →+ (Unit ⊕ Unit → ℂ) where
  toFun pq j := (pq.1 j : ℂ) + ((pq.2 pzU₁ : ℂ) * pz1Ω m pzU₁ j + (pq.2 pzU₂ : ℂ) * pz1Ω m pzU₂ j)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp; ring

/-- The period lattice `ℤ² + Ω ℤ²` of the Fay forms. -/
def pz1Lat (m : ℕ) : AddSubgroup (Unit ⊕ Unit → ℂ) := (pz1LatHom m).range

/-- The planar Fay forms. -/
abbrev pz1Pl (m : ℕ) : Unit ⊕ Unit → Stokes.PlanarForm (pz1τ m) := fun j => toPlanar (pz1Form m j)

theorem pz1Lat_A (m : ℕ) (i : Unit ⊕ Unit) :
    (fun j => (pz1Acyc m i).integral (pz1Form m j)) ∈ pz1Lat m := by
  refine ⟨(fun j => if i = j then 1 else 0, 0), funext fun j => ?_⟩
  rw [pz1_aCycle_form]
  simp only [pz1LatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs <;> simp

theorem pz1Lat_B (m : ℕ) (i : Unit ⊕ Unit) : (fun j => pz1Ω m i j) ∈ pz1Lat m := by
  refine ⟨(0, fun k => if k = i then 1 else 0), funext fun j => ?_⟩
  simp only [pz1LatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rcases i with ⟨⟩ | ⟨⟩ <;> simp

theorem pz1Pl_A1 (m : ℕ) : (fun j => (pz1Pl m j).A1) ∈ pz1Lat m := by
  have := pz1Lat_A m pzU₁
  simpa only [pz1Pl, toPlanar_A1] using this

theorem pz1Pl_A2 (m : ℕ) : (fun j => (pz1Pl m j).A2) ∈ pz1Lat m := by
  have := pz1Lat_A m pzU₂
  simpa only [pz1Pl, toPlanar_A2] using this

theorem pz1Pl_B1 (m : ℕ) : (fun j => (pz1Pl m j).B1) ∈ pz1Lat m := by
  have := pz1Lat_B m pzU₁
  simpa only [pz1Pl, toPlanar_B1] using this

theorem pz1Pl_B2 (m : ℕ) : (fun j => (pz1Pl m j).B2 (pz1γ m)) ∈ pz1Lat m := by
  have := pz1Lat_B m pzU₂
  simpa only [pz1Pl, toPlanar_B2] using this

/-! ### Lifts of exterior points -/

theorem far_of_ext {W : ℂ} (h : proj 1 one_pos W ∈ ext 1 one_pos) :
    1 / 64 < ‖W - Pt1‖ ∧ 1 / 64 < ‖W - Pt2‖ := by
  constructor
  · by_contra hc
    push_neg at hc
    apply h
    left
    refine ⟨16 * (W - Pt1), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_sixteen_sub]; linarith
    · change (torusBase 1 one_pos).first.symm _ = _
      rw [first_symm, eps_one, pt₁_one_Pt1]
      congr 1
      push_cast
      ring
  · by_contra hc
    push_neg at hc
    apply h
    right
    refine ⟨16 * (W - Pt2), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_sixteen_sub]; linarith
    · change (torusBase 1 one_pos).second.symm _ = _
      rw [second_symm, eps_one, pt₂_one_Pt2]
      congr 1
      push_cast
      ring

theorem An1_sub_Ucov : An1 ⊆ Ucov := fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem An2_sub_Ucov : An2 ⊆ Ucov := fun _ h => Or.inl (Or.inl (Or.inr h))

/-- **Every exterior point has a lift in the cut cover.** -/
theorem exists_lift (x : FlatTorus) (hx : x ∈ ext 1 one_pos) :
    ∃ W ∈ Ucov, proj 1 one_pos W = x := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x.1
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x.2
  set a : ℤ := ⌊u - 1 / 4⌋
  set b : ℤ := ⌊v - 1 / 4⌋
  set W : ℂ := ((u - a : ℝ) : ℂ) + ((v - b : ℝ) : ℂ) * I
  have hWre : W.re = u - a := by simp [W]
  have hWim : W.im = v - b := by simp [W]
  have hproj : proj 1 one_pos W = x := by
    have h0 : proj 1 one_pos ((u : ℂ) + (v : ℂ) * I) = x := by
      rw [proj_apply]
      ext
      · simp [← hu]
      · simp [← hv]
    rw [← h0, proj_eq_proj_iff]
    refine mem_lat_of_re_im 1 one_pos a b ?_ ?_
    · simp [W]
    · simp [W]
  have ha1 := Int.floor_le (u - 1 / 4)
  have ha2 := Int.lt_floor_add_one (u - 1 / 4)
  have hb1 := Int.floor_le (v - 1 / 4)
  have hb2 := Int.lt_floor_add_one (v - 1 / 4)
  refine ⟨W, ?_, hproj⟩
  have hfar := far_of_ext (W := W) (by rw [hproj]; exact hx)
  by_cases hq1 : W ∈ Sq1
  · apply An1_sub_Ucov
    refine ⟨hfar.1, (norm_sub_le_re_im W Pt1).trans_lt ?_⟩
    rw [mem_orect] at hq1
    simp only [Pt1_re, Pt1_im]
    have e1 : |W.re - 1 / 2| < 6 / 256 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have e2 : |W.im - 3 / 4| < 6 / 256 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  by_cases hq2 : W ∈ Sq2
  · apply An2_sub_Ucov
    refine ⟨hfar.2, (norm_sub_le_re_im W Pt2).trans_lt ?_⟩
    rw [mem_orect] at hq2
    simp only [Pt2_re, Pt2_im]
    have e1 : |W.re - 1| < 6 / 256 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have e2 : |W.im - 3 / 4| < 6 / 256 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  exact mem_Ucov_of (by rw [hWre]; linarith) (by rw [hWre]; linarith) (by rw [hWim]; linarith)
    (by rw [hWim]; linarith) hq1 hq2

theorem int_mem_three {m : ℤ} (h1 : -(5 / 4 : ℝ) < m) (h2 : (m : ℝ) < 5 / 4) :
    m = -1 ∨ m = 0 ∨ m = 1 := by
  have a : -2 < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
  have b : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < 2)
  omega

theorem hor_move {X : Type*} {Ψ : ℂ → X}
    (h1 : ∀ W ∈ Ucov, W + 1 ∈ Ucov → Ψ (W + 1) = Ψ W) {A : ℂ} (hA : A ∈ Ucov) {m : ℤ}
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hAm : A + m ∈ Ucov) : Ψ (A + m) = Ψ A := by
  rcases hm with rfl | rfl | rfl
  · have := h1 _ hAm (by simpa using hA)
    simp only [Int.cast_neg, Int.cast_one] at this ⊢
    rw [← this]; congr 1; ring
  · simp
  · simpa using h1 _ hA (by simpa using hAm)

theorem ver_move {X : Type*} {Ψ : ℂ → X}
    (hI : ∀ W ∈ Ucov, W + I ∈ Ucov → Ψ (W + I) = Ψ W) {A : ℂ} (hA : A ∈ Ucov) {n : ℤ}
    (hn : n = -1 ∨ n = 0 ∨ n = 1) (hAn : A + n * I ∈ Ucov) : Ψ (A + n * I) = Ψ A := by
  rcases hn with rfl | rfl | rfl
  · have := hI _ hAn (by simpa using hA)
    simp only [Int.cast_neg, Int.cast_one] at this ⊢
    rw [← this]; congr 1; ring
  · simp
  · simpa using hI _ hA (by simpa using hAn)

/-- **A doubly periodic function on the cut cover takes equal values at congruent points.** -/
theorem eq_of_lat {X : Type*} {Ψ : ℂ → X}
    (h1 : ∀ W ∈ Ucov, W + 1 ∈ Ucov → Ψ (W + 1) = Ψ W)
    (hI : ∀ W ∈ Ucov, W + I ∈ Ucov → Ψ (W + I) = Ψ W) {W W' : ℂ} (hW : W ∈ Ucov)
    (hW' : W' ∈ Ucov) (hl : W' - W ∈ (lat 1 one_pos).lattice) : Ψ W' = Ψ W := by
  obtain ⟨m, n, hm, hn⟩ := lat_re_im 1 one_pos hl
  rw [mul_one] at hn
  have b := Ucov_subset_box hW
  have b' := Ucov_subset_box hW'
  rw [mem_orect] at b b'
  simp only [sub_re, sub_im] at hm hn
  have hm3 := int_mem_three (m := m) (by linarith) (by linarith)
  have hn3 := int_mem_three (m := n) (by linarith) (by linarith)
  have hW'eq : W' = (W + m) + n * I := by
    apply Complex.ext <;> simp <;> linarith
  have hV : W + m ∈ Ucov := by
    rcases hn3 with hn' | hn' | hn'
    · apply top_strip_sub
      rw [mem_orect]
      simp only [add_re, intCast_re, add_im, intCast_im, add_zero]
      rw [hn'] at hn; push_cast at hn
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [hW'eq, hn'] at hW'; simpa using hW'
    · apply bot_strip_sub
      rw [mem_orect]
      simp only [add_re, intCast_re, add_im, intCast_im, add_zero]
      rw [hn'] at hn; push_cast at hn
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [hW'eq, ver_move hI hV hn3 (hW'eq ▸ hW'), hor_move h1 hW hm3 hV]

/-! ### The primitive modulo `Λ` on the fibre -/

section Phi

variable (m : ℕ)

theorem pz1_planar_qprim : ∃ Ψ₀ Ψ_N : ℂ → (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m,
    QPrim (pz1Lat m) (fun j => (pz1Pl m j).f) Ψ₀ Ucov ∧
      QPrim (pz1Lat m) (fun j => (pz1Pl m j).h) Ψ_N (NA (pz1τ m)) ∧
      (∀ W ∈ An1, Ψ₀ W = Ψ_N (16 * (W - Pt1))) ∧
      (∀ W ∈ An2, Ψ₀ W = Ψ_N (pz1τ m / (16 * (W - Pt2)))) ∧
      (∀ W ∈ Ucov, W + 1 ∈ Ucov → Ψ₀ (W + 1) = Ψ₀ W) ∧
      (∀ W ∈ Ucov, W + I ∈ Ucov → Ψ₀ (W + I) = Ψ₀ W) := by
  obtain ⟨Ψ₀, Ψ_N, h0, hN, h1, h2⟩ := planar_qprim (L := pz1Lat m)
    (pzN₁.parameter m).nonzero (pzN₁.parameter m).small (pz1Pl m) (pz1Pl_A2 m)
    (pz1Realization m).γ_smooth (pz1Realization m).γ_zero (pz1Realization m).γ_one
    (pz1Realization m).γ_mem (pz1Pl_B2 m)
  refine ⟨Ψ₀, Ψ_N, h0, hN, h1, h2, fun W hW hW1 => ?_, fun W hW hW1 => ?_⟩
  · exact qprim_per_one (pz1Pl m) (fun j W => flatF_periodic _ one_mem_lat) (pz1Pl_A1 m) h0 hW hW1
  · exact qprim_per_I (pz1Pl m) (fun j W => flatF_periodic _ I_mem_lat) (pz1Pl_B1 m) h0 hW hW1

/-- The exterior primitive. -/
def pz1Ψ₀ : ℂ → (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m := (pz1_planar_qprim m).choose
/-- The neck primitive. -/
def pz1ΨN : ℂ → (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m := (pz1_planar_qprim m).choose_spec.choose

theorem pz1Ψ_spec :
    QPrim (pz1Lat m) (fun j => (pz1Pl m j).f) (pz1Ψ₀ m) Ucov ∧
      QPrim (pz1Lat m) (fun j => (pz1Pl m j).h) (pz1ΨN m) (NA (pz1τ m)) ∧
      (∀ W ∈ An1, pz1Ψ₀ m W = pz1ΨN m (16 * (W - Pt1))) ∧
      (∀ W ∈ An2, pz1Ψ₀ m W = pz1ΨN m (pz1τ m / (16 * (W - Pt2)))) ∧
      (∀ W ∈ Ucov, W + 1 ∈ Ucov → pz1Ψ₀ m (W + 1) = pz1Ψ₀ m W) ∧
      (∀ W ∈ Ucov, W + I ∈ Ucov → pz1Ψ₀ m (W + I) = pz1Ψ₀ m W) :=
  (pz1_planar_qprim m).choose_spec.choose_spec

/-- The exterior part: `Ψ₀` at a lift. -/
def pz1PhiExt (x : ext 1 one_pos) : (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m :=
  pz1Ψ₀ m (exists_lift x x.2).choose

theorem pz1PhiExt_eq {W : ℂ} (hW : W ∈ Ucov) (x : ext 1 one_pos)
    (hx : proj 1 one_pos W = x) : pz1PhiExt m x = pz1Ψ₀ m W := by
  obtain ⟨-, -, -, -, h1, hI⟩ := pz1Ψ_spec m
  have hs := (exists_lift x x.2).choose_spec
  refine eq_of_lat h1 hI hW hs.1 ?_
  rw [← proj_eq_proj_iff, hs.2, hx]

/-- The neck part. -/
def pz1PhiNeck (z : (pzN₁.parameter m).neck) : (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m := pz1ΨN m z

theorem pz1Phi_rel (x : ext 1 one_pos) (z : (pzN₁.parameter m).neck)
    (hx : x ∈ (overlap (torusBase 1 one_pos) (pzN₁.parameter m)).source)
    (hz : overlap (torusBase 1 one_pos) (pzN₁.parameter m) x = z) :
    pz1PhiExt m x = pz1PhiNeck m z := by
  obtain ⟨-, -, hA1, hA2, -, -⟩ := pz1Ψ_spec m
  rcases hx with hx | hx
  · rw [overlap_first (torusBase 1 one_pos) (pzN₁.parameter m) x hx] at hz
    have hzv : (z : ℂ) = (torusBase 1 one_pos).first x := by rw [← hz, firstBranch_apply (torusBase 1 one_pos) (pzN₁.parameter m) x hx]
    obtain ⟨hsrc, hlt⟩ := firstBranch_source (torusBase 1 one_pos) (pzN₁.parameter m) x hx
    have hgt := (torusBase 1 one_pos).exterior_norm_first x hsrc
    set u := (torusBase 1 one_pos).first x
    have hxW : proj 1 one_pos (Pt1 + u / 16) = x := by
      have := (torusBase 1 one_pos).first.left_inv hsrc
      rw [← this]
      change _ = (torusBase 1 one_pos).first.symm u
      rw [first_symm, eps_one, pt₁_one_Pt1]
      congr 1; push_cast; ring
    have hWA : Pt1 + u / 16 ∈ An1 := by
      have : ‖Pt1 + u / 16 - Pt1‖ = ‖u‖ / 16 := by
        rw [add_sub_cancel_left, norm_div]; norm_num
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    rw [pz1PhiExt_eq m (An1_sub_Ucov hWA) x hxW, hA1 _ hWA, pz1PhiNeck, hzv]
    congr 1; ring
  · rw [overlap_second (torusBase 1 one_pos) (pzN₁.parameter m) x hx] at hz
    have hzv : (z : ℂ) = (pzN₁.parameter m).value / (torusBase 1 one_pos).second x := by rw [← hz, secondBranch_apply (torusBase 1 one_pos) (pzN₁.parameter m) x hx]
    obtain ⟨hsrc, hlt⟩ := secondBranch_source (torusBase 1 one_pos) (pzN₁.parameter m) x hx
    have hgt := (torusBase 1 one_pos).exterior_norm_second x hsrc
    set u := (torusBase 1 one_pos).second x
    have hxW : proj 1 one_pos (Pt2 + u / 16) = x := by
      have := (torusBase 1 one_pos).second.left_inv hsrc
      rw [← this]
      change _ = (torusBase 1 one_pos).second.symm u
      rw [second_symm, eps_one, pt₂_one_Pt2]
      congr 1; push_cast; ring
    have hWA : Pt2 + u / 16 ∈ An2 := by
      have : ‖Pt2 + u / 16 - Pt2‖ = ‖u‖ / 16 := by
        rw [add_sub_cancel_left, norm_div]; norm_num
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    rw [pz1PhiExt_eq m (An2_sub_Ucov hWA) x hxW, hA2 _ hWA, pz1PhiNeck, hzv]
    congr 1; ring

/-- **The Abel–Jacobi map of the fibre modulo `Λ`.** -/
def pz1Phi : Fiber (torusBase 1 one_pos) (pzN₁.parameter m) → (Unit ⊕ Unit → ℂ) ⧸ pz1Lat m :=
  Quotient.lift (s := OpenGluing.setoid (overlap (torusBase 1 one_pos) (pzN₁.parameter m)))
    (Sum.elim (pz1PhiExt m) (pz1PhiNeck m)) (by
      rintro (x | z) (x' | z') h
      · change x = x' at h; subst h; rfl
      · exact pz1Phi_rel m x z' h.1 h.2
      · exact (pz1Phi_rel m x' z h.1 h.2).symm
      · change z = z' at h; subst h; rfl)

theorem pz1Phi_ext (x : ext 1 one_pos) :
    pz1Phi m (exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m) x) = pz1PhiExt m x := rfl

theorem pz1Phi_neck (z : (pzN₁.parameter m).neck) :
    pz1Phi m (neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m) z) = pz1PhiNeck m z := rfl

/-! ### The chart conditions -/

theorem pz1_inl_target (i : Idx) :
    ((pz1Fib m).chart (Sum.inl i)).target = ((extAtlas 1 one_pos).chart i).target := by
  change (((extAtlas 1 one_pos).chart i).lift_openEmbedding
    (exterior_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).target = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target]

theorem pz1_inl_symm (i : Idx) (z : ℂ) :
    ((pz1Fib m).chart (Sum.inl i)).symm z =
      exteriorInclusion (torusBase 1 one_pos) (pzN₁.parameter m)
        (((extAtlas 1 one_pos).chart i).symm z) := by
  change (((extAtlas 1 one_pos).chart i).lift_openEmbedding
    (exterior_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).symm z = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

theorem pz1_inr_target :
    ((pz1Fib m).chart (Sum.inr ())).target = ((pzN₁.parameter m).neck : Set ℂ) :=
  neck_target_eq

theorem pz1_inr_symm (z : ℂ) :
    ((pz1Fib m).chart (Sum.inr ())).symm z =
      neckInclusion (torusBase 1 one_pos) (pzN₁.parameter m)
        (((pzN₁.parameter m).neck.openPartialHomeomorphSubtypeCoe
          (pzN₁.parameter m).neck_nonempty).symm z) := by
  change ((((pzN₁.parameter m).neck.openPartialHomeomorphSubtypeCoe
    (pzN₁.parameter m).neck_nonempty)).lift_openEmbedding
    (neck_openEmbedding (torusBase 1 one_pos) (pzN₁.parameter m))).symm z = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  rfl

theorem pz1Phi_qprim_inl (i : Idx) :
    QPrim (pz1Lat m) (fun j => coefficient (pz1Form m j) (Sum.inl i))
      (fun z => pz1Phi m (((pz1Fib m).chart (Sum.inl i)).symm z))
      ((pz1Fib m).chart (Sum.inl i)).target := by
  obtain ⟨h0, -, -, -, -, -⟩ := pz1Ψ_spec m
  intro z₀ hz₀
  rw [pz1_inl_target] at hz₀
  set C := (extAtlas 1 one_pos).chart i
  have hsymm : ∀ z ∈ C.target, ((C.symm z : ext 1 one_pos) : FlatTorus) =
      proj 1 one_pos (flat 1 i z) := fun z hz => by
    rw [← baseChart_symm]
    exact OpenPartialHomeomorph.subtypeRestr_symm_apply (baseChart 1 one_pos i) _ hz
  obtain ⟨W₀, hW₀, hW₀p⟩ := exists_lift _ (C.symm z₀).2
  rw [hsymm z₀ hz₀, proj_eq_proj_iff] at hW₀p
  set l := W₀ - flat 1 i z₀
  have hl : l ∈ (lat 1 one_pos).lattice := by
    have := neg_mem hW₀p; simpa [l] using this
  set T : ℂ → ℂ := fun z => flat 1 i z + l
  have hT : ∀ z, HasDerivAt T (chartScale 1 i) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul (chartScale 1 i)).const_add (chartShift 1 i)).add_const l
    simpa [T, flat] using this
  set U : Set ℂ := C.target ∩ T ⁻¹' Ucov
  have hUo : IsOpen U := C.open_target.inter
    (isOpen_Ucov.preimage (continuous_iff_continuousAt.mpr fun z => (hT z).continuousAt))
  have hz₀U : z₀ ∈ U := ⟨hz₀, by simp [T, l, hW₀]⟩
  have hq := (h0.comp hUo (fun z _ => hT z) (fun z hz => hz.2)).congr hUo
    (g := fun j => coefficient (pz1Form m j) (Sum.inl i))
    (Ψ' := fun z => pz1Phi m (((pz1Fib m).chart (Sum.inl i)).symm z)) ?_ ?_
  · exact hq z₀ hz₀U
  · intro z hz j
    change chartScale 1 i * flatF (extRes (pz1Form m j)) (flat 1 i z + l) =
      coefficient (extRes (pz1Form m j)) i z
    rw [coefficient_eq_flatCoeff _ i hz.1, flatCoeff, flatF_periodic _ hl]
  · intro z hz
    show pz1Ψ₀ m (T z) = pz1Phi m (((pz1Fib m).chart (Sum.inl i)).symm z)
    rw [pz1_inl_symm, pz1Phi_ext]
    refine (pz1PhiExt_eq m hz.2 _ ?_).symm
    rw [hsymm z hz.1, proj_eq_proj_iff]
    have : flat 1 i z - T z = -l := by simp [T]
    rw [this]; exact neg_mem hl

theorem pz1Phi_qprim_inr :
    QPrim (pz1Lat m) (fun j => coefficient (pz1Form m j) (Sum.inr ()))
      (fun z => pz1Phi m (((pz1Fib m).chart (Sum.inr ())).symm z))
      ((pz1Fib m).chart (Sum.inr ())).target := by
  obtain ⟨-, hN, -, -, -, -⟩ := pz1Ψ_spec m
  have hset : ((pz1Fib m).chart (Sum.inr ())).target = NA (pz1τ m) := by
    rw [pz1_inr_target]
    ext z
    change ‖(pzN₁.parameter m).value‖ < ‖z‖ ∧ ‖z‖ < 1 ↔ ‖pz1τ m‖ < ‖z - 0‖ ∧ ‖z - 0‖ < 1
    rw [sub_zero]
  rw [hset]
  refine hN.congr (isOpen_annulus _ _ _) (fun z _ j => rfl) (fun z hz => ?_)
  rw [pz1_inr_symm, pz1Phi_neck, pz1PhiNeck]
  congr 1
  have hzt : z ∈ ((pzN₁.parameter m).neck.openPartialHomeomorphSubtypeCoe
      (pzN₁.parameter m).neck_nonempty).target := by
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    change ‖(pzN₁.parameter m).value‖ < ‖z‖ ∧ ‖z‖ < 1
    exact ⟨by simpa using hz.1, by simpa using hz.2⟩
  exact (((pzN₁.parameter m).neck.openPartialHomeomorphSubtypeCoe
    (pzN₁.parameter m).neck_nonempty).right_inv hzt).symm

theorem pz1Phi_qprim (i : (pz1Fib m).ι) :
    QPrim (pz1Lat m) (fun j => coefficient (pz1Form m j) i)
      (fun z => pz1Phi m (((pz1Fib m).chart i).symm z)) ((pz1Fib m).chart i).target := by
  rcases i with i | ⟨⟩
  · exact pz1Phi_qprim_inl m i
  · exact pz1Phi_qprim_inr m

end Phi

/-! ### (γ′) -/

/-- **(γ′) The Fay period vector of every closed chart chain on the `m`-th fibre is a lattice
vector**, for every `m`. -/
theorem pz1_latticePeriods (m : ℕ) : PZ1LatticePeriods m := by
  intro γ
  obtain ⟨⟨p, q⟩, hpq⟩ := chain_mem_of_qprim (pz1Form m) (pz1Phi m) (pz1Phi_qprim m) γ.chain
    γ.closed
  refine ⟨p, q, fun j => ?_⟩
  have := congrFun hpq j
  exact this.symm

/-- **`I₁` from the area identity alone.** -/
theorem pairZeroSyncFayCore_I₁Prop_of_area (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m) :
    pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_area_lattice hβ (Eventually.of_forall pz1_latticePeriods)

end ArithCoh.Jorgenson.Degeneration.PairZero
