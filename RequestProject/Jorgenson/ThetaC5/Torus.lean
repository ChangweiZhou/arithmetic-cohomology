module

public import RequestProject.Jorgenson.ThetaC5.ThetaNull
public import Mathlib.Analysis.Complex.Liouville

/-!
# C5 on the torus base of pair 0: `h⁰ = 0` for the even spin structures of the flat torus

On the marked flat torus `torusBaseAtlas b hb` (`FayBaseTateAtlas`) with the flat spin structure
`torusMarkedSpin b hb ε δ` of the character `(m, n) ↦ (−1)^{εm + δn}`:

* a section `t` of the spin cocycle lifts to the function
  `F(W) = t_k(ζ_k(W)) · χ(W − lift_k(W))` on `ℂ` (`TorusSpin.F`), where `k` is any flat chart
  around `proj W` (`TorusSpin.G_indep`: independent of `k`) and `χ = charExp ε δ`;
* `F` is entire (`TorusSpin.F_differentiable`: locally `t_k(W + c)` times a constant) and
  satisfies `F(W + m + n i b) = (−1)^{εm+δn} F(W)` (`TorusSpin.F_add_coord`), so it is bounded
  (its values are those on the compact fundamental square), hence constant (Liouville);
* for `ε = true`, `F(W + 1) = −F(W)` forces `F = 0`, hence `t = 0`;
* **`torusMarkedSpin_h0`**: `(spinCocycle (torusMarkedSpin b hb true δ)).h0 = 0`;
* **`towerC5_torus_h0`**: the field `torus_h0` of `TowerThetaResidual`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex
open scoped Real

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ForwardJorgensonM0v7

namespace TorusSpin

variable (b : ℝ) (hb : 0 < b)

/-- A flat chart around each point of the torus. -/
def kOf (P : FlatTorus) : Bool × Bool := Classical.choose ((torusAtlas 0 b hb).cover P)

theorem kOf_mem (P : FlatTorus) : P ∈ (torusChart 0 b hb (kOf b hb P)).source :=
  Classical.choose_spec ((torusAtlas 0 b hb).cover P)

theorem coordHomeo_symm_add (W : ℂ) (q : ℝ × ℝ) :
    (coordHomeo 0 b hb).symm (W + coordHomeo 0 b hb q) = (coordHomeo 0 b hb).symm W + q := by
  apply (coordHomeo 0 b hb).injective
  rw [coordHomeo_add, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem torusChart_eq_coord (k : Bool × Bool) (P : FlatTorus) :
    torusChart 0 b hb k P = coordHomeo 0 b hb (lift k P) := rfl

/-- Near `W`, the lift of `proj W'` in a flat chart is the flat coordinate plus a constant. -/
theorem lift_proj_locally (k : Bool × Bool) {W : ℂ}
    (hP : proj b hb W ∈ (torusChart 0 b hb k).source) :
    ∃ q : ℝ × ℝ, ∀ᶠ W' in 𝓝 W, lift k (proj b hb W') = (coordHomeo 0 b hb).symm W' + q := by
  simp only [mem_torusChart_source, proj_apply, circleChart_source, mem_compl_iff,
    mem_singleton_iff] at hP
  obtain ⟨m, hm⟩ := circle_local_translation (offset k.1) hP.1
  obtain ⟨n, hn⟩ := circle_local_translation (offset k.2) hP.2
  refine ⟨((m : ℝ), (n : ℝ)), ?_⟩
  filter_upwards [(Complex.continuous_re.continuousAt (x := W)).eventually hm,
    ((Complex.continuous_im.div_const b).continuousAt (x := W)).eventually hn] with W' h1 h2
  rw [coordHomeo_symm_eq]
  change (circleChart (offset k.1) (proj b hb W').1, circleChart (offset k.2) (proj b hb W').2) = _
  rw [proj_apply]
  exact Prod.ext_iff.mpr ⟨by rw [Prod.fst_add]; exact h1, by rw [Prod.snd_add]; exact h2⟩

theorem coord_mem_lat (m n : ℤ) : coordHomeo 0 b hb ((m : ℝ), (n : ℝ)) ∈ (lat b hb).lattice :=
  (mem_lat_iff b hb).mpr ⟨m, n, by rw [coordHomeo_apply]; push_cast; ring⟩

theorem norm_charExp (ε δ : Bool) (q : ℝ × ℝ) : ‖charExp ε δ q‖ = 1 := by
  rw [charExp, Complex.norm_exp]
  simp

theorem charExp_ne_zero (ε δ : Bool) (q : ℝ × ℝ) : charExp ε δ q ≠ 0 := by
  rw [charExp]; exact Complex.exp_ne_zero _

theorem charExp_one_zero (δ : Bool) : charExp true δ (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) = -1 := by
  rw [charExp]
  simp [bit, Complex.exp_pi_mul_I]

variable (δ : Bool)

theorem coeff_flat {k' k : Bool × Bool} {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart (Sum.inl k') (Sum.inl k)).source) :
    (spinCocycle (torusMarkedSpin b hb true δ)).coeff (Sum.inl k') (Sum.inl k) z =
      charExp true δ (lift k' ((torusChart 0 b hb k').symm z) -
        lift k ((torusChart 0 b hb k').symm z)) := by
  change spinLineCoeff (torusMarkedSpin b hb true δ) (Sum.inl k') (Sum.inl k) z = _
  rw [spinLineCoeff_of_mem _ _ _ hz, torusMarkedSpin_change]
  simp only [chartRootT, flatIdx, div_one, one_mul]
  rfl

variable (t : (torusBaseAtlas b hb).ι → ℂ → ℂ)

/-- The lift of `t` in the flat chart `k`. -/
def G (k : Bool × Bool) (W : ℂ) : ℂ :=
  t (Sum.inl k) (torusChart 0 b hb k (proj b hb W)) *
    charExp true δ ((coordHomeo 0 b hb).symm W - lift k (proj b hb W))

/-- **The lift of `t` to `ℂ`.** -/
def F (W : ℂ) : ℂ := G b hb δ t (kOf b hb (proj b hb W)) W

variable {b hb δ t}
variable (ht : t ∈ (spinCocycle (torusMarkedSpin b hb true δ)).sections)
include ht

theorem sec_flat {k' k : Bool × Bool} {P : FlatTorus}
    (hk' : P ∈ (torusChart 0 b hb k').source) (hk : P ∈ (torusChart 0 b hb k).source) :
    t (Sum.inl k') (torusChart 0 b hb k' P) =
      charExp true δ (lift k' P - lift k P) * t (Sum.inl k) (torusChart 0 b hb k P) := by
  have hz : torusChart 0 b hb k' P ∈
      (transition (torusBaseAtlas b hb).chart (Sum.inl k') (Sum.inl k)).source := by
    refine ⟨(torusChart 0 b hb k').map_source hk', ?_⟩
    change (torusChart 0 b hb k').symm (torusChart 0 b hb k' P) ∈ (torusChart 0 b hb k).source
    rw [(torusChart 0 b hb k').left_inv hk']
    exact hk
  have hP : (torusChart 0 b hb k').symm (torusChart 0 b hb k' P) = P :=
    (torusChart 0 b hb k').left_inv hk'
  have h := ht.2.2 (Sum.inl k') (Sum.inl k) _ hz
  rw [coeff_flat b hb δ hz, hP] at h
  rw [h]
  congr 1
  change t _ (torusChart 0 b hb k ((torusChart 0 b hb k').symm (torusChart 0 b hb k' P))) = _
  rw [hP]

theorem G_indep {k' k : Bool × Bool} {W : ℂ}
    (hk' : proj b hb W ∈ (torusChart 0 b hb k').source)
    (hk : proj b hb W ∈ (torusChart 0 b hb k).source) :
    G b hb δ t k' W = G b hb δ t k W := by
  unfold G
  rw [sec_flat ht hk' hk, show ∀ a c d : ℂ, a * c * d = c * (a * d) by intros; ring,
    charExp_mul]
  congr 2
  abel

theorem F_eq {k : Bool × Bool} {W : ℂ} (hk : proj b hb W ∈ (torusChart 0 b hb k).source) :
    F b hb δ t W = G b hb δ t k W :=
  G_indep ht (kOf_mem b hb _) hk

theorem F_add_coord (W : ℂ) (m n : ℤ) :
    F b hb δ t (W + coordHomeo 0 b hb ((m : ℝ), (n : ℝ))) =
      F b hb δ t W * charExp true δ ((m : ℝ), (n : ℝ)) := by
  have hproj : proj b hb (W + coordHomeo 0 b hb ((m : ℝ), (n : ℝ))) = proj b hb W :=
    proj_add_lat b hb W (coord_mem_lat b hb m n)
  unfold F G
  rw [hproj, coordHomeo_symm_add, mul_assoc, charExp_mul]
  congr 2
  abel

theorem F_differentiable : Differentiable ℂ (F b hb δ t) := by
  intro W
  set k := kOf b hb (proj b hb W)
  have hk := kOf_mem b hb (proj b hb W)
  obtain ⟨q, hq⟩ := lift_proj_locally b hb k hk
  have hU : ∀ᶠ W' in 𝓝 W, proj b hb W' ∈ (torusChart 0 b hb k).source :=
    (continuous_proj b hb).continuousAt.preimage_mem_nhds
      ((torusChart 0 b hb k).open_source.mem_nhds hk)
  have hev : F b hb δ t =ᶠ[𝓝 W] fun W' =>
      t (Sum.inl k) (W' + coordHomeo 0 b hb q) * charExp true δ (-q) := by
    filter_upwards [hU, hq] with W' h1 h2
    rw [F_eq ht h1, G, torusChart_eq_coord, h2, coordHomeo_add, Homeomorph.apply_symm_apply]
    congr 2
    abel
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hW : W + coordHomeo 0 b hb q = torusChart 0 b hb k (proj b hb W) := by
    rw [torusChart_eq_coord, hq.self_of_nhds, coordHomeo_add, Homeomorph.apply_symm_apply]
  have hmem : W + coordHomeo 0 b hb q ∈ (torusChart 0 b hb k).target := by
    rw [hW]; exact (torusChart 0 b hb k).map_source hk
  have hd : DifferentiableAt ℂ (t (Sum.inl k)) (W + coordHomeo 0 b hb q) :=
    (ht.1 (Sum.inl k)).differentiableAt
      ((torusChart 0 b hb k).open_target.mem_nhds hmem)
  exact ((hd.comp W (differentiableAt_id.add_const _)).mul_const _)

theorem F_bounded : Bornology.IsBounded (range (F b hb δ t)) := by
  set K : Set ℂ := (coordHomeo 0 b hb) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (coordHomeo 0 b hb).continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (F_differentiable ht).continuous.continuousOn
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨W, rfl⟩
  set x := (coordHomeo 0 b hb).symm W
  set W₀ := coordHomeo 0 b hb (Int.fract x.1, Int.fract x.2)
  have hW₀ : W₀ ∈ K := ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩
  have hW : W = W₀ + coordHomeo 0 b hb ((⌊x.1⌋ : ℝ), (⌊x.2⌋ : ℝ)) := by
    rw [← coordHomeo_add]
    have : ((Int.fract x.1, Int.fract x.2) + ((⌊x.1⌋ : ℝ), (⌊x.2⌋ : ℝ)) : ℝ × ℝ) = x :=
      Prod.ext (Int.fract_add_floor _) (Int.fract_add_floor _)
    rw [this, Homeomorph.apply_symm_apply]
  rw [hW, F_add_coord ht, norm_mul, norm_charExp, mul_one]
  exact hC W₀ hW₀

theorem F_eq_zero (W : ℂ) : F b hb δ t W = 0 := by
  have h1 : F b hb δ t (W + coordHomeo 0 b hb (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ))) = F b hb δ t W :=
    (F_differentiable ht).apply_eq_apply_of_bounded (F_bounded ht) _ _
  rw [F_add_coord ht, charExp_one_zero] at h1
  linear_combination -h1 / 2

theorem sec_eq_zero (i : (torusBaseAtlas b hb).ι) (z : ℂ) : t i z = 0 := by
  by_cases hz : z ∈ ((torusBaseAtlas b hb).chart i).target
  · set P := ((torusBaseAtlas b hb).chart i).symm z
    obtain ⟨k, hk⟩ := (torusAtlas 0 b hb).cover P
    change P ∈ (torusChart 0 b hb k).source at hk
    -- the flat chart value vanishes
    set z' := torusChart 0 b hb k P
    have hpz : proj b hb z' = P := by
      rw [← torusChart_symm_eq_proj b hb k, (torusChart 0 b hb k).left_inv hk]
    have hF := F_eq_zero ht z'
    rw [F_eq ht (by rw [hpz]; exact hk), G, hpz] at hF
    have h0 : t (Sum.inl k) z' = 0 :=
      (mul_eq_zero.mp hF).resolve_right (charExp_ne_zero _ _ _)
    have hsrc : z ∈ (transition (torusBaseAtlas b hb).chart i (Sum.inl k)).source := ⟨hz, hk⟩
    rw [ht.2.2 i (Sum.inl k) z hsrc]
    change _ * t (Sum.inl k) (torusChart 0 b hb k P) = 0
    rw [h0, mul_zero]
  · exact ht.2.1 i z hz

end TorusSpin

/-- **`h⁰ = 0` for the flat spin structures `(true, δ)` of the marked flat torus.** -/
theorem torusMarkedSpin_h0 (b : ℝ) (hb : 0 < b) (δ : Bool) :
    (spinCocycle (torusMarkedSpin b hb true δ)).h0 = 0 := by
  unfold ArithCoh.Theta.LineCocycle.h0
  suffices h : (spinCocycle (torusMarkedSpin b hb true δ)).sections = ⊥ by
    rw [h, finrank_bot]
  rw [eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  funext i z
  exact TorusSpin.sec_eq_zero ht i z

/-- **The field `torus_h0`**: `h⁰ = 0` for the even spin structure of the torus base of pair 0. -/
theorem towerC5_torus_h0 : (spinCocycle (towerSupply7.geom 0).pair.Q₁).h0 = 0 :=
  torusMarkedSpin_h0 1 one_pos true

end ArithCoh.Jorgenson.ThetaC5
