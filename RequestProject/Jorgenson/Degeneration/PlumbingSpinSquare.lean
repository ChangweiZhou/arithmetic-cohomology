module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinScalar
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinReadSquare

/-! The canonical-square law for the SAME clutched global plumbing bundle,
on every actual exterior/neck chart overlap and every actual fibre point. -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
include he₁ he₂ hcharts

private theorem spin_actual_holo (i j : S.ι ⊕ Unit) :
    transition (differentialChart B τ S) i j ∈ complexGroupoid :=
  differentialChart_holomorphic B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) i j

theorem plumbingSpinChange_cross_square (i : S.ι) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S (.inl i)).source ∩
      (differentialChart B τ S (.inr ())).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (.inl i) (.inr ()) p ^ 2 =
      deriv (transition (differentialChart B τ S) (.inr ()) (.inl i))
        (differentialChart B τ S (.inr ()) p) := by
  let C := differentialChart B τ S
  let f := (S.chart i).subtypeRestr B.exterior_nonempty
  have hp₁ : p ∈ exteriorInclusion B τ '' f.source := hp.1
  obtain ⟨x,hx,rfl⟩ := hp₁
  have hp' := hp
  have hn : exteriorInclusion B τ x ∈ Set.range (neckInclusion B τ) := by
    have hh : exteriorInclusion B τ x ∈ neckInclusion B τ '' Set.univ := hp'.2
    simpa only [Set.image_univ] using hh
  have hb := (exteriorInclusion_mem_neck_range B τ x).mp hn
  let z := f x
  have hval : C (.inl i) (exteriorInclusion B τ x) = z :=
    f.lift_openEmbedding_apply (exterior_openEmbedding B τ)
  have hz : z ∈ (transition C (.inl i) (.inr ())).source := by
    rw [← hval]
    simp only [transition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
    refine ⟨?_,?_⟩
    · exact (C (.inl i)).map_source hp'.1
    · change (C (.inl i)).symm ((C (.inl i)) (exteriorInclusion B τ x)) ∈ (C (.inr ())).source
      rw [(C (.inl i)).left_inv hp'.1]
      exact hp'.2
  have hv : transition C (.inl i) (.inr ()) z = C (.inr ()) (exteriorInclusion B τ x) := by
    rw [← hval]
    change C (.inr ()) ((C (.inl i)).symm ((C (.inl i)) _)) = _
    rw [(C (.inl i)).left_inv hp'.1]
  let R := spinReadTransition B τ S i
  have he : transition C (.inl i) (.inr ()) ≈ R :=
    OpenGluing.cross_lift_transition (overlap B τ) f
      (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
  have hr : z ∈ R.source := by rw [← he.1]; exact hz
  have hev : (transition C (.inl i) (.inr ()) : ℂ → ℂ) =ᶠ[𝓝 z] R := by
    filter_upwards [(transition C (.inl i) (.inr ())).open_source.mem_nhds hz] with w hw
    exact he.2 hw
  have hs := spinRead_clutching_square_inverse B τ S P e₁ e₂ he₁ he₂ i hr
  have hfx : f.symm z = x := f.left_inv hx
  change spinClutching B τ S P e₁ e₂ i (f.symm z) ^ 2 * deriv R z = 1 at hs
  rw [hfx,← hev.deriv_eq] at hs
  have hinv := transition_deriv_inverse C (spin_actual_holo B τ S e₁ e₂ he₁ he₂ hcharts) (.inl i) (.inr ()) hz
  rw [hv] at hinv
  rw [plumbingSpinChange_neck B τ S P e₁ e₂ he₁ he₂ i x hb]
  apply mul_right_cancel₀ (transition_deriv_ne_zero C
    (spin_actual_holo B τ S e₁ e₂ he₁ he₂ hcharts) (.inl i) (.inr ()) hz)
  exact hs.trans hinv.symm

theorem plumbingSpinChange_square (i j : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source ∩ (differentialChart B τ S j).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i j p ^ 2 =
      deriv (transition (differentialChart B τ S) j i) (differentialChart B τ S j p) := by
  let C := differentialChart B τ S
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hp₁ : p ∈ exteriorInclusion B τ '' ((S.chart i).subtypeRestr B.exterior_nonempty).source := hp.1
      obtain ⟨x,hx,rfl⟩ := hp₁
      have hp₂ : exteriorInclusion B τ x ∈ exteriorInclusion B τ ''
          ((S.chart j).subtypeRestr B.exterior_nonempty).source := hp.2
      obtain ⟨y,hy,he⟩ := hp₂
      have hxy := (exterior_openEmbedding B τ).injective he
      subst y
      have hi : (x : X) ∈ (S.chart i).source := by
        simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
      have hj : (x : X) ∈ (S.chart j).source := by
        simpa only [OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hy
      rw [plumbingSpinChange_exterior B τ S P e₁ e₂ he₁ he₂ i j x ⟨hi,hj⟩]
      have hval : differentialChart B τ S (.inl j) (exteriorInclusion B τ x) =
          (S.chart j).subtypeRestr B.exterior_nonempty x :=
        ((S.chart j).subtypeRestr B.exterior_nonempty).lift_openEmbedding_apply (exterior_openEmbedding B τ)
      rw [hval]
      have hsq := (P.restrictOpen B.exterior B.exterior_nonempty).square i j x ⟨hx,hy⟩
      simpa only [differentialChart,liftedChart,transition,OpenPartialHomeomorph.lift_openEmbedding_trans] using hsq
    | inr j =>
      cases j
      exact plumbingSpinChange_cross_square B τ S P e₁ e₂ he₁ he₂ hcharts i p hp
  | inr i =>
    cases i
    cases j with
    | inl j =>
      have hsq := plumbingSpinChange_cross_square B τ S P e₁ e₂ he₁ he₂ hcharts j p ⟨hp.2,hp.1⟩
      have hm := plumbingSpinChange_comp B τ S P e₁ e₂ he₁ he₂ (.inr ()) (.inl j) (.inr ()) p ⟨hp,hp.1⟩
      rw [plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂ (.inr ()) p hp.1] at hm
      have hm2 := congrArg (fun z : ℂ => z ^ 2) hm
      dsimp only at hm2
      rw [mul_pow,hsq,one_pow] at hm2
      have hz : C (.inl j) p ∈ (transition C (.inl j) (.inr ())).source := by
        refine ⟨(C (.inl j)).map_source hp.2,?_⟩
        change (C (.inl j)).symm ((C (.inl j)) p) ∈ (C (.inr ())).source
        rw [(C (.inl j)).left_inv hp.2]
        exact hp.1
      have hv : transition C (.inl j) (.inr ()) (C (.inl j) p) = C (.inr ()) p := by
        change C (.inr ()) ((C (.inl j)).symm ((C (.inl j)) p)) = _
        rw [(C (.inl j)).left_inv hp.2]
      have hinv := transition_deriv_inverse C (spin_actual_holo B τ S e₁ e₂ he₁ he₂ hcharts) (.inl j) (.inr ()) hz
      rw [hv] at hinv
      have hn : deriv (transition C (.inr ()) (.inl j)) (C (.inr ()) p) ≠ 0 := by
        intro hzero
        rw [hzero,zero_mul] at hinv
        exact zero_ne_one hinv
      apply mul_left_cancel₀ hn
      exact hm2.trans hinv.symm
    | inr j =>
      cases j
      rw [plumbingSpinChange_self B τ S P e₁ e₂ he₁ he₂ (.inr ()) p hp.1,one_pow,
        transition_deriv_self (differentialChart B τ S) (.inr ()) ((C (.inr ())).map_source hp.2)]

end ArithCoh.Jorgenson.Degeneration.Plumbing
