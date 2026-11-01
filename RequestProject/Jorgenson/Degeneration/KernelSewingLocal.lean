module

public import RequestProject.Jorgenson.Degeneration.TowerFaySeedLift

/-!
# Local covector families: holomorphic differentials on open parts of a surface

A coefficient family `c : S.ι → ℂ → E` of a finite holomorphic atlas `S` of `M` is a
**local covector family on `U ⊆ M`** (`LocalCov S U c`) if each `c i` is holomorphic on the part
of the chart target lying over `U`, and the covector law of `S` holds at every point of a
transition source lying over `U`. This avoids nested subtypes: a differential on the restricted
atlas `openAtlas S U` is the same as a local covector family on `U` (`LocalCov.of_openAtlas`,
`LocalCov.toOpenAtlas`), and restricting further to an open part of `U` only shrinks `U`
(`LocalCov.openAtlas_mono`).

These are the typing tools for sewing seeds with poles: a kernel with poles in a reserved disk
is a local covector family on the complement of the reserved disks, and the sewn kernel on the
plumbing fibre is a local covector family on the complement of the lifted reserved disks.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open scoped ContDiff

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.KernelSewing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.IteratedPlumbing

universe u v w

section Local

variable {M : Type u} [TopologicalSpace M]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Local covector family on `U`**: holomorphic over `U`, covector law over `U`. -/
def LocalCov (S : FiniteHolAtlas M) (U : Set M) (c : S.ι → ℂ → E) : Prop :=
  (∀ i, DifferentiableOn ℂ (c i) ((S.chart i).target ∩ (S.chart i).symm ⁻¹' U)) ∧
    ∀ i j z, z ∈ (transition S.chart i j).source → (S.chart i).symm z ∈ U →
      c i z = deriv (transition S.chart i j) z • c j (transition S.chart i j z)

theorem subtypeRestr_target_eq (e : OpenPartialHomeomorph M ℂ) (U : Opens M) (hU : Nonempty U) :
    (e.subtypeRestr hU).target = e.target ∩ e.symm ⁻¹' U := by
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    Opens.openPartialHomeomorphSubtypeCoe_target]

theorem openAtlas_target (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U) (i : S.ι) :
    ((openAtlas S U hU).chart i).target = (S.chart i).target ∩ (S.chart i).symm ⁻¹' U :=
  subtypeRestr_target_eq (S.chart i) U hU

theorem openAtlas_symm_val (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U) (i : S.ι)
    {z : ℂ} (hz : z ∈ ((openAtlas S U hU).chart i).target) :
    (((openAtlas S U hU).chart i).symm z : M) = (S.chart i).symm z :=
  (S.chart i).subtypeRestr_symm_apply hU hz

/-- The transitions of the restricted atlas are restrictions of the original transitions. -/
theorem openAtlas_transition (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U) (i j : S.ι) :
    transition (openAtlas S U hU).chart i j ≈
      (transition S.chart i j).restr ((S.chart i).target ∩ (S.chart i).symm ⁻¹' U) :=
  (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)

theorem openAtlas_transition_source (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U)
    (i j : S.ι) {z : ℂ} :
    z ∈ (transition (openAtlas S U hU).chart i j).source ↔
      z ∈ (transition S.chart i j).source ∧ z ∈ (S.chart i).target ∧ (S.chart i).symm z ∈ U := by
  rw [(openAtlas_transition S U hU i j).1,
    OpenPartialHomeomorph.restr_source' _ _ ((S.chart i).isOpen_inter_preimage_symm U.isOpen)]
  rfl

theorem openAtlas_transition_eventually (S : FiniteHolAtlas M) (U : Opens M) (hU : Nonempty U)
    (i j : S.ι) {z : ℂ} (hz : z ∈ (transition (openAtlas S U hU).chart i j).source) :
    (transition (openAtlas S U hU).chart i j : ℂ → ℂ) =ᶠ[𝓝 z] transition S.chart i j := by
  filter_upwards [(transition (openAtlas S U hU).chart i j).open_source.mem_nhds hz] with y hy
  rw [(openAtlas_transition S U hU i j).2 hy]
  rfl

namespace LocalCov

variable {S : FiniteHolAtlas M}

theorem mono {U U' : Set M} {c : S.ι → ℂ → E} (h : LocalCov S U c) (hU : U' ⊆ U) :
    LocalCov S U' c :=
  ⟨fun i => (h.1 i).mono (inter_subset_inter_right _ (preimage_mono hU)),
    fun i j z hz hzU => h.2 i j z hz (hU hzU)⟩

theorem add {U : Set M} {c d : S.ι → ℂ → E} (hc : LocalCov S U c) (hd : LocalCov S U d) :
    LocalCov S U (fun i z => c i z + d i z) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j z hz hzU => by
    show c i z + d i z = _ • (c j _ + d j _)
    rw [hc.2 i j z hz hzU, hd.2 i j z hz hzU, smul_add]⟩

theorem map {U : Set M} {c : S.ι → ℂ → E} (hc : LocalCov S U c) (L : E →L[ℂ] F) :
    LocalCov S U (fun i z => L (c i z)) :=
  ⟨fun i => L.differentiable.comp_differentiableOn (hc.1 i), fun i j z hz hzU => by
    dsimp only
    rw [hc.2 i j z hz hzU, map_smul]⟩

/-- A global differential is a local covector family on everything. -/
theorem of_differential (η : Differential S E) (U : Set M) : LocalCov S U (coefficient η) :=
  ⟨fun i => (coefficient_holomorphic η i).mono inter_subset_left,
    fun i j _ hz _ => coefficient_transform η i j hz⟩

/-- A local covector family on everything is a global differential. -/
def toDifferential {c : S.ι → ℂ → E} (h : LocalCov S univ c) : Differential S E :=
  ⟨c, fun i => by simpa only [preimage_univ, inter_univ] using h.1 i,
    fun i j z hz => h.2 i j z hz (mem_univ _)⟩

@[simp] theorem coefficient_toDifferential {c : S.ι → ℂ → E} (h : LocalCov S univ c)
    (i : S.ι) (z : ℂ) : coefficient h.toDifferential i z = c i z := rfl

/-- **Restriction**: a local covector family on `U₁` gives one on any part `V` of an open
`U` lying over `U₁`, for the restricted atlas. -/
theorem openAtlas_mono {U₁ : Set M} {c : S.ι → ℂ → E} (h : LocalCov S U₁ c)
    (U : Opens M) (hU : Nonempty U) (V : Set U) (hV : ∀ x ∈ V, (x : M) ∈ U₁) :
    LocalCov (openAtlas S U hU) V c := by
  constructor
  · intro i
    apply (h.1 i).mono
    rintro z ⟨hz, hzV⟩
    have hz' := hz
    rw [openAtlas_target] at hz'
    refine ⟨hz'.1, ?_⟩
    change (S.chart i).symm z ∈ U₁
    rw [← openAtlas_symm_val S U hU i hz]
    exact hV _ hzV
  · intro i j z hz hzV
    have hs := (openAtlas_transition_source S U hU i j).mp hz
    have hzt : z ∈ ((openAtlas S U hU).chart i).target := hz.1
    have hU₁ : (S.chart i).symm z ∈ U₁ := by
      rw [← openAtlas_symm_val S U hU i hzt]
      exact hV _ hzV
    have hev := openAtlas_transition_eventually S U hU i j hz
    rw [hev.deriv_eq, hev.eq_of_nhds]
    exact h.2 i j z hs.1 hU₁

/-- **Into the restricted atlas**: a local covector family on an open `U` gives the
holomorphy and covector law of the restricted atlas `openAtlas S U`. -/
theorem toOpenAtlas {U : Opens M} (hU : Nonempty U) {c : S.ι → ℂ → E} (h : LocalCov S U c) :
    (∀ i, DifferentiableOn ℂ (c i) ((openAtlas S U hU).chart i).target) ∧
      ∀ i j z, z ∈ (transition (openAtlas S U hU).chart i j).source →
        c i z = deriv (transition (openAtlas S U hU).chart i j) z •
          c j (transition (openAtlas S U hU).chart i j z) := by
  have h' := h.openAtlas_mono U hU univ (fun x _ => x.2)
  exact ⟨fun i => by simpa only [preimage_univ, inter_univ] using h'.1 i,
    fun i j z hz => h'.2 i j z hz (mem_univ _)⟩

/-- The differential on the restricted atlas given by a local covector family on `U`. -/
def toOpenAtlasDifferential {U : Opens M} (hU : Nonempty U) {c : S.ι → ℂ → E}
    (h : LocalCov S U c) : Differential (openAtlas S U hU) E :=
  ⟨c, (h.toOpenAtlas hU).1, (h.toOpenAtlas hU).2⟩

@[simp] theorem coefficient_toOpenAtlasDifferential {U : Opens M} (hU : Nonempty U)
    {c : S.ι → ℂ → E} (h : LocalCov S U c) (i : S.ι) (z : ℂ) :
    coefficient (h.toOpenAtlasDifferential hU) i z = c i z := rfl

/-- **Out of the restricted atlas**: holomorphy and the covector law for `openAtlas S U` give a
local covector family on `U`. -/
theorem of_openAtlas {U : Opens M} (hU : Nonempty U) {c : S.ι → ℂ → E}
    (hholo : ∀ i, DifferentiableOn ℂ (c i) ((openAtlas S U hU).chart i).target)
    (hlaw : ∀ i j z, z ∈ (transition (openAtlas S U hU).chart i j).source →
        c i z = deriv (transition (openAtlas S U hU).chart i j) z •
          c j (transition (openAtlas S U hU).chart i j z)) :
    LocalCov S U c := by
  constructor
  · intro i
    rw [← openAtlas_target]
    exact hholo i
  · intro i j z hz hzU
    have hz' : z ∈ (transition (openAtlas S U hU).chart i j).source :=
      (openAtlas_transition_source S U hU i j).mpr ⟨hz, hz.1, hzU⟩
    have hev := openAtlas_transition_eventually S U hU i j hz'
    rw [hlaw i j z hz', hev.deriv_eq, hev.eq_of_nhds]

theorem of_openAtlasDifferential {U : Opens M} (hU : Nonempty U)
    (η : Differential (openAtlas S U hU) E) : LocalCov S U (fun i z => coefficient η i z) :=
  of_openAtlas hU (coefficient_holomorphic η) (fun i j _ hz => coefficient_transform η i j hz)

end LocalCov

end Local


section Fibre

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)

/-- **Local reading of the neck overlap.** As `differentialRead_covector`, for a local covector
family on a part `V` of the exterior containing the overlap. -/
theorem localRead_covector (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first)
    (he₂ : S.chart e₂ = B.second) (V : Set B.exterior) (hV : (overlap B τ).source ⊆ V)
    (c : S.ι → ℂ → ℂ) (hc : LocalCov (openAtlas S B.exterior B.exterior_nonempty) V c)
    (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : ∀ x : B.exterior, x ∈ (firstBranch B τ).source →
      c e₁ (B.first x) = sewnDifferential τ r f₁ f₂ (B.first x))
    (h₂ : ∀ x : B.exterior, x ∈ (secondBranch B τ).source →
      c e₂ (B.second x) = sewnDifferential τ (-r) f₂ f₁ (B.second x))
    (i : S.ι) {z : ℂ} (hz : z ∈ (differentialReadTransition B τ S i).source) :
    c i z = deriv (differentialReadTransition B τ S i) z *
      sewnDifferential τ r f₁ f₂ (differentialReadTransition B τ S i z) := by
  let C := (openAtlas S B.exterior B.exterior_nonempty).chart
  let f := C i
  let R := differentialReadTransition B τ S i
  have hov : f.symm z ∈ (overlap B τ).source := hz.2.1
  have hb : f.symm z ∈ (firstBranch B τ).source ∪ (secondBranch B τ).source := by
    rw [← overlap_source]
    exact hov
  rcases hb with hb | hb
  · have hbase : z ∈ (transition C i e₁).source := by
      refine ⟨hz.1, ?_⟩
      change f.symm z ∈ ((S.chart e₁).subtypeRestr B.exterior_nonempty).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      change (f.symm z : X) ∈ (S.chart e₁).source
      rw [he₁]
      exact (firstBranch_source B τ (f.symm z) hb).1
    have hv : transition C i e₁ z = B.first (f.symm z) := by
      change S.chart e₁ (f.symm z : X) = _
      rw [he₁]
    have he := differentialRead_first_eventually B τ S i e₁ he₁ hz hb
    have hw := hc.2 i e₁ z hbase (hV hov)
    rw [hv, h₁ (f.symm z) hb] at hw
    rw [he.deriv_eq, he.eq_of_nhds, hv]
    exact hw
  · have hp := (secondBranch_source B τ (f.symm z) hb).1
    have hbase : z ∈ (transition C i e₂).source := by
      refine ⟨hz.1, ?_⟩
      change f.symm z ∈ ((S.chart e₂).subtypeRestr B.exterior_nonempty).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      change (f.symm z : X) ∈ (S.chart e₂).source
      rwa [he₂]
    have hv : transition C i e₂ z = B.second (f.symm z) := by
      change S.chart e₂ (f.symm z : X) = _
      rw [he₂]
    let w := B.second (f.symm z)
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by
      have h := B.exterior_norm_second (f.symm z) hp
      change 0 < ‖B.second (f.symm z)‖
      linarith)
    have he := differentialRead_second_eventually B τ S i e₂ he₂ hz hb
    have hswap : HasDerivAt (neckSwap τ) (-τ.value / w ^ 2) (transition C i e₂ z) := by
      rw [hv]
      exact neckSwap_hasDerivAt τ hw0
    have hd := hswap.comp z
      (transition_hasDerivAt C (openAtlas S B.exterior B.exterior_nonempty).holo i e₂ hbase)
    have hdR := hd.congr_of_eventuallyEq he
    have hread : R z = neckSwap τ w := by
      have hval := he.eq_of_nhds
      change R z = neckSwap τ (transition C i e₂ z) at hval
      rwa [hv] at hval
    have hw := hc.2 i e₂ z hbase (hV hov)
    rw [hv, h₂ (f.symm z) hb] at hw
    have hs := sewnDifferential_transform τ (-r) f₂ f₁ hw0
    simp only [neg_neg] at hs
    rw [(neckSwap_hasDerivAt τ hw0).deriv] at hs
    change c i z = deriv R z * sewnDifferential τ r f₁ f₂ (R z)
    rw [hdR.deriv, hread]
    rw [← hs] at hw
    simpa only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hw

variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

theorem plumbing_chart_inl (i : S.ι) :
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inl i) =
      ((openAtlas S B.exterior B.exterior_nonempty).chart i).lift_openEmbedding
        (exterior_openEmbedding B τ) := rfl

theorem plumbing_chart_inr (k : Unit) :
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr k) =
      ((neckDifferentialAtlas τ).chart k).lift_openEmbedding (neck_openEmbedding B τ) := rfl

/-- **Sewing on an open part of the fibre containing the neck.** A local covector family `c` on
the part `exteriorInclusion ⁻¹' W` of the exterior, matching the Laurent neck coefficient on the
two branches, together with that neck coefficient is a local covector family on `W` for the
plumbing differential atlas. -/
theorem localCov_plumbing (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first)
    (he₂ : S.chart e₂ = B.second) (W : Set (Fiber B τ))
    (hneck : Set.range (neckInclusion B τ) ⊆ W)
    (c : S.ι → ℂ → ℂ)
    (hc : LocalCov (openAtlas S B.exterior B.exterior_nonempty) (exteriorInclusion B τ ⁻¹' W) c)
    (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h₁ : ∀ x : B.exterior, x ∈ (firstBranch B τ).source →
      c e₁ (B.first x) = sewnDifferential τ r f₁ f₂ (B.first x))
    (h₂ : ∀ x : B.exterior, x ∈ (secondBranch B τ).source →
      c e₂ (B.second x) = sewnDifferential τ (-r) f₂ f₁ (B.second x)) :
    LocalCov (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) W
      (Sum.elim c (fun _ => sewnDifferential τ r f₁ f₂)) := by
  let S' := plumbingDifferentialAtlas B τ S hcharts hfirst hsecond
  let C := liftedChart (exterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (openAtlas S B.exterior B.exterior_nonempty).chart (neckDifferentialAtlas τ).chart
  have hC : S'.chart = C := rfl
  have hhol : ∀ i j, transition C i j ∈ complexGroupoid :=
    differentialChart_holomorphic B τ S hcharts hfirst hsecond
  -- the overlap lies over `W`
  have hV : (overlap B τ).source ⊆ exteriorInclusion B τ ⁻¹' W := by
    intro x hx
    apply hneck
    exact ⟨overlap B τ x, ((OpenGluing.left_eq_right (overlap B τ) x _).mpr
      ⟨hx, rfl⟩).symm⟩
  -- the cross law, from the branch identities
  have hcross : ∀ i z, z ∈ (transition C (Sum.inl i) (Sum.inr ())).source →
      c i z = deriv (transition C (Sum.inl i) (Sum.inr ())) z *
        sewnDifferential τ r f₁ f₂ (transition C (Sum.inl i) (Sum.inr ()) z) := by
    intro i z hz
    let T := transition C (Sum.inl i) (Sum.inr ())
    let R := differentialReadTransition B τ S i
    have he : T ≈ R := OpenGluing.cross_lift_transition (overlap B τ)
      ((S.chart i).subtypeRestr B.exterior_nonempty)
      (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
    have hr : z ∈ R.source := by rw [← he.1]; exact hz
    have hev : (T : ℂ → ℂ) =ᶠ[𝓝 z] R := by
      filter_upwards [T.open_source.mem_nhds hz] with w hw
      exact he.2 hw
    change c i z = deriv T z * sewnDifferential τ r f₁ f₂ (T z)
    rw [hev.deriv_eq, he.2 hz]
    exact localRead_covector B τ S e₁ e₂ he₁ he₂ _ hV c hc r f₁ f₂ h₁ h₂ i hr
  constructor
  · intro a
    cases a with
    | inl i =>
      apply (hc.1 i).mono
      rintro z ⟨hz, hzW⟩
      exact ⟨hz, hzW⟩
    | inr k =>
      apply (sewnDifferential_holomorphic τ r f₁ f₂ hf₁ hf₂).mono
      rintro z ⟨hz, -⟩
      change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target at hz
      rwa [Opens.openPartialHomeomorphSubtypeCoe_target] at hz
  · intro a b z hz hzW
    rw [hC] at hz hzW ⊢
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [C, transition, liftedChart,
          OpenPartialHomeomorph.lift_openEmbedding_trans] at hz ⊢
        exact hc.2 i j z hz hzW
      | inr k => cases k; exact hcross i z hz
    | inr k =>
      cases k
      cases b with
      | inr k' =>
        cases k'
        have hz1 : z ∈ ((neckDifferentialAtlas τ).chart ()).target := hz.1
        change sewnDifferential τ r f₁ f₂ z = deriv (transition C (Sum.inr ()) (Sum.inr ())) z •
          sewnDifferential τ r f₁ f₂ (transition C (Sum.inr ()) (Sum.inr ()) z)
        have htr : transition C (Sum.inr ()) (Sum.inr ()) =
            transition (neckDifferentialAtlas τ).chart () () := by
          simp only [C, transition, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
        rw [htr, transition_deriv_self (neckDifferentialAtlas τ).chart () hz1, one_smul]
        exact (congrArg (sewnDifferential τ r f₁ f₂)
          (((neckDifferentialAtlas τ).chart ()).right_inv hz1)).symm
      | inl i =>
        have hpoint : (C (Sum.inr ())).symm z ∈ (C (Sum.inl i)).source := hz.2
        have hw : transition C (Sum.inr ()) (Sum.inl i) z ∈
            (transition C (Sum.inl i) (Sum.inr ())).source := by
          refine ⟨(C (Sum.inl i)).map_source hpoint, ?_⟩
          change (C (Sum.inl i)).symm ((C (Sum.inl i)) ((C (Sum.inr ())).symm z)) ∈
            (C (Sum.inr ())).source
          rw [(C (Sum.inl i)).left_inv hpoint]
          exact (C (Sum.inr ())).map_target hz.1
        have hback : transition C (Sum.inl i) (Sum.inr ())
            (transition C (Sum.inr ()) (Sum.inl i) z) = z := by
          change (C (Sum.inr ())) ((C (Sum.inl i)).symm
            ((C (Sum.inl i)) ((C (Sum.inr ())).symm z))) = z
          rw [(C (Sum.inl i)).left_inv hpoint, (C (Sum.inr ())).right_inv hz.1]
        have hh := hcross i (transition C (Sum.inr ()) (Sum.inl i) z) hw
        rw [hback] at hh
        change sewnDifferential τ r f₁ f₂ z = deriv (transition C (Sum.inr ()) (Sum.inl i)) z •
          c i (transition C (Sum.inr ()) (Sum.inl i) z)
        rw [hh, smul_eq_mul, ← mul_assoc, mul_comm (deriv _ z),
          transition_deriv_inverse C hhol (Sum.inr ()) (Sum.inl i) hz, one_mul]

end Fibre

section Reserved

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable {B : BaseCharts X} (τ : Parameter) {S : FiniteHolAtlas X}

/-- The lifted reserved disks avoid the neck: the neck lies in the exterior of the lifted pair. -/
theorem neck_subset_secondLevel_exterior (Rv : ReservedCharts B S) :
    Set.range (neckInclusion B τ) ⊆ ((secondLevelCharts τ Rv).exterior : Set (Fiber B τ)) := by
  rintro p hp (hd | hd)
  · exact Set.disjoint_left.mp (secondLevel_first_disjoint_neck τ Rv)
      (deletedDisk_subset_source _ (secondLevelCharts τ Rv).first_disk hd) hp
  · exact Set.disjoint_left.mp (secondLevel_second_disjoint_neck τ Rv)
      (deletedDisk_subset_source _ (secondLevelCharts τ Rv).second_disk hd) hp

theorem exteriorInclusion_mem_deletedDisk_iff (k : S.ι) (c : OpenPartialHomeomorph X ℂ)
    (hk : S.chart k = c) (hc : Metric.closedBall (0 : ℂ) 1 ⊆ c.target)
    (hsrc : c.source ⊆ (B.exterior : Set X)) (x : B.exterior) :
    exteriorInclusion B τ x ∈ deletedDisk (differentialChart B τ S (Sum.inl k)) ↔
      (x : X) ∈ deletedDisk c := by
  have htgt : ((S.chart k).subtypeRestr B.exterior_nonempty).target = c.target := by
    have h := differentialChart_inl_target B τ S k (by rw [hk]; exact hsrc)
    rw [hk] at h
    exact h
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hzt : z ∈ ((S.chart k).subtypeRestr B.exterior_nonempty).target := by
      rw [htgt]; exact quarter_disk_subset hc hz
    refine ⟨z, hz, ?_⟩
    have h1 : exteriorInclusion B τ (((S.chart k).subtypeRestr B.exterior_nonempty).symm z) =
        exteriorInclusion B τ x := hzx
    have h2 := (exterior_openEmbedding B τ).injective h1
    have h3 := (S.chart k).subtypeRestr_symm_apply B.exterior_nonempty hzt
    rw [← h2]
    change c.symm z = ((((S.chart k).subtypeRestr B.exterior_nonempty).symm z : B.exterior) : X)
    rw [← hk]
    exact h3.symm
  · rintro ⟨z, hz, hzx⟩
    have hzt : z ∈ ((S.chart k).subtypeRestr B.exterior_nonempty).target := by
      rw [htgt]; exact quarter_disk_subset hc hz
    refine ⟨z, hz, ?_⟩
    change exteriorInclusion B τ (((S.chart k).subtypeRestr B.exterior_nonempty).symm z) =
      exteriorInclusion B τ x
    congr 1
    apply Subtype.ext
    have h3 := (S.chart k).subtypeRestr_symm_apply B.exterior_nonempty hzt
    change ((((S.chart k).subtypeRestr B.exterior_nonempty).symm z : B.exterior) : X) = x
    rw [show ((((S.chart k).subtypeRestr B.exterior_nonempty).symm z : B.exterior) : X) =
      (S.chart k).symm z from h3, hk]
    exact hzx

/-- **The exterior of the lifted reserved pair, read on the old exterior**: exactly the exterior
of the reserved pair. -/
theorem exteriorInclusion_mem_secondLevel_exterior (Rv : ReservedCharts B S) (x : B.exterior) :
    exteriorInclusion B τ x ∈ ((secondLevelCharts τ Rv).exterior : Set (Fiber B τ)) ↔
      (x : X) ∈ (Rv.R.exterior : Set X) := by
  have h₁ := exteriorInclusion_mem_deletedDisk_iff τ Rv.r₁ Rv.R.first Rv.hr₁ Rv.R.first_disk
    (source_subset_exterior B _ Rv.first_first Rv.first_second) x
  have h₂ := exteriorInclusion_mem_deletedDisk_iff τ Rv.r₂ Rv.R.second Rv.hr₂ Rv.R.second_disk
    (source_subset_exterior B _ Rv.second_first Rv.second_second) x
  change exteriorInclusion B τ x ∉ deletedDisk (secondLevelCharts τ Rv).first ∪
      deletedDisk (secondLevelCharts τ Rv).second ↔
    (x : X) ∉ deletedDisk Rv.R.first ∪ deletedDisk Rv.R.second
  rw [secondLevelCharts_first, secondLevelCharts_second, Set.mem_union, Set.mem_union, h₁, h₂]

end Reserved

end ArithCoh.Jorgenson.Degeneration.KernelSewing
