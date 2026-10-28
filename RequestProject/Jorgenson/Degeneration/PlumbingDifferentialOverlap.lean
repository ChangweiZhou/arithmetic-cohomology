module

public import RequestProject.Jorgenson.Degeneration.PlumbingGlobalDifferential

/-! # Reading the differential overlap in marked exterior charts

On the two branches, the actual overlap map agrees locally with the marked
coordinate transition, or with its composition with z ↦ τ/z. Thus its actual
derivative is determined by the already proved transition and swap derivatives.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

def differentialReadTransition (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (i : S.ι) :=
  ((openAtlas S B.exterior B.exterior_nonempty).chart i).symm.trans
    ((overlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty))

theorem differentialRead_first_eventually (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (i e : S.ι) (he : S.chart e = B.first) {z : ℂ}
    (hz : z ∈ (differentialReadTransition B τ S i).source)
    (hb : ((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z ∈ (firstBranch B τ).source) :
    (differentialReadTransition B τ S i : ℂ → ℂ) =ᶠ[𝓝 z]
      transition (openAtlas S B.exterior B.exterior_nonempty).chart i e := by
  let f := (openAtlas S B.exterior B.exterior_nonempty).chart i
  have hm : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹' (firstBranch B τ).source :=
    (f.isOpen_inter_preimage_symm (firstBranch B τ).open_source).mem_nhds ⟨hz.1, hb⟩
  filter_upwards [hm] with w hw
  change ((overlap B τ (f.symm w) : τ.neck) : ℂ) =
    (S.chart e).subtypeRestr B.exterior_nonempty (f.symm w)
  rw [overlap_first B τ _ hw.2, firstBranch_apply B τ _ hw.2]
  change B.first (f.symm w : X) = S.chart e (f.symm w : X)
  rw [he]

theorem differentialRead_second_eventually (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (i e : S.ι) (he : S.chart e = B.second) {z : ℂ}
    (hz : z ∈ (differentialReadTransition B τ S i).source)
    (hb : ((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z ∈ (secondBranch B τ).source) :
    (differentialReadTransition B τ S i : ℂ → ℂ) =ᶠ[𝓝 z]
      neckSwap τ ∘ transition (openAtlas S B.exterior B.exterior_nonempty).chart i e := by
  let f := (openAtlas S B.exterior B.exterior_nonempty).chart i
  have hm : ∀ᶠ w in 𝓝 z, w ∈ f.target ∩ f.symm ⁻¹' (secondBranch B τ).source :=
    (f.isOpen_inter_preimage_symm (secondBranch B τ).open_source).mem_nhds ⟨hz.1, hb⟩
  filter_upwards [hm] with w hw
  change ((overlap B τ (f.symm w) : τ.neck) : ℂ) =
    neckSwap τ ((S.chart e).subtypeRestr B.exterior_nonempty (f.symm w))
  rw [overlap_second B τ _ hw.2, secondBranch_apply B τ _ hw.2]
  change τ.value / B.second (f.symm w : X) = τ.value / S.chart e (f.symm w : X)
  rw [he]

/-- The two marked local coefficient identities imply the full covector
law on the actual exterior overlap, in every exterior chart. -/
theorem differentialRead_covector (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (ω : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ)
    (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : ∀ x : B.exterior, x ∈ (firstBranch B τ).source →
      coefficient ω e₁ (B.first x) = sewnDifferential τ r f₁ f₂ (B.first x))
    (h₂ : ∀ x : B.exterior, x ∈ (secondBranch B τ).source →
      coefficient ω e₂ (B.second x) = sewnDifferential τ (-r) f₂ f₁ (B.second x))
    (i : S.ι) {z : ℂ} (hz : z ∈ (differentialReadTransition B τ S i).source) :
    coefficient ω i z = deriv (differentialReadTransition B τ S i) z *
      sewnDifferential τ r f₁ f₂ (differentialReadTransition B τ S i z) := by
  let C := (openAtlas S B.exterior B.exterior_nonempty).chart
  let f := C i
  let R := differentialReadTransition B τ S i
  have hb : f.symm z ∈ (firstBranch B τ).source ∪ (secondBranch B τ).source := by
    rw [← overlap_source]
    exact hz.2.1
  rcases hb with hb | hb
  · have hp := (firstBranch_source B τ (f.symm z) hb).1
    have hbase : z ∈ (transition C i e₁).source := by
      refine ⟨hz.1, ?_⟩
      change f.symm z ∈ ((S.chart e₁).subtypeRestr B.exterior_nonempty).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      change (f.symm z : X) ∈ (S.chart e₁).source
      rwa [he₁]
    have hv : transition C i e₁ z = B.first (f.symm z) := by
      change S.chart e₁ (f.symm z : X) = _
      rw [he₁]
    have he := differentialRead_first_eventually B τ S i e₁ he₁ hz hb
    have hw := coefficient_transform ω i e₁ hbase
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
    have hw := coefficient_transform ω i e₂ hbase
    rw [hv, h₂ (f.symm z) hb] at hw
    have hs := sewnDifferential_transform τ (-r) f₂ f₁ hw0
    simp only [neg_neg] at hs
    rw [(neckSwap_hasDerivAt τ hw0).deriv] at hs
    change coefficient ω i z = deriv R z * sewnDifferential τ r f₁ f₂ (R z)
    rw [hdR.deriv, hread]
    rw [← hs] at hw
    simpa only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hw

/-- The preceding law is the law for the actual lifted quotient charts. -/
theorem exteriorNeckMatch_of_marked {B : BaseCharts X} (τ : Parameter) (S : FiniteHolAtlas X)
    (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (ω : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ)
    (a : Fay.CoeffSpace) (r : ℂ)
    (h₁ : ∀ x : B.exterior, x ∈ (firstBranch B τ).source →
      coefficient ω e₁ (B.first x) =
        sewnDifferential τ r (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) (B.first x))
    (h₂ : ∀ x : B.exterior, x ∈ (secondBranch B τ).source →
      coefficient ω e₂ (B.second x) =
        sewnDifferential τ (-r) (Fay.coefficientFunction a 1) (Fay.coefficientFunction a 0) (B.second x)) :
    ExteriorNeckMatch B τ S ω a r := by
  intro i z hz
  let T := transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ())
  let R := differentialReadTransition B τ S i
  have he : T ≈ R := OpenGluing.cross_lift_transition (overlap B τ)
    ((S.chart i).subtypeRestr B.exterior_nonempty)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
  have hr : z ∈ R.source := by rw [← he.1]; exact hz
  have hev : (T : ℂ → ℂ) =ᶠ[𝓝 z] R := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    exact he.2 hw
  change coefficient ω i z = deriv T z *
    sewnDifferential τ r (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) (T z)
  rw [hev.deriv_eq, he.2 hz]
  exact differentialRead_covector B τ S e₁ e₂ he₁ he₂ ω r _ _ h₁ h₂ i hr

end ArithCoh.Jorgenson.Degeneration.Plumbing
