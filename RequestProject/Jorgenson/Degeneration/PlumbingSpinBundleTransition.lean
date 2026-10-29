module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinBundle

/-! The produced global plumbing line retains the original normalization spin
changes and the literal constructed neck clutching maps, not just a bundle existence witness. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

theorem plumbingSpinBundleCore_exterior_transition (i j : S.ι) (x : B.exterior)
    (hx : (x : X) ∈ (S.chart i).source ∩ (S.chart j).source) (z : ℂ) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange (.inl i) (.inl j)
      (exteriorInclusion B τ x) z = P.change i j (x : X) * z := by
  let SE := openAtlas S B.exterior B.exterior_nonempty
  let PE := P.restrictOpen B.exterior B.exterior_nonempty
  let f := exteriorInclusion B τ
  let V := Set.range (neckInclusion B τ)
  let β := spinClutching B τ S P e₁ e₂
  have hn : ∀ i x, x ∈ (SE.chart i).source → f x ∈ V → β i x ≠ 0 := by
    intro i x hi hv
    apply spinClutching_ne_zero B τ S P e₁ e₂ he₁ he₂ i x
    · simpa only [SE,openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hi
    · exact (exteriorInclusion_mem_neck_range B τ x).mp hv
  have hc : ∀ i j x, x ∈ (SE.chart i).source ∩ (SE.chart j).source → f x ∈ V →
      β j x * PE.change i j x = β i x := by
    intro i j x hi hv
    apply spinClutching_comp B τ S P e₁ e₂ he₁ he₂ i j x
    · simpa only [SE,openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hi
    · exact (exteriorInclusion_mem_neck_range B τ x).mp hv
  have hx' : x ∈ (SE.chart i).source ∩ (SE.chart j).source := by
    simpa only [SE,openAtlas,restrictionChart,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hx
  change clutchedSpinChange SE PE f V β (.inl i) (.inl j) (f x) * z = _
  rw [clutchedSpinChange_body_body SE PE f V β (exterior_openEmbedding B τ).injective hn hc i j x hx']
  rfl

theorem plumbingSpinBundleCore_neck_transition (i : S.ι) (x : B.exterior)
    (hx : x ∈ (overlap B τ).source) (z : ℂ) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange (.inl i) (.inr ())
      (exteriorInclusion B τ x) z = spinClutching B τ S P e₁ e₂ i x * z := by
  let SE := openAtlas S B.exterior B.exterior_nonempty
  let PE := P.restrictOpen B.exterior B.exterior_nonempty
  change clutchedSpinChange SE PE (exteriorInclusion B τ) (Set.range (neckInclusion B τ))
    (spinClutching B τ S P e₁ e₂) (.inl i) (.inr ()) (exteriorInclusion B τ x) * z = _
  rw [clutchedSpinChange_body_neck SE PE (exteriorInclusion B τ) (Set.range (neckInclusion B τ))
    (spinClutching B τ S P e₁ e₂) (exterior_openEmbedding B τ).injective i x
    ((exteriorInclusion_mem_neck_range B τ x).mpr hx)]

end ArithCoh.Jorgenson.Degeneration.Plumbing
