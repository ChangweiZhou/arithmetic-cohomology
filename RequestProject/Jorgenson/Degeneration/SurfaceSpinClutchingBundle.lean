module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinClutchingGauge

/-! Actual vector-bundle gluing of a finite-atlas spin line to a trivial neck.
The only overlap data are scalar clutching functions and their local continuous,
nonzero and cocycle laws; the global bundle is constructed, not supplied. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
variable (S : FiniteHolAtlas X) (P : SpinAtlas S) (f : X → M) (V : Set M)
variable (β : S.ι → X → ℂ)

def clutchedSpinBaseSet : S.ι ⊕ Unit → Set M
  | .inl i => f '' (S.chart i).source
  | .inr _ => V

theorem clutchedSpinBaseSet_cover (hc : ∀ p : M, p ∈ Set.range f ∨ p ∈ V) (p : M) :
    ∃ i, p ∈ clutchedSpinBaseSet S f V i := by
  rcases hc p with ⟨x,rfl⟩ | hp
  · obtain ⟨i,hi⟩ := S.cover x
    exact ⟨.inl i,x,hi,rfl⟩
  · exact ⟨.inr (),hp⟩

theorem extendedClutchGauge_nonzero (hf : Function.Injective f)
    (hn : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (i : S.ι ⊕ Unit) (p : M) (hp : p ∈ clutchedSpinBaseSet S f V i) :
    extendedClutchGauge S P f V β i p ≠ 0 := by
  cases i with
  | inl i =>
    obtain ⟨x,hx,rfl⟩ := hp
    simpa only [extendedClutchGauge,hf.extend_apply] using clutchGauge_nonzero S P f V β hn i x hx
  | inr i => exact one_ne_zero

theorem clutchedSpinChange_comp (hf : Function.Injective f)
    (hn : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (i j k : S.ι ⊕ Unit) (p : M)
    (hp : p ∈ clutchedSpinBaseSet S f V i ∩ clutchedSpinBaseSet S f V j ∩ clutchedSpinBaseSet S f V k) :
    clutchedSpinChange S P f V β j k p * clutchedSpinChange S P f V β i j p =
      clutchedSpinChange S P f V β i k p := by
  have hj := extendedClutchGauge_nonzero S P f V β hf hn j p hp.1.2
  have hk := extendedClutchGauge_nonzero S P f V β hf hn k p hp.2
  unfold clutchedSpinChange
  field_simp [hj,hk]

private theorem spinBody_inter_body (hf : Function.Injective f) (i j : S.ι) :
    clutchedSpinBaseSet S f V (.inl i) ∩ clutchedSpinBaseSet S f V (.inl j) =
      f '' ((S.chart i).source ∩ (S.chart j).source) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    have he' : y = x := hf he
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  · rintro ⟨x,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨x,hi,rfl⟩,⟨x,hj,rfl⟩⟩

private theorem spinBody_inter_neck (i : S.ι) :
    clutchedSpinBaseSet S f V (.inl i) ∩ clutchedSpinBaseSet S f V (.inr ()) =
      f '' ((S.chart i).source ∩ f ⁻¹' V) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hv⟩
    exact ⟨x,⟨hx,hv⟩,rfl⟩
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hv⟩

theorem clutchedSpinChange_continuousOn (hf : IsOpenEmbedding f)
    (hn : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (hcomp : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source → f x ∈ V →
      β j x * P.change i j x = β i x)
    (hcont : ∀ i, ContinuousOn (β i) ((S.chart i).source ∩ f ⁻¹' V))
    (i j : S.ι ⊕ Unit) : ContinuousOn (clutchedSpinChange S P f V β i j)
      (clutchedSpinBaseSet S f V i ∩ clutchedSpinBaseSet S f V j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [spinBody_inter_body S f V hf.injective i j]
      apply hf.isInducing.continuousOn_image_iff.mpr
      apply (P.change_continuousOn i j).congr
      intro x hx
      exact clutchedSpinChange_body_body S P f V β hf.injective hn hcomp i j x hx
    | inr j =>
      cases j
      rw [spinBody_inter_neck S f V i]
      apply hf.isInducing.continuousOn_image_iff.mpr
      apply (hcont i).congr
      intro x hx
      exact clutchedSpinChange_body_neck S P f V β hf.injective i x hx.2
  | inr i =>
    cases i
    cases j with
    | inl j =>
      rw [inter_comm,spinBody_inter_neck S f V j]
      apply hf.isInducing.continuousOn_image_iff.mpr
      apply ((hcont j).inv₀ (fun x hx => hn j x hx.1 hx.2)).congr
      intro x hx
      exact clutchedSpinChange_neck_body S P f V β hf.injective j x hx.2
    | inr j =>
      cases j
      change ContinuousOn (fun _ : M => (1 : ℂ) / 1) _
      simpa only [div_one] using (continuousOn_const : ContinuousOn (fun _ : M => (1 : ℂ)) _)

def clutchedSpinBundleCore (hf : IsOpenEmbedding f) (hV : IsOpen V)
    (hc : ∀ p : M, p ∈ Set.range f ∨ p ∈ V)
    (hn : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (hcomp : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source → f x ∈ V →
      β j x * P.change i j x = β i x)
    (hcont : ∀ i, ContinuousOn (β i) ((S.chart i).source ∩ f ⁻¹' V)) :
    VectorBundleCore ℂ M ℂ (S.ι ⊕ Unit) where
  baseSet := clutchedSpinBaseSet S f V
  isOpen_baseSet i := by
    cases i with
    | inl i => exact hf.isOpenMap _ (S.chart i).open_source
    | inr _ => exact hV
  indexAt p := (clutchedSpinBaseSet_cover S f V hc p).choose
  mem_baseSet_at p := (clutchedSpinBaseSet_cover S f V hc p).choose_spec
  coordChange i j p := clutchedSpinChange S P f V β i j p • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i p hp z := by
    have hn' := extendedClutchGauge_nonzero S P f V β hf.injective hn i p hp
    simp only [clutchedSpinChange,div_self hn',one_smul,ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j :=
    (clutchedSpinChange_continuousOn S P f V β hf hn hcomp hcont i j).smul continuousOn_const
  coordChange_comp i j k p hp z := by
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [← mul_assoc,clutchedSpinChange_comp S P f V β hf.injective hn i j k p hp]

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
