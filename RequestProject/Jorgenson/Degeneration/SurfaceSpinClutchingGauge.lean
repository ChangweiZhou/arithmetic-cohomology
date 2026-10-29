module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinTransitionProperties

/-! Scalar gauges for gluing the original surface spin line to a trivial neck.
Ratios recover original spin transitions even when the selected gauge is discontinuous. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
variable (S : FiniteHolAtlas X) (P : SpinAtlas S) (f : X → M) (V : Set M)
variable (β : S.ι → X → ℂ)

def clutchGauge (i : S.ι) (x : X) : ℂ := by
  classical
  exact if f x ∈ V then β i x else P.change i (S.cover x).choose x

theorem clutchGauge_nonzero
    (hβ : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (i : S.ι) (x : X) (hx : x ∈ (S.chart i).source) :
    clutchGauge S P f V β i x ≠ 0 := by
  classical
  by_cases hv : f x ∈ V
  · simpa only [clutchGauge,if_pos hv] using hβ i x hx hv
  · simp only [clutchGauge,if_neg hv]
    exact P.change_ne_zero i (S.cover x).choose x ⟨hx,(S.cover x).choose_spec⟩

theorem clutchGauge_comp
    (hβ : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source → f x ∈ V →
      β j x * P.change i j x = β i x)
    (i j : S.ι) (x : X) (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) :
    clutchGauge S P f V β j x * P.change i j x = clutchGauge S P f V β i x := by
  classical
  by_cases hv : f x ∈ V
  · simpa only [clutchGauge,if_pos hv] using hβ i j x hx hv
  · simp only [clutchGauge,if_neg hv]
    exact P.comp i j (S.cover x).choose x ⟨hx,(S.cover x).choose_spec⟩

def extendedClutchGauge : S.ι ⊕ Unit → M → ℂ
  | .inl i => Function.extend f (clutchGauge S P f V β i) (fun _ => 1)
  | .inr _ => fun _ => 1

def clutchedSpinChange (i j : S.ι ⊕ Unit) (p : M) : ℂ :=
  extendedClutchGauge S P f V β i p / extendedClutchGauge S P f V β j p

theorem clutchedSpinChange_body_body (hf : Function.Injective f)
    (hβn : ∀ i x, x ∈ (S.chart i).source → f x ∈ V → β i x ≠ 0)
    (hβc : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source → f x ∈ V →
      β j x * P.change i j x = β i x)
    (i j : S.ι) (x : X) (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) :
    clutchedSpinChange S P f V β (.inl i) (.inl j) (f x) = P.change i j x := by
  simp only [clutchedSpinChange,extendedClutchGauge,hf.extend_apply]
  apply (div_eq_iff (clutchGauge_nonzero S P f V β hβn j x hx.2)).mpr
  simpa only [mul_comm] using (clutchGauge_comp S P f V β hβc i j x hx).symm

theorem clutchedSpinChange_body_neck (hf : Function.Injective f)
    (i : S.ι) (x : X) (hx : f x ∈ V) :
    clutchedSpinChange S P f V β (.inl i) (.inr ()) (f x) = β i x := by
  classical
  simp only [clutchedSpinChange,extendedClutchGauge,hf.extend_apply,div_one,clutchGauge,if_pos hx]

theorem clutchedSpinChange_neck_body (hf : Function.Injective f)
    (i : S.ι) (x : X) (hx : f x ∈ V) :
    clutchedSpinChange S P f V β (.inr ()) (.inl i) (f x) = (β i x)⁻¹ := by
  classical
  simp only [clutchedSpinChange,extendedClutchGauge,hf.extend_apply,clutchGauge,if_pos hx,one_div]

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
