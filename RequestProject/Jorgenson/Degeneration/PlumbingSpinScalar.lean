module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinBundleTransition

/-! Scalar coordinate changes of the SAME constructed plumbing vector bundle,
with its original chart domains, continuity and cocycle. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

def plumbingSpinChange (i j : S.ι ⊕ Unit) (p : Fiber B τ) : ℂ :=
  (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p 1

theorem plumbingSpinBundleCore_baseSet (i : S.ι ⊕ Unit) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).baseSet i =
      (differentialChart B τ S i).source := by
  cases i with
  | inl i => rfl
  | inr i =>
    cases i
    change Set.range (neckInclusion B τ) = neckInclusion B τ '' Set.univ
    exact (Set.image_univ).symm

theorem plumbingSpinChange_apply (i j : S.ι ⊕ Unit) (p : Fiber B τ) (z : ℂ) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p z =
      plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i j p * z := by
  change _ * z = (_ * 1) * z
  rw [mul_one]

theorem plumbingSpinChange_self (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i i p = 1 := by
  have hp' : p ∈ (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).baseSet i := by
    rwa [plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂]
  exact (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange_self i p hp' 1

theorem plumbingSpinChange_comp (i j k : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source ∩ (differentialChart B τ S j).source ∩
      (differentialChart B τ S k).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ j k p *
      plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i j p =
        plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i k p := by
  have hp' : p ∈ (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).baseSet i ∩
      (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).baseSet j ∩
      (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).baseSet k := by
    simpa only [plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂] using hp
  have hh := (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange_comp i j k p hp' 1
  rw [plumbingSpinChange_apply B τ S P e₁ e₂ he₁ he₂] at hh
  exact hh

theorem plumbingSpinChange_continuousOn (i j : S.ι ⊕ Unit) :
    ContinuousOn (plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ i j)
      ((differentialChart B τ S i).source ∩ (differentialChart B τ S j).source) := by
  have hh := (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).continuousOn_coordChange i j
  have hc := hh.clm_apply (continuousOn_const (c := (1 : ℂ)))
  simpa only [plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂] using hc

theorem plumbingSpinChange_exterior (i j : S.ι) (x : B.exterior)
    (hx : (x : X) ∈ (S.chart i).source ∩ (S.chart j).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (.inl i) (.inl j)
      (exteriorInclusion B τ x) = P.change i j (x : X) := by
  simpa only [plumbingSpinChange,mul_one] using
    plumbingSpinBundleCore_exterior_transition B τ S P e₁ e₂ he₁ he₂ i j x hx 1

theorem plumbingSpinChange_neck (i : S.ι) (x : B.exterior)
    (hx : x ∈ (overlap B τ).source) :
    plumbingSpinChange B τ S P e₁ e₂ he₁ he₂ (.inl i) (.inr ())
      (exteriorInclusion B τ x) = spinClutching B τ S P e₁ e₂ i x := by
  simpa only [plumbingSpinChange,mul_one] using
    plumbingSpinBundleCore_neck_transition B τ S P e₁ e₂ he₁ he₂ i x hx 1

end ArithCoh.Jorgenson.Degeneration.Plumbing
