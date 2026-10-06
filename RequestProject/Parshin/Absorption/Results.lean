module
public import RequestProject.Parshin.Absorption.Denominator
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Absorption

/-- Bridge flow vanishing uses the previously certified harmonic cut proof. -/
theorem harmonic_bridge_zero {E V : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (b : E → ℤ) (nonbridge : Finset E)
    (hdiv : ∀ v, ArithCoh.Parshin.divergence src dst (fun e => (b e:ℝ)) v = 0)
    (hcuts : ∀ e ∉ nonbridge, ∃ S : Finset V, src e ∈ S ∧ dst e ∉ S ∧
      ∀ e', e' ≠ e → (src e' ∈ S ↔ dst e' ∈ S)) :
    ∀ e ∉ nonbridge, b e = 0 := by
  intro e he
  obtain ⟨S,hs,hd,hcross⟩ := hcuts e he
  have hz := ArithCoh.Parshin.bridge_flow_zero src dst (fun e => (b e:ℝ)) S e hdiv hs hd hcross
  dsimp only at hz
  exact_mod_cast hz

/-- Local data vary with the finite place. No simultaneous discriminant
inequality is a field: it is derived from all compatible cover rules. -/
theorem budget_from_harmonic_covers {W : Type*} (places : Finset W) (weight : W → ℝ)
    (E V : W → Type*) [∀ w, Fintype (E w)] [∀ w, DecidableEq (E w)] [∀ w, DecidableEq (V w)]
    (length : ∀ w, E w → ℝ) (covers : ∀ w, Fin 3 → CircleCover (E w) (length w))
    (deck : ∀ w, Fin 3 → E w → E w) (src dst : ∀ w, E w → V w)
    (nonbridge : ∀ w, Finset (E w))
    (hlen : ∀ w e, 0 ≤ length w e)
    (hinvariant : ∀ w i e, (covers w i).f (deck w i e) = (covers w i).f e)
    (hchar : ∀ w i j e, i ≠ j → (covers w j).b (deck w i e) = -(covers w j).b e)
    (hdiv : ∀ w i v, ArithCoh.Parshin.divergence (src w) (dst w)
      (fun e => ((covers w i).b e:ℝ)) v = 0)
    (hcuts : ∀ w e, e ∉ nonbridge w → ∃ S : Finset (V w),
      src w e ∈ S ∧ dst w e ∉ S ∧ ∀ e', e' ≠ e → (src w e' ∈ S ↔ dst w e' ∈ S))
    {degree : ℝ} (hd : 0 < degree) (hw : ∀ w ∈ places, 0 ≤ weight w)
    {ΔE : Fin 3 → ℝ} {Δ0 : ℝ}
    (hΔE : ∀ i, ΔE i = (∑ w ∈ places, weight w*(covers w i).circleLength)/degree)
    (hΔ0 : Δ0 = (∑ w ∈ places, weight w*(∑ e ∈ nonbridge w, length w e))/degree) :
    (∑ i, ΔE i) ≤ 2*Δ0 := by
  have hlocal (w : W) : (∑ i, (covers w i).circleLength) ≤ 2*∑ e ∈ nonbridge w, length w e := by
    apply simultaneous_from_covers (length w) (covers w) (deck w) (nonbridge w) (hlen w) (hinvariant w) (hchar w)
    intro e he i
    exact harmonic_bridge_zero (src w) (dst w) (covers w i).b (nonbridge w) (hdiv w i) (hcuts w) e he
  simp_rw [hΔE]
  rw [hΔ0]
  exact simultaneous_global places weight (fun i w => (covers w i).circleLength)
    (fun w => ∑ e ∈ nonbridge w, length w e) hd hw (fun w _ => hlocal w)

/-- A uniform compact elliptic norm gives a common constant for every curve
whose quotient structure and local cover data give the preceding budget.
Here the budget argument is the already proved graph theorem, not a new
standard geometric hypothesis. -/
theorem uniform_criterion {Z X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (norm : X → ℝ) (hcont : Continuous norm) (hpos : ∀ x, 0 < norm x)
    (point : Z → Fin 3 → X)
    (h e δ0 δ1 δF : Z → ℝ) (hE ΔE : Z → Fin 3 → ℝ)
    (hiso : ∀ z, |h z-(∑ i, hE z i)| ≤ Real.log 8/2)
    (hsection : ∀ z i, 12*hE z i = ΔE z i-Real.log (norm (point z i)))
    (hbudget : ∀ z, (∑ i, ΔE z i) ≤ 2*δ0 z)
    (hnoether : ∀ z, 12*h z = e z+δ0 z+δ1 z+δF z-12*Real.log (2*Real.pi))
    (hwilms : ∀ z, -6*Real.log (2*Real.pi^4) ≤ δF z) :
    ∃ C : ℝ, ∀ z, e z ≤ δ0 z-δ1 z+C := by
  obtain ⟨B,hB⟩ := compact_elliptic_height norm hcont hpos
  refine ⟨criterionConstant B,?_⟩
  intro z
  exact elliptic_quotient_criterion (hiso z)
    (fun i => hB (point z i) (hE z i) (ΔE z i) (hsection z i))
    (hbudget z) (hnoether z) (hwilms z)

/-- Combining the independent elliptic bound with the existing corrected
metric identity closes the contact estimate at coefficient one half. -/
theorem uniform_contact {Z : Type*} (e δ0 δ1 hyp prox r : Z → ℝ) {C CΦ : ℝ}
    (he : ∀ z, e z = 1/3*δ0 z+3*δ1 z+4/3*hyp z+4/3*prox z+r z)
    (hupper : ∀ z, e z ≤ δ0 z-δ1 z+C) (hr : ∀ z, |r z| ≤ CΦ) :
    ∀ z, hyp z+prox z+3*δ1 z ≤ 1/2*δ0 z+3/4*(C+CΦ) :=
  fun z => contact_bound (he z) (hupper z) (hr z)

/-- Direct final criterion from the low-level cover rules: the simultaneous
budget is proved inside the theorem, rather than supplied as an assumption. -/
theorem criterion_from_harmonic_covers {W : Type*} (places : Finset W) (weight : W → ℝ)
    (E V : W → Type*) [∀ w, Fintype (E w)] [∀ w, DecidableEq (E w)] [∀ w, DecidableEq (V w)]
    (length : ∀ w, E w → ℝ) (covers : ∀ w, Fin 3 → CircleCover (E w) (length w))
    (deck : ∀ w, Fin 3 → E w → E w) (src dst : ∀ w, E w → V w)
    (nonbridge : ∀ w, Finset (E w))
    (hlen : ∀ w e, 0 ≤ length w e)
    (hinvariant : ∀ w i e, (covers w i).f (deck w i e) = (covers w i).f e)
    (hchar : ∀ w i j e, i ≠ j → (covers w j).b (deck w i e) = -(covers w j).b e)
    (hdiv : ∀ w i v, ArithCoh.Parshin.divergence (src w) (dst w)
      (fun e => ((covers w i).b e:ℝ)) v = 0)
    (hcuts : ∀ w e, e ∉ nonbridge w → ∃ S : Finset (V w),
      src w e ∈ S ∧ dst w e ∉ S ∧ ∀ e', e' ≠ e → (src w e' ∈ S ↔ dst w e' ∈ S))
    {degree : ℝ} (hd : 0 < degree) (hw : ∀ w ∈ places, 0 ≤ weight w)
    {ΔE : Fin 3 → ℝ} {Δ0 : ℝ}
    (hΔE : ∀ i, ΔE i = (∑ w ∈ places, weight w*(covers w i).circleLength)/degree)
    (hΔ0 : Δ0 = (∑ w ∈ places, weight w*(∑ e ∈ nonbridge w, length w e))/degree)
    {h e δ1 δF B : ℝ} {hE : Fin 3 → ℝ}
    (hiso : |h-(∑ i, hE i)| ≤ Real.log 8/2)
    (hEll : ∀ i, |12*hE i-ΔE i| ≤ B)
    (hnoether : 12*h = e+Δ0+δ1+δF-12*Real.log (2*Real.pi))
    (hwilms : -6*Real.log (2*Real.pi^4) ≤ δF) :
    e ≤ Δ0-δ1+criterionConstant B := by
  have hb := budget_from_harmonic_covers places weight E V length covers deck src dst nonbridge
    hlen hinvariant hchar hdiv hcuts hd hw hΔE hΔ0
  exact elliptic_quotient_criterion hiso hEll hb hnoether hwilms

end ArithCoh.Parshin.Absorption
