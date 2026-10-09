import RequestProject.Parshin.IterationTwenty.InteriorWall

/-! Conditional global asymptotic gates, with model/lattice and arithmetic
Noether inputs separated. No final upper estimate appears among the hypotheses. -/
set_option autoImplicit false
open Filter
open scoped Topology
namespace ArithCoh.Parshin.IterationTwentyOne

/-- Exact remainder from Noether. c carries the normalization constant. -/
theorem noether_remainder {h W D delta L c : ℝ}
    (hNoether : 12*h=W+D+delta-c) :
    (W-3*D)+68*L=12*(h-3*L)-4*(D-26*L)-delta+c := by linarith

theorem noether_error_bound {h W D delta L c Ch CD Cdelta : ℝ}
    (hNoether : 12*h=W+D+delta-c)
    (hh : |h-3*L|≤Ch) (hD : |D-26*L|≤CD) (hdelta : |delta|≤Cdelta) :
    |(W-3*D)+68*L|≤12*Ch+4*CD+Cdelta+|c| := by
  rw [noether_remainder hNoether]
  obtain ⟨hh1,hh2⟩ := abs_le.mp hh
  obtain ⟨hD1,hD2⟩ := abs_le.mp hD
  obtain ⟨hd1,hd2⟩ := abs_le.mp hdelta
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  apply abs_le.mpr;constructor <;> linarith

/-- Independent Horikawa elimination yields the same -68 coefficient. -/
theorem horikawa_remainder {W D D0 H Phi L : ℝ}
    (hHorikawa : W-3*D=4*(H-2*D0)/3+Phi) :
    (W-3*D)+68*L=4*H/3-8*(D0-26*L)/3+(Phi-4*L/3) := by linarith

theorem horikawa_error_bound {W D D0 H Phi L CH CD Cphi : ℝ}
    (hHorikawa : W-3*D=4*(H-2*D0)/3+Phi)
    (hH : |H|≤CH) (hD : |D0-26*L|≤CD) (hPhi : |Phi-4*L/3|≤Cphi) :
    |(W-3*D)+68*L|≤4*CH/3+8*CD/3+Cphi := by
  rw [horikawa_remainder hHorikawa]
  obtain ⟨hh1,hh2⟩ := abs_le.mp hH
  obtain ⟨hd1,hd2⟩ := abs_le.mp hD
  obtain ⟨hp1,hp2⟩ := abs_le.mp hPhi
  apply abs_le.mpr;constructor <;> linarith

/-- Bounded remainder implies eventual strict negativity as height diverges. -/
theorem eventual_strict_from_error {X : Type*} {l : Filter X} {W D L : X→ℝ} {C : ℝ}
    (hL : Tendsto L l atTop) (herror : ∀ x, |(W x-3*D x)+68*L x|≤C) :
    ∀ᶠ x in l, W x<3*D x := by
  filter_upwards [hL.eventually (eventually_gt_atTop (C/68))] with x hx
  have := (abs_le.mp (herror x)).2
  linarith

/-- Noether route: named arithmetic inputs with bounded errors suffice. -/
theorem noether_eventual_strict {X : Type*} {l : Filter X}
    {h W D delta L : X→ℝ} {c Ch CD Cdelta : ℝ}
    (hL : Tendsto L l atTop)
    (hNoether : ∀ x,12*h x=W x+D x+delta x-c)
    (hh : ∀ x, |h x-3*L x|≤Ch) (hD : ∀ x, |D x-26*L x|≤CD)
    (hdelta : ∀ x, |delta x|≤Cdelta) :
    ∀ᶠ x in l, W x<3*D x :=
  eventual_strict_from_error hL (fun x => noether_error_bound (hNoether x) (hh x) (hD x) (hdelta x))

/-- Horikawa route: bounded hyperelliptic defect and modular zero profile. -/
theorem horikawa_eventual_strict {X : Type*} {l : Filter X}
    {W D D0 H Phi L : X→ℝ} {CH CD Cphi : ℝ}
    (hL : Tendsto L l atTop)
    (hHorikawa : ∀ x,W x-3*D x=4*(H x-2*D0 x)/3+Phi x)
    (hH : ∀ x, |H x|≤CH) (hD : ∀ x, |D0 x-26*L x|≤CD)
    (hPhi : ∀ x, |Phi x-4*L x/3|≤Cphi) :
    ∀ᶠ x in l, W x<3*D x :=
  eventual_strict_from_error hL
    (fun x => horikawa_error_bound (hHorikawa x) (hH x) (hD x) (hPhi x))

/-- Limit of the normalized cost; the proof needs bounded errors only. -/
theorem normalized_cost_limit {X : Type*} {l : Filter X} {W D L : X→ℝ} {C : ℝ}
    (hL : Tendsto L l atTop) (herror : ∀ x, |(W x-3*D x)+68*L x|≤C) :
    Tendsto (fun x => (W x-3*D x)/L x) l (𝓝 (-68)) := by
  have herr := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun x => (abs_le.mp (herror x)).1))
    (Eventually.of_forall (fun x => (abs_le.mp (herror x)).2)) hL
  have h := herr.add_const (-68)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
  field_simp
  <;> ring

end ArithCoh.Parshin.IterationTwentyOne
