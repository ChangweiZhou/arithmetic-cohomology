import RequestProject.Parshin.IterationTwentyFive.CurrentJump
import RequestProject.Parshin.IterationTwentyFive.EdgeIntegral

/-! A two-edge graph with genus-one vertices. The graph epsilon below uses
its explicit resistance/tau/theta formula; no curve metric identification is
asserted. All positive lengths are quantified, not sampled. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyFive
open Envelope

def bananaLength (a b : ℝ) : Fin 2 → ℝ := ![a,b]
def bananaPotential (a b : ℝ) : Fin 2 → ℝ := ![a*b/(a+b),0]
def bananaResistance (a b : ℝ) : ℝ := a*b/(a+b)
def bananaTau (a b : ℝ) : ℝ := (a+b)/12
def bananaTheta (a b : ℝ) : ℝ := 8*bananaResistance a b
def bananaEpsilon (a b : ℝ) : ℝ := (8/3)*bananaTau a b + (1/6)*bananaTheta a b

theorem banana_poisson {a b : ℝ} (ha : 0<a) (hb : 0<b) (v : Fin 2) :
    laplacian (fun _ : Fin 2 => (0:Fin 2)) (fun _ => (1:Fin 2))
      (bananaLength a b) (bananaPotential a b) v =
      (if v=0 then 1 else 0)-(if v=1 then 1 else 0) := by
  have hab : a+b≠0 := (add_pos ha hb).ne'
  fin_cases v <;>
    simp [laplacian, ArithCoh.Parshin.divergence, current, gradient,
      bananaLength, bananaPotential, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem banana_minimum_energy {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    potentialEnergy (fun _ : Fin 2 => (0:Fin 2)) (fun _ => (1:Fin 2))
      (bananaLength a b) (bananaPotential a b) = bananaResistance a b := by
  have hp : ∀ e, 0 < bananaLength a b e := by intro e; fin_cases e <;> simp [bananaLength,ha,hb]
  have h := unit_charge_energy (fun _ : Fin 2 => (0:Fin 2)) (fun _ => (1:Fin 2))
    (bananaLength a b) hp (bananaPotential a b) 0 1 (banana_poisson ha hb)
  simpa [bananaPotential,bananaResistance] using h.1

def bananaTauEdges (a b : ℝ) : ℝ := (1/4)*
  (bananaResistance a b ^2/a+a*(1-bananaResistance a b/a)^2/3 +
   bananaResistance a b ^2/b+b*(1-bananaResistance a b/b)^2/3)

theorem banana_tau_edges {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    bananaTauEdges a b=bananaTau a b := by
  have h1 := ha.ne'
  have h2 := hb.ne'
  have h3 := (add_pos ha hb).ne'
  unfold bananaTauEdges bananaTau bananaResistance
  field_simp
  <;> ring

/-- Tau is the actual sum of edge integrals with the base vertex grounded. -/
theorem banana_tau_integral {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    bananaTau a b=(1/4)*
      ((∫ x in (0:ℝ)..a,
        (edgeSlope a (-bananaResistance a b) (1-bananaResistance a b/a) x)^2)+
       (∫ x in (0:ℝ)..b,
        (edgeSlope b (-bananaResistance a b) (1-bananaResistance a b/b) x)^2)) := by
  rw [edgeSlope_integral ha.ne',edgeSlope_integral hb.ne']
  rw [← banana_tau_edges ha hb]
  unfold bananaTauEdges
  ring

theorem banana_epsilon_formula (a b : ℝ) :
    bananaEpsilon a b = (2/9)*(a+b)+(4/3)*bananaResistance a b := by
  unfold bananaEpsilon bananaTau bananaTheta
  ring

theorem banana_resistance_jump {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bananaResistance (a+c) (b+d)-bananaResistance a b-bananaResistance c d =
      (a*d-b*c)^2/((a+b)*(c+d)*(a+b+c+d)) := by
  have h1 := (add_pos ha hb).ne'
  have h2 := (add_pos hc hd).ne'
  have h3 : a+b+c+d≠0 := (by positivity : 0<a+b+c+d).ne'
  have h4 : a+c+(b+d)≠0 := (by positivity : 0<a+c+(b+d)).ne'
  unfold bananaResistance
  field_simp
  <;> ring

theorem banana_epsilon_jump {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bananaEpsilon (a+c) (b+d)-bananaEpsilon a b-bananaEpsilon c d =
      (4/3)*(a*d-b*c)^2/((a+b)*(c+d)*(a+b+c+d)) := by
  simp only [banana_epsilon_formula]
  have h := banana_resistance_jump ha hb hc hd
  calc
    _ = (4/3)*(bananaResistance (a+c) (b+d)-bananaResistance a b-bananaResistance c d) := by ring
    _ = _ := by rw [h]; ring

theorem banana_epsilon_superadditive {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bananaEpsilon a b+bananaEpsilon c d ≤ bananaEpsilon (a+c) (b+d) := by
  have h := banana_epsilon_jump ha hb hc hd
  have hn : 0 ≤ (4/3:ℝ)*(a*d-b*c)^2/((a+b)*(c+d)*(a+b+c+d)) := by positivity
  linarith

theorem banana_epsilon_jump_zero_iff {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bananaEpsilon (a+c) (b+d)-bananaEpsilon a b-bananaEpsilon c d=0 ↔ a*d=b*c := by
  rw [banana_epsilon_jump ha hb hc hd]
  have hp : (a+b)*(c+d)*(a+b+c+d) ≠ 0 := (by positivity : 0<(a+b)*(c+d)*(a+b+c+d)).ne'
  simp [div_eq_zero_iff, hp, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]

theorem banana_epsilon_scale (a b k : ℝ) (hk : k≠0) :
    bananaEpsilon (k*a) (k*b)=k*bananaEpsilon a b := by
  simp only [banana_epsilon_formula,bananaResistance]
  by_cases hab : a+b=0
  · simp [← mul_add,hab]
  · have hkab : k*a+k*b≠0 := by rw [← mul_add]; exact mul_ne_zero hk hab
    field_simp
    <;> ring

end ArithCoh.Parshin.IterationTwentyFive
