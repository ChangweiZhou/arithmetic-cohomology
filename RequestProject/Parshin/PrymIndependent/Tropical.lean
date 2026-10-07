module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymIndependent

/-- Parallel resistance for four positive edge lengths. Its graph realization
is separate from the rational identities proved in this file. -/
def fourParallelResistance (a b c d : ℝ) : ℝ :=
  a*b*c*d / (a*b*c+a*b*d+a*c*d+b*c*d)

/-- The rational expression for epsilon in Cinkir's four-banana table.
This definition is not a formal construction of Zhang's invariant. -/
def fourBananaEpsilon (a b c d : ℝ) : ℝ :=
  2*(a+b+c+d)/9+4*fourParallelResistance a b c d/9

theorem fourParallel_denominator_pos {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0<a*b*c+a*b*d+a*c*d+b*c*d := by positivity

/-- A linear envelope is possible even though the exact invariant is rational. -/
theorem fourParallelResistance_bounds {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0<fourParallelResistance a b c d ∧
      fourParallelResistance a b c d ≤ (a+b+c+d)/16 := by
  have hD := fourParallel_denominator_pos ha hb hc hd
  constructor
  · unfold fourParallelResistance; positivity
  · unfold fourParallelResistance
    apply (div_le_iff₀ hD).mpr
    have hid : (a+b+c+d)*(a*b*c+a*b*d+a*c*d+b*c*d)-16*(a*b*c*d)=
        (a-b)^2*c*d+(a-c)^2*b*d+(a-d)^2*b*c+
        (b-c)^2*a*d+(b-d)^2*a*c+(c-d)^2*a*b := by ring
    have hnon : 0 ≤ (a-b)^2*c*d+(a-c)^2*b*d+(a-d)^2*b*c+
        (b-c)^2*a*d+(b-d)^2*a*c+(c-d)^2*a*b := by positivity
    nlinarith

/-- Certified piecewise-linear comparison bounds for the table expression. -/
theorem fourBananaEpsilon_bounds {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    2*(a+b+c+d)/9 < fourBananaEpsilon a b c d ∧
      fourBananaEpsilon a b c d ≤ (a+b+c+d)/4 := by
  obtain ⟨hr,hu⟩ := fourParallelResistance_bounds ha hb hc hd
  unfold fourBananaEpsilon
  constructor <;> linarith

def fourBananaSlice (x : ℝ) : ℝ := fourBananaEpsilon x 1 1 1

theorem fourBananaSlice_formula (x : ℝ) :
    fourBananaSlice x=2*(x+3)/9+4*x/(9*(3*x+1)) := by
  unfold fourBananaSlice fourBananaEpsilon fourParallelResistance
  have h : x*1*1+x*1*1+x*1*1+1*1*1=3*x+1 := by ring
  rw [h]
  simp only [mul_one]
  rw [←mul_div_assoc,div_div,mul_comm (3*x+1) 9]
  ring

theorem fourBananaSlice_midpoint_gap {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    fourBananaSlice ((a+c)/2)-(fourBananaSlice a+fourBananaSlice c)/2=
      (a-c)^2/(3*(3*a+1)*(3*c+1)*(3*((a+c)/2)+1)) := by
  rw [fourBananaSlice_formula, fourBananaSlice_formula, fourBananaSlice_formula]
  have hA : 3*a+1≠0 := by positivity
  have hC : 3*c+1≠0 := by positivity
  have hM : 3*((a+c)/2)+1≠0 := by positivity
  field_simp
  ring

theorem fourBananaSlice_strict_midpoint {a c : ℝ}
    (ha : 0<a) (hc : 0<c) (hne : a≠c) :
    (fourBananaSlice a+fourBananaSlice c)/2 < fourBananaSlice ((a+c)/2) := by
  have hgap := fourBananaSlice_midpoint_gap ha hc
  have hsq : 0<(a-c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hden : 0<3*(3*a+1)*(3*c+1)*(3*((a+c)/2)+1) := by positivity
  have hp := div_pos hsq hden
  linarith

/-- No affine formula holds on any nonempty open positive interval.
In particular, finite affine subdivisions cannot give the exact slice. -/
theorem fourBananaSlice_not_affine_on_interval {l u : ℝ}
    (hl : 0≤l) (hlu : l<u) :
    ¬∃ s t : ℝ, ∀ x∈Set.Ioo l u, fourBananaSlice x=s*x+t := by
  rintro ⟨s,t,h⟩
  let a := (2*l+u)/3
  let c := (l+2*u)/3
  have ha : 0<a := by dsimp [a]; linarith
  have hc : 0<c := by dsimp [c]; linarith
  have hne : a≠c := by dsimp [a,c]; intro he; linarith
  have hA := h a (show a∈Set.Ioo l u by constructor <;> dsimp [a] <;> linarith)
  have hC := h c (show c∈Set.Ioo l u by constructor <;> dsimp [c] <;> linarith)
  have hM := h ((a+c)/2)
    (show (a+c)/2∈Set.Ioo l u by constructor <;> dsimp [a,c] <;> linarith)
  have hs := fourBananaSlice_strict_midpoint ha hc hne
  rw [hA,hC,hM] at hs
  nlinarith

end ArithCoh.Parshin.PrymIndependent
