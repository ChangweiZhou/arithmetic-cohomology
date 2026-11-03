import Mathlib.Tactic

/-!
Picard XL-B: explicit polynomial identities in the normalization node chart.
Source candidate adapted and checked by the companion audit. Scheme-level normalization,
properness, connected components and RH genera are not formalized here.
-/
set_option autoImplicit false

namespace ArithCoh.Parshin.PicardXLB

variable {R : Type*} [CommRing R]

def nodeUnit (q : R) : R := 1 - q ^ 2

/-- z*q-s^3 factors through the normalized-cover relation V^3=q(1-q^2). -/
theorem node_base_certificate (u v q : R) :
    (nodeUnit q * u ^ 3) * q - (u * v) ^ 3 =
      -u ^ 3 * (v ^ 3 - q * nodeUnit q) := by
  unfold nodeUnit
  ring

/-- y^3-z^2+s^6 vanishes on the normalized-cover chart. -/
theorem node_cover_certificate (u v q : R) :
    (nodeUnit q * u ^ 2) ^ 3 - (nodeUnit q * u ^ 3) ^ 2 +
      (u * v) ^ 6 =
      u ^ 6 * (v ^ 3 - q * nodeUnit q) *
        (v ^ 3 + q * nodeUnit q) := by
  unfold nodeUnit
  ring

theorem node_base_vanishes (u v q : R)
    (h : v ^ 3 = q * nodeUnit q) :
    (nodeUnit q * u ^ 3) * q = (u * v) ^ 3 := by
  apply sub_eq_zero.mp
  calc
    _ = -u ^ 3 * (v ^ 3 - q * nodeUnit q) := node_base_certificate u v q
    _ = 0 := by rw [h]; ring

theorem node_cover_vanishes (u v q : R)
    (h : v ^ 3 = q * nodeUnit q) :
    (nodeUnit q * u ^ 2) ^ 3 - (nodeUnit q * u ^ 3) ^ 2 +
      (u * v) ^ 6 = 0 := by
  rw [node_cover_certificate]
  rw [h]
  ring

theorem cusp_normalization (u : R) :
    (u ^ 2) ^ 3 = (u ^ 3) ^ 2 := by
  ring

theorem node_chart_equations (u v q s : R) (hs : u*v=s)
    (hq : v^3=q*nodeUnit q) :
    (nodeUnit q*u^3)*q=s^3 ∧
      (nodeUnit q*u^2)^3=(nodeUnit q*u^3)^2-s^6 := by
  constructor
  · simpa [hs] using node_base_vanishes u v q hq
  · have h := node_cover_vanishes u v q hq
    rw [hs] at h
    linear_combination h

theorem tail_scaling (s X Y : R) :
    (s^2*Y)^3-(s^3*X)^2+s^6=s^6*(Y^3-X^2+1) := by ring

theorem tail_overlap {K : Type*} [Field K] (X Y : K) (hX : X≠0) :
    (Y/X)^3-(1/X)*nodeUnit (1/X)=(Y^3-X^2+1)/X^3 := by
  unfold nodeUnit
  field_simp
  <;> ring

theorem tail_overlap_iff {K : Type*} [Field K] (X Y : K) (hX : X≠0) :
    (Y/X)^3=(1/X)*nodeUnit (1/X) ↔ Y^3=X^2-1 := by
  have h := tail_overlap X Y hX
  constructor <;> intro he
  · have hh : (Y^3-X^2+1)/X^3=0 := by rw [←h,he];ring
    have hn : Y^3-X^2+1=0 := (div_eq_zero_iff).mp hh |>.resolve_right (pow_ne_zero _ hX)
    linear_combination hn
  · have hn : Y^3-X^2+1=0 := by rw [he];ring
    rw [hn,zero_div] at h
    exact sub_eq_zero.mp h

theorem generic_coordinates {K : Type*} [Field K] (u v q : K)
    (hu : u≠0) (hA : nodeUnit q≠0) :
    (nodeUnit q*u^3)/(nodeUnit q*u^2)=u ∧ (u*v)/u=v := by
  constructor <;> field_simp <;> ring

theorem component_genus_arithmetic :
    2*(1:ℤ)-2 = 3*(2*0-2)+3*(3-1) ∧
    2*(2:ℤ)-2 = 3*(2*0-2)+4*(3-1) ∧ (1:ℕ)+2=3 := by norm_num

end ArithCoh.Parshin.PicardXLB
