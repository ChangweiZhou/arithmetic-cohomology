import RequestProject.Parshin.PrymAllRational.Gluing
import RequestProject.Parshin.PrymAllRational.Analytic
import RequestProject.Parshin.PrymAllRational.Closure
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization PrymDoubleConicPell

theorem boundary_integer_cast (u v : ℤ) :
    boundaryHomogeneousValue (u:ℝ) (v:ℝ)=(homogeneousBoundary u v:ℝ) := by
  rw [boundary_frame_eq]
  simp [homogeneousBoundary,homogeneousBoundaryValue,Int.cast_sum,
    Int.cast_mul,Int.cast_pow]

theorem arithmetic_coercivity {u v : ℤ} {D CD c : ℝ}
    (hc : 2*fubiniStudyHeight (u:ℝ) (v:ℝ)+Real.log c ≤
      Real.log |(homogeneousBoundary u v:ℝ)|)
    (hD : |D-Real.log (|boundaryHomogeneousValue (u:ℝ) (v:ℝ)|)| ≤ CD) :
    2*fubiniStudyHeight (u:ℝ) (v:ℝ)-(CD-Real.log c) ≤ D := by
  rw [boundary_integer_cast] at hD
  have hd := (abs_le.mp hD).1
  linarith

def smoothUnit : Set (ℝ × ℝ) := {z | boundaryHomogeneousValue z.1 z.2 ≠ 0}
def smoothPairs : Set (ℤ × ℤ) := {z | Nat.Coprime z.1.natAbs z.2.natAbs ∧
  homogeneousBoundary z.1 z.2 ≠ 0}
def pairUnit (z : ℤ × ℤ) : ℝ × ℝ := unitRepresentative (z.1:ℝ) (z.2:ℝ)
def pairHeight (z : ℤ × ℤ) : ℝ := fubiniStudyHeight (z.1:ℝ) (z.2:ℝ)

theorem smooth_pair_unit {z : ℤ × ℤ} (hz : z ∈ smoothPairs) :
    0 < radialLength (z.1:ℝ) (z.2:ℝ) ∧
    pairUnit z ∈ unitCircle ∧ pairUnit z ∈ smoothUnit := by
  have huv : (z.1:ℝ) ≠ 0 ∨ (z.2:ℝ) ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hu : z.1=0 := Int.cast_eq_zero.mp hn.1
    have hv : z.2=0 := Int.cast_eq_zero.mp hn.2
    exact hz.2 (by rw [homogeneousBoundary_factor]; simp [hu,hv])
  have hr := radialLength_pos huv
  refine ⟨hr,unitRepresentative_unit hr,?_⟩
  intro hp
  have hh := boundaryHomogeneousValue_normalize hr
  change boundaryHomogeneousValue (unitRepresentative (z.1:ℝ) (z.2:ℝ)).1
    (unitRepresentative (z.1:ℝ) (z.2:ℝ)).2 = 0 at hp
  rw [hp,mul_zero,boundary_integer_cast] at hh
  exact hz.2 (Int.cast_eq_zero.mp hh)

/-- Global constants are extracted from local continuous extensions, then
used for every rational specialization of this one pencil. Arithmetic
comparison and numerical Noether are explicit realizations, not final
W bounds; no bounded degree of stable reduction is used. -/
theorem all_rational_uniform_bound
    (phi delta L : (ℝ × ℝ) → ℝ) (h W D efin : (ℤ × ℤ) → ℝ)
    (CHfin CDfin c3 A0 : ℝ)
    (hphi : ContinuousOn (fun x => phi x-(1/2:ℝ)*Real.log (L x)) smoothUnit)
    (hdelta : ContinuousOn (fun x => delta x-(11/9:ℝ)*L x+6*Real.log (L x)) smoothUnit)
    (hphiNode : ∀ x ∈ unitCircle, x ∉ smoothUnit → ∃ r, Tendsto
      (fun y => phi y-(1/2:ℝ)*Real.log (L y)) (𝓝[smoothUnit] x) (𝓝 r))
    (hdeltaNode : ∀ x ∈ unitCircle, x ∉ smoothUnit → ∃ r, Tendsto
      (fun y => delta y-(11/9:ℝ)*L y+6*Real.log (L y)) (𝓝[smoothUnit] x) (𝓝 r))
    (hheight : ∀ z ∈ smoothPairs, h z=3*pairHeight z-phi (pairUnit z)+efin z)
    (hfinite : ∀ z ∈ smoothPairs, |efin z| ≤ CHfin)
    (hboundary : ∀ z ∈ smoothPairs,
      |D z-Real.log (|boundaryHomogeneousValue (z.1:ℝ) (z.2:ℝ)|)| ≤ CDfin)
    (hL : ∀ z ∈ smoothPairs, L (pairUnit z)=proximity A0 (z.1:ℝ) (z.2:ℝ))
    (hNoether : ∀ z ∈ smoothPairs, 12*h z=W z+D z+delta (pairUnit z)+c3) :
    ∃ Ccorr Cstar : ℝ, ∀ z ∈ smoothPairs,
      |9*W z-2*D z-38*pairHeight z| ≤ Ccorr ∧
      W z ≤ (7/3:ℝ)*D z+Cstar := by
  obtain ⟨Ch,CF,hCh,hCF,hglobal⟩ := global_hodge_delta_remainders
    unitCircle_compact phi delta L hphi hdelta hphiNode hdeltaNode
  obtain ⟨c,hc,hlow⟩ := frozen_boundary_lower_log
  let Ccorr := 108*(Ch+CHfin)+11*(CDfin+|Real.log A0|)+9*CF+9*|c3|
  refine ⟨Ccorr,(19*(CDfin-Real.log c)+Ccorr)/9,?_⟩
  intro z hz
  obtain ⟨hr,hunit,hs⟩ := smooth_pair_unit hz
  obtain ⟨hp,hd⟩ := hglobal (pairUnit z) hunit hs
  have hh : |h z-(3*pairHeight z-(1/2:ℝ)*Real.log (L (pairUnit z)))| ≤ Ch+CHfin := by
    rw [hheight z hz]
    obtain ⟨hpl,hpu⟩ := abs_le.mp hp
    obtain ⟨hel,heu⟩ := abs_le.mp (hfinite z hz)
    apply abs_le.mpr
    constructor <;> linarith
  have hD : |D z-(26*pairHeight z-L (pairUnit z))| ≤ CDfin+|Real.log A0| := by
    have ht := boundary_proximity_error (A0 := A0) hr hs (hboundary z hz)
    simpa only [pairHeight,hL z hz] using ht
  have hcorr := correlated_noether_error (hNoether z hz) hh hD hd
  have hlo := arithmetic_coercivity (hlow z.1 z.2 hz.2) (hboundary z hz)
  exact ⟨hcorr,uniform_seven_thirds hlo hcorr⟩
end ArithCoh.Parshin.PrymAllRational
