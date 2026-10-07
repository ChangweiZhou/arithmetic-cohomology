import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine
import RequestProject.Parshin.PrymAdelicPacket.SectionAssembly

/-!
# The combined Petri section estimate

The proposed root-independent corrected line has the formal geometric model
Petri^588 tensor discriminant^(-168). We construct that model and its actual
arithmetic comparison line, retaining its degree as a measured discrepancy.
No geometric line isomorphism, isometry, or discrepancy bound is assumed.

For one rational section, the product formula yields the exact equivalent
upper estimate. The geometric identification of its finite contribution with
a hyperelliptic/Horikawa divisor is a separate input. Separating boundary mass
cancels from the final right side because the Petri order contains twice that
mass; it is not being silently omitted from the original arithmetic degree.
-/

set_option autoImplicit false
noncomputable section
open NumberField

namespace ArithCoh.Parshin.PrymCorrelatedPacket

variable {K : Type*} [Field K] [NumberField K]
open MetrizedFractionalLine

/-- An actual arithmetic line with the target's Petri tensor powers. -/
def petriModel (P delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (P.tensorPower 588).tensor (delta.dual.tensorPower 168)

theorem petriModel_degree (P delta : MetrizedFractionalLine K) :
    (petriModel P delta).degree = 588*P.degree-168*delta.degree := by
  simp only [petriModel, tensor_degree, tensorPower_degree, dual_degree, Nat.cast_ofNat]
  ring

/-- The comparison measures every integral and metric difference. Equality
of rational divisor classes does not imply that its arithmetic degree is zero. -/
def petriDiscrepancy (C P delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  C.tensor (petriModel P delta).dual

theorem petriDiscrepancy_degree (C P delta : MetrizedFractionalLine K) :
    (petriDiscrepancy C P delta).degree = C.degree-588*P.degree+168*delta.degree := by
  rw [petriDiscrepancy, tensor_degree, dual_degree, petriModel_degree]
  ring

/-- If P uses compatible Quillen metrics, the common DRR constant contributes
the power147. Its identification with a universal genus constant is external. -/
def petriModelWithConstant (P delta U : MetrizedFractionalLine K) :
    MetrizedFractionalLine K := (petriModel P delta).tensor (U.tensorPower 147)

theorem petriModelWithConstant_degree (P delta U : MetrizedFractionalLine K) :
    (petriModelWithConstant P delta U).degree =
      588*P.degree-168*delta.degree+147*U.degree := by
  rw [petriModelWithConstant, tensor_degree, petriModel_degree, tensorPower_degree]
  norm_num

def petriDiscrepancyWithConstant (C P delta U : MetrizedFractionalLine K) :
    MetrizedFractionalLine K := C.tensor (petriModelWithConstant P delta U).dual

theorem petriDiscrepancy_constant_ledger (C P delta U : MetrizedFractionalLine K) :
    (petriDiscrepancy C P delta).degree =
      (petriDiscrepancyWithConstant C P delta U).degree+147*U.degree := by
  rw [petriDiscrepancyWithConstant, tensor_degree, dual_degree,
    petriModelWithConstant_degree, petriDiscrepancy_degree]
  ring

/-- One global section's finite interior cost minus its archimedean norm,
with the entire arithmetic comparison degree retained. -/
def combinedPetriCost (C P delta : MetrizedFractionalLine K)
    (s : K) (D₁ : ℝ) : ℝ :=
  P.finiteSectionDegree s-2*D₁-P.infiniteSectionLogNorm s +
    (petriDiscrepancy C P delta).degree/588

theorem combinedPetriCost_section_independent (C P delta : MetrizedFractionalLine K)
    {s s' : K} (hs : s ≠ 0) (hs' : s' ≠ 0) (D₁ : ℝ) :
    combinedPetriCost C P delta s D₁ = combinedPetriCost C P delta s' D₁ := by
  unfold combinedPetriCost
  have h := P.section_independent hs hs'
  linarith

/-- The degree ledger follows from genuine arithmetic tensor degrees and
one common section, not from independently favorable local frames. -/
theorem combinedPetriCost_degree (C P delta : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (D₀ D₁ : ℝ) (hDelta : delta.degree = D₀+D₁) :
    C.degree = 588*combinedPetriCost C P delta s D₁-168*D₀+1008*D₁ := by
  unfold combinedPetriCost
  rw [petriDiscrepancy_degree, P.degree_eq_section hs, hDelta]
  ring

/-- Exact global one-sided target with all section and comparison costs.
The separating contribution cancels algebraically against its budget share. -/
theorem corrected_packet_upper_iff (C P delta : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (D₀ D₁ H : ℝ) (hDelta : delta.degree = D₀+D₁) :
    C.degree ≤ 1008*(D₀+D₁)+441*H ↔
      combinedPetriCost C P delta s D₁ ≤ 2*D₀+(3/4:ℝ)*H := by
  rw [combinedPetriCost_degree C P delta hs D₀ D₁ hDelta]
  constructor <;> intro h <;> linarith

/-- If the finite Petri divisor identity is geometrically supplied, the
remaining estimate visibly contains its interior hyperelliptic order. -/
theorem corrected_packet_upper_iff_interior (C P delta : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (D₀ D₁ interior H : ℝ)
    (hDelta : delta.degree = D₀+D₁)
    (hPetri : P.finiteSectionDegree s = interior+2*D₁) :
    C.degree ≤ 1008*(D₀+D₁)+441*H ↔
      interior-P.infiniteSectionLogNorm s+(petriDiscrepancy C P delta).degree/588 ≤
        2*D₀+(3/4:ℝ)*H := by
  rw [corrected_packet_upper_iff C P delta hs D₀ D₁ H hDelta]
  unfold combinedPetriCost
  rw [hPetri]
  constructor <;> intro h <;> linarith

/-- Exposing the universal constant changes the normalized comparison by
one quarter of its degree; an algebraic line isomorphism cannot erase it. -/
theorem corrected_packet_upper_iff_with_constant (C P delta U : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (D₀ D₁ interior H : ℝ)
    (hDelta : delta.degree = D₀+D₁)
    (hPetri : P.finiteSectionDegree s = interior+2*D₁) :
    C.degree ≤ 1008*(D₀+D₁)+441*H ↔
      interior-P.infiniteSectionLogNorm s+
        (petriDiscrepancyWithConstant C P delta U).degree/588+(1/4:ℝ)*U.degree ≤
        2*D₀+(3/4:ℝ)*H := by
  rw [corrected_packet_upper_iff_interior C P delta hs D₀ D₁ interior H hDelta hPetri,
    petriDiscrepancy_constant_ledger C P delta U]
  constructor <;> intro h <;> linarith

/-- The complete RR identity gives the BMY equivalence at the integral scale.
The upper estimate on the actual line is still a theorem to be proved. -/
theorem integral_height_iff (C : MetrizedFractionalLine K) (W D H : ℝ)
    (hRR : C.degree = 441*W-315*D) :
    W ≤ 3*D+H ↔ C.degree ≤ 1008*D+441*H := by
  rw [hRR]
  constructor <;> intro h <;> linarith

/-- A common-section upper estimate is enough for the height target once
RR and the actual discriminant degree are supplied. No torsion lower wall is
needed as an additional premise because the complete correction is included. -/
theorem combined_section_height_consumer (C P delta : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (W D₀ D₁ H : ℝ)
    (hDelta : delta.degree = D₀+D₁)
    (hRR : C.degree = 441*W-315*(D₀+D₁))
    (hCost : combinedPetriCost C P delta s D₁ ≤ 2*D₀+(3/4:ℝ)*H) :
    W ≤ 3*(D₀+D₁)+H := by
  apply (integral_height_iff C W (D₀+D₁) H hRR).mpr
  exact (corrected_packet_upper_iff C P delta hs D₀ D₁ H hDelta).mpr hCost

/-- The same estimate in local archimedean frames keeps their common-section
transition cost, as well as the finite contribution of that common section. -/
theorem combinedPetriCost_local_frames (C P delta : MetrizedFractionalLine K)
    {s : K} (hs : s ≠ 0) (frames : InfinitePlace K → K)
    (hframes : ∀ w, frames w ≠ 0) (D₁ : ℝ) :
    combinedPetriCost C P delta s D₁ =
      P.finiteSectionDegree s-2*D₁-
        PrymAdelicPacket.framedLogNorm P frames-
        PrymAdelicPacket.frameTransition s frames+
        (petriDiscrepancy C P delta).degree/588 := by
  unfold combinedPetriCost
  rw [PrymAdelicPacket.common_section_log_norm P hs frames hframes]
  ring

end ArithCoh.Parshin.PrymCorrelatedPacket
