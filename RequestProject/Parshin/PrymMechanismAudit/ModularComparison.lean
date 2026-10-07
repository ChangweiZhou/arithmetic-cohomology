import RequestProject.Parshin.PrymAdelicPacket.SectionAssembly
import RequestProject.Parshin.PrymAdelicPacket.BoundaryClass
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArithCoh.Parshin.PrymMechanismAudit
open MetrizedFractionalLine
variable {K : Type*} [Field K] [NumberField K]

/-- Modular presentation of the corrected integral packet; no geometric modular
line or section is invented by these actual arithmetic tensor constructions. -/
def modularModel (χ delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (χ.tensorPower 294).tensor (delta.dual.tensorPower 756)

def petriModel (P delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (P.tensorPower 588).tensor (delta.dual.tensorPower 168)

def modularDiscrepancy (C χ delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  C.tensor (modularModel χ delta).dual

def petriDiscrepancy (C P delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  C.tensor (petriModel P delta).dual

/-- Measures the entire difference from the squared Petri/discriminant line,
including metric constants, lattices and normalization. -/
def mumfordDiscrepancy (χ P delta : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  χ.tensor ((P.tensorPower 2).tensor (delta.tensorPower 2)).dual

theorem modularModel_degree (χ delta : MetrizedFractionalLine K) :
    (modularModel χ delta).degree = 294*χ.degree-756*delta.degree := by
  simp only [modularModel, tensor_degree, tensorPower_degree, dual_degree, Nat.cast_ofNat]
  ring

theorem mumfordDiscrepancy_degree (χ P delta : MetrizedFractionalLine K) :
    (mumfordDiscrepancy χ P delta).degree = χ.degree-2*P.degree-2*delta.degree := by
  simp only [mumfordDiscrepancy, tensor_degree, tensorPower_degree, dual_degree, Nat.cast_ofNat]
  ring

/-- Weight matching does not remove the actual comparison degree. -/
theorem modular_petri_discrepancy (C χ P delta : MetrizedFractionalLine K) :
    (modularDiscrepancy C χ delta).degree = (petriDiscrepancy C P delta).degree-
      294*(mumfordDiscrepancy χ P delta).degree := by
  simp only [modularDiscrepancy, petriDiscrepancy, petriModel,
    tensor_degree, tensorPower_degree, dual_degree, Nat.cast_ofNat,
    modularModel_degree, mumfordDiscrepancy_degree]
  ring

/-- One nonzero global modular section with its supplied finite divisor data
reexpresses the same corrected estimate; the hyperelliptic interior term stays. -/
theorem modular_section_cost_iff (C χ delta : MetrizedFractionalLine K)
    {s : K} (hs : s≠0) (D₀ D₁ interior H : ℝ)
    (hDelta : delta.degree=D₀+D₁)
    (hχ : χ.finiteSectionDegree s=2*interior+2*D₀+6*D₁) :
    C.degree ≤ 1008*(D₀+D₁)+441*H ↔
      interior-(1/2)*χ.infiniteSectionLogNorm s+
      (modularDiscrepancy C χ delta).degree/588 ≤ 2*D₀+(3/4)*H := by
  have hc : C.degree = 294*χ.degree-756*delta.degree+
      (modularDiscrepancy C χ delta).degree := by
    rw [modularDiscrepancy, tensor_degree, dual_degree, modularModel_degree]; ring
  rw [χ.degree_eq_section hs, hχ, hDelta] at hc
  constructor <;> intro h <;> linarith

/-- Cleared integral boundary test. Only the smooth Hodge coefficient matches;
no integer cancellation or torsion-free class hypothesis is needed. -/
theorem raw_modular_one_node_mismatch {A : Type*} [AddCommGroup A]
    (target lambda delta χ : A) (q r : Fin 63 → A)
    (hq : ∀ i, (4:ℤ) • q i=(4:ℤ) • lambda-r i)
    (ht : target=(13:ℤ) • lambda-delta)
    (hr : (2:ℤ) • (∑ i, r i)=(32:ℤ) • delta)
    (hχ : χ=(18:ℤ) • lambda) :
    (4:ℤ) • ((2:ℤ) • PrymAdelicPacket.packetBoundaryClass target q-(49:ℤ) • χ) =
      -(312:ℤ) • delta := by
  have hp := PrymAdelicPacket.four_packet_boundary_class_one_node target lambda delta q r hq ht hr
  calc
    _ = (2:ℤ) • ((4:ℤ) • PrymAdelicPacket.packetBoundaryClass target q)-
        (196:ℤ) • χ := by abel
    _ = _ := by rw [hp, hχ]; abel

/-- Ordinary separating root classes give a second exact boundary mismatch. -/
theorem raw_modular_separating_mismatch {A : Type*} [AddCommGroup A]
    (target lambda delta χ : A) (q : Fin 63 → A)
    (hq : ∀ i, q i=lambda) (ht : target=(13:ℤ) • lambda-delta)
    (hχ : χ=(18:ℤ) • lambda) :
    (2:ℤ) • PrymAdelicPacket.packetBoundaryClass target q-(49:ℤ) • χ=
      -(126:ℤ) • delta := by
  unfold PrymAdelicPacket.packetBoundaryClass
  simp_rw [hq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [ht, hχ]
  rw [← natCast_zsmul]
  abel

/-- The modular corrected model agrees in class with the Petri corrected model
when the actual extending class comparison is supplied. -/
theorem corrected_modular_class {A : Type*} [AddCommGroup A] (χ P delta : A)
    (hχ : χ=(2:ℤ) • P+(2:ℤ) • delta) :
    (294:ℤ) • χ-(756:ℤ) • delta=(588:ℤ) • P-(168:ℤ) • delta := by
  rw [hχ]; abel

end ArithCoh.Parshin.PrymMechanismAudit
