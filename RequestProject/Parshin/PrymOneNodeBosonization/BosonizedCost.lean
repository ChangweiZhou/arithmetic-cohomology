import RequestProject.Parshin.PrymTorsionBudget.Bosonization
import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Parshin.PrymSeparatingRR.Expansion
import RequestProject.Parshin.PrymOneNodeComparison.LocalCost

/-! Bosonization for actual metric-shifted fractional determinant lines.
The positive partitions are the supplied geometric partitions; they are not
defined by the desired asymptotic. Dolbeault operators and the integrated
bosonization theorem remain explicit foundations. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Filter Topology
namespace ArithCoh.Parshin.PrymOneNodeBosonization
open MetrizedFractionalLine PrymAdelicPacket PrymTorsionBudget
open PrymArakelovSeparating PrymSeparatingRR
variable {K : Type*} [Field K] [NumberField K]

/-- Unsquared local negative log norm of the full symmetric packet. -/
def packetCost (F : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K)
    (w : InfinitePlace K) : ℝ := -(symmetricPacket F roots).logMetric w/63

theorem packetCost_formula (F : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K) :
    packetCost F roots w = -F.logMetric w+(2/21:ℝ)*∑ i, (roots i).logMetric w-Real.log 2 := by
  simp only [packetCost, symmetricPacket, metricShift, fractionalPacket,
    tensor, finiteTensor, Fintype.card_fin,
    PrymOneNodeComparison.tensorPower_logMetric, dual, Nat.cast_ofNat]
  simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Geometric Quillen convention lambda=det H0 tensor(det H1)^dual:
log norm Q = log norm L2 - half log spectral determinant. -/
theorem spectral_packet_cost (F : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K)
    (logT₂ : ℝ) (logT : Fin 63 → ℝ) :
    packetCost (metricShift F (fun _ => -logT₂/2))
      (fun i => metricShift (roots i) (fun _ => -logT i/2)) w =
    packetCost F roots w-spectralCombination logT₂ logT := by
  simp only [packetCost_formula, metricShift, spectralCombination]
  simp_rw [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- The scalar delta coefficient is known; the *actual* normalized partition
ratio is retained. Neither its lower bound nor its slope is assumed here. -/
theorem bosonized_packet_cost (F : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K)
    (logT₂ b₄ b₈ D P Z₂ cδ delta : ℝ) (logT Z : Fin 63 → ℝ)
    (hZ₂ : 0<Z₂) (hZ : ∀ i, 0<Z i)
    (hT₂ : logT₂=b₈-D/2+P/2+Real.log Z₂)
    (hT : ∀ i, logT i=b₄-D/2+P/2+Real.log (Z i))
    (hδ : delta=cδ-6*D) :
    packetCost (metricShift F (fun _ => -logT₂/2))
      (fun i => metricShift (roots i) (fun _ => -logT i/2)) w =
    packetCost F roots w-((6*b₄-b₈)/2-(5/24)*cδ)-(5/24)*delta-
      Real.log (normalizedPartitionRatio P Z₂ Z)/2 := by
  have hb := spectral_bosonization logT₂ b₄ b₈ D P Z₂ logT Z hZ₂ hZ hT₂ hT
  have hd := spectral_delta_converter _ b₄ b₈ D cδ delta _ hb hδ
  rw [spectral_packet_cost, hd]
  ring

/-- Derives the partition asymptotic from actual packet metrics and
individual bosonization identities, rather than inserting a desired
partition estimate. The target L2 profile is still a separate analytic input.
The root sum0,15 follows from the one-node Hodge/source census upstream. -/
theorem partition_from_packet_profiles {X : Type*} {l : Filter X} {L : X → ℝ}
    (F : X → MetrizedFractionalLine K) (roots : X → Fin 63 → MetrizedFractionalLine K)
    (w : InfinitePlace K) (logT₂ D P Z₂ delta : X → ℝ)
    (logT Z : X → Fin 63 → ℝ) (b₄ b₈ cδ α β : ℝ)
    (hZ₂ : ∀ᶠ x in l, 0<Z₂ x) (hZ : ∀ᶠ x in l, ∀ i, 0<Z x i)
    (hT₂ : ∀ᶠ x in l, logT₂ x=b₈-D x/2+P x/2+Real.log (Z₂ x))
    (hT : ∀ᶠ x in l, ∀ i, logT x i=b₄-D x/2+P x/2+Real.log (Z x i))
    (hcδ : ∀ᶠ x in l, delta x=cδ-6*D x)
    (hδ : LogExpansion l L delta (11/9) (-6))
    (hF : LogExpansion l L (fun x => (F x).logMetric w) α β)
    (hRoots : LogExpansion l L (fun x => ∑ i, (roots x i).logMetric w) 0 15)
    (hQ : LogExpansion l L (fun x => packetCost
      (metricShift (F x) (fun _ => -logT₂ x/2))
      (fun i => metricShift (roots x i) (fun _ => -logT x i/2)) w) (-71/756) 0) :
    LogExpansion l L (fun x => Real.log (normalizedPartitionRatio (P x) (Z₂ x) (Z x)))
      (-9/28-2*α) (75/14-2*β) := by
  have hH := logExpansion_sub
    (logExpansion_sub (logExpansion_smul hF (-1)) (logExpansion_smul hRoots (-2/21)))
    (expansion_const l L (Real.log 2))
  have hH' : LogExpansion l L (fun x => packetCost (F x) (roots x) w)
      (-α) (10/7-β) := by
    convert hH using 1
    · funext x; rw [packetCost_formula]; ring
    · ring
    · ring
  have hs := logExpansion_smul
    (logExpansion_sub
      (logExpansion_sub
        (logExpansion_sub hH' hQ)
        (expansion_const l L ((6*b₄-b₈)/2-(5/24)*cδ)))
      (logExpansion_smul hδ (5/24))) 2
  have he : (fun x => 2*(packetCost (F x) (roots x) w-
      packetCost (metricShift (F x) (fun _ => -logT₂ x/2))
        (fun i => metricShift (roots x i) (fun _ => -logT x i/2)) w-
      ((6*b₄-b₈)/2-(5/24)*cδ)-(5/24)*delta x)) =ᶠ[l]
      (fun x => Real.log (normalizedPartitionRatio (P x) (Z₂ x) (Z x))) := by
    filter_upwards [hZ₂,hZ,hT₂,hT,hcδ] with x hz₂ hz ht₂ ht hd
    have hb := bosonized_packet_cost (F x) (roots x) w (logT₂ x) b₄ b₈ (D x)
      (P x) (Z₂ x) cδ (delta x) (logT x) (Z x) hz₂ hz ht₂ ht hd
    linarith
  have hh := expansion_congr hs he
  convert hh using 1 <;> ring
/-- Faltings conversion changes the target and every root by the same
ordinary log norm. The packet weight 1-6 retains this scalar anomaly. -/
theorem common_shift_packet_cost (F : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K) (gamma : ℝ) :
    packetCost (metricShift F (fun _ => -gamma))
      (fun i => metricShift (roots i) (fun _ => -gamma)) w =
      packetCost F roots w-5*gamma := by
  simp only [packetCost_formula, metricShift, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- These are two descriptions of the SAME comparison. Matching the actual
place metrics implies equality, not a second additive analytic saving. -/
theorem spectral_faltings_no_double_count
    (H F : MetrizedFractionalLine K)
    (hRoots fRoots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K)
    (logT₂ gamma : ℝ) (logT : Fin 63 → ℝ)
    (h₂ : (metricShift H (fun _ => -logT₂/2)).logMetric w =
      (metricShift F (fun _ => -gamma)).logMetric w)
    (hη : ∀ i, (metricShift (hRoots i) (fun _ => -logT i/2)).logMetric w =
      (metricShift (fRoots i) (fun _ => -gamma)).logMetric w) :
    spectralCombination logT₂ logT = packetCost H hRoots w-packetCost F fRoots w+5*gamma := by
  have he : packetCost (metricShift H (fun _ => -logT₂/2))
      (fun i => metricShift (hRoots i) (fun _ => -logT i/2)) w =
      packetCost (metricShift F (fun _ => -gamma))
      (fun i => metricShift (fRoots i) (fun _ => -gamma)) w := by
    simp only [packetCost_formula, h₂, hη]
  rw [spectral_packet_cost, common_shift_packet_cost] at he
  linarith
end ArithCoh.Parshin.PrymOneNodeBosonization
