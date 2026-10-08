import RequestProject.Parshin.Genus3MixedGraph.Ledger
import RequestProject.Parshin.PrymCommonCover.Analytic

/-! Consumers of actual normalized period Gram limits and continuous
Arakelov remainders. These inputs are not constructed for a curve family
here. In particular subtracting intrinsic and sector profiles does not
construct a metrized determinant isomorphism. -/
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators ComplexOrder
namespace ArithCoh.Parshin.Genus3MixedGraph
open PrymArakelovSeparating PrymSeparatingRR PrymOneNodeBosonization PrymCommonCover

section Profiles
variable {X : Type*} {l : Filter X} {L : X → ℝ}

theorem raw_cost_profile (x y : ℝ) {target : X → ℝ} {roots : Fin 63 → X → ℝ}
    (hT : LogExpansion l L target ((35*x+204*y)/108) 0)
    (hR : LogExpansion l L (fun z => ∑ i, roots i z) ((29*x+168*y)/12) 0) :
    LogExpansion l L (fun z => nodeRawCost (target z) (fun i => roots i z))
      (rawCoefficient x y) 0 := by
  have h:=logExpansion_add (logExpansion_smul hT (-1)) (logExpansion_smul hR (2/21))
  convert h using 1 <;> dsimp [nodeRawCost,rawCoefficient] <;> ring

theorem vertical_corrected_profile (x y : ℝ) {target : X → ℝ}
    {roots vertical : Fin 63 → X → ℝ}
    (hT : LogExpansion l L target ((35*x+204*y)/108) 0)
    (hR : LogExpansion l L (fun z => ∑ i, roots i z) ((29*x+168*y)/12) 0)
    (hV : LogExpansion l L (fun z => ∑ i, vertical i z) (-8*x) 0) :
    LogExpansion l L (fun z => nodeRawCost (target z) (fun i => roots i z) -
      (1/21)*∑ i, vertical i z) (correctedCoefficient x y) 0 := by
  have h:=logExpansion_sub (raw_cost_profile x y hT hR) (logExpansion_smul hV (1/21))
  convert h using 1 <;> dsimp [correctedCoefficient,rawCoefficient] <;> ring

theorem sector_sum_profile (x y : ℝ) {base : X → ℝ} {roots : Fin 63 → X → ℝ}
    (hB : LogExpansion l L base (baseCoefficient x y) 0)
    (hR : LogExpansion l L (fun z => ∑ i, roots i z) ((29*x+168*y)/12) 0) :
    LogExpansion l L (fun z => base z+∑ i, roots i z) (sectorCoefficient x y) 0 := by
  have h:=logExpansion_add hB hR
  convert h using 1 <;> dsimp [baseCoefficient,sectorCoefficient] <;> ring

/-- Both determinant norms must already be separately realized. This
subtraction is an asymptotic anomaly, not an intrinsic/sector isometry. -/
theorem candidate_anomaly_profile {x y : ℝ} (hx : 0<x) (hy : 0<y) (p : Vertex)
    {intrinsic sectors : X → ℝ}
    (hI : LogExpansion l L intrinsic (64*baseCoefficient x y+defect x y p/12) 0)
    (hS : LogExpansion l L sectors (sectorCoefficient x y) 0) :
    LogExpansion l L (fun z => intrinsic z-sectors z) (anomalyClosed x y) 0 := by
  have h:=logExpansion_sub hI hS
  rw [anomaly_exact hx hy p,anomaly_closed hx hy p] at h
  simpa only [sub_zero] using h

/-- Mixed extension of the existing intrinsic Arakelov consumer: genus 3,
73-cycle genus-129 cover, actual positive normalized Gram limits. -/
theorem intrinsic_cover_profiles {x y : ℝ} (hx : 0<x) (hy : 0<y) (p : Vertex)
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 2 1) (PC : X → PeriodMatrix 56 73)
    (PB₀ : PeriodMatrix 2 1) (PC₀ : PeriodMatrix 56 73)
    (hPB : Tendsto (fun z => normalizedPeriodGram 2 1 (L z) (PB z)) l (𝓝 PB₀))
    (hPC : Tendsto (fun z => normalizedPeriodGram 56 73 (L z) (PC z)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l:=l) L 2 1 PB (baseDelta x y) (baseEpsilon x y 0))
    (C : IntrinsicArakelovInputs (l:=l) L 56 73 PC (delta x y) (epsilon x y p)) :
    LogExpansion l L B.quillen (baseCoefficient x y) 0 ∧
    LogExpansion l L C.quillen (64*baseCoefficient x y+defect x y p/12) 0 ∧
    LogExpansion l L (fun z => C.delta z-64*B.delta z) (defect x y p) (-54) ∧
    LogExpansion l L (fun z => C.quillen z-64*B.quillen z) (defect x y p/12) 0 := by
  have hBase : (baseDelta x y+baseEpsilon x y 0)/12=baseCoefficient x y := by
    rw [baseDelta_value,baseEpsilon_value hx hy 0]
    unfold baseCoefficient
    ring
  have hCover : (delta x y+epsilon x y p)/12=
      64*baseCoefficient x y+defect x y p/12 := by
    unfold defect
    rw [←hBase]
    ring
  have hb:=B.quillen_profile hL PB₀ hPB hB
  have hc:=C.quillen_profile hL PC₀ hPC hC
  rw [hBase] at hb
  rw [hCover] at hc
  refine ⟨hb,hc,?_,?_⟩
  · have h:=delta_cover_defect_profile 64 (B.delta_profile hL PB₀ hPB hB)
      (C.delta_profile hL PC₀ hPC hC)
    convert h using 1 <;> dsimp [defect] <;> ring
  · have h:=logExpansion_sub hc (logExpansion_smul hb 64)
    convert h using 1 <;> ring

end Profiles
end ArithCoh.Parshin.Genus3MixedGraph
