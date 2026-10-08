import RequestProject.Parshin.Genus3MixedGraph.Network
import RequestProject.Parshin.PrymTripodGreen.FourierBasis

/-! Exact finite census of the stabilizer chain dimensions. CharacterBoundary
connects these labels to the explicit graph boundary; the census alone is not
a geometric Hodge/period realization. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

abbrev Label := Fin 4 × Fin 4 × Fin 2 × Fin 2
def aLabel (k : Label) : Fin 4 := k.1
def bLabel (k : Label) : Fin 4 := k.2.1
def tauLabel (k : Label) : Fin 2 := k.2.2.1
def sigmaLabel (k : Label) : Fin 2 := k.2.2.2

def aSurvives (k : Label) : Prop := aLabel k=0 ∧ tauLabel k=0
def bSurvives (k : Label) : Prop := bLabel k=0
def loopSurvives (k : Label) : Prop := tauLabel k=0

instance (k : Label) : Decidable (aSurvives k) := inferInstanceAs (Decidable (_ ∧ _))
instance (k : Label) : Decidable (bSurvives k) := inferInstanceAs (Decidable (_ = _))
instance (k : Label) : Decidable (loopSurvives k) := inferInstanceAs (Decidable (_ = _))

def edgeDimension (k : Label) : ℕ := 1 + if loopSurvives k then 1 else 0
def vertexDimension (k : Label) : ℕ :=
  (if aSurvives k then 1 else 0) + (if bSurvives k then 1 else 0)
def sectorEulerRank (k : Label) : ℤ :=
  (edgeDimension k : ℤ) - vertexDimension k + if k=0 then 1 else 0
def sectorRank (k : Label) : ℕ := (sectorEulerRank k).toNat

theorem label_card : Fintype.card Label = 64 := by decide
theorem sectorEulerRank_nonneg : ∀ k : Label, 0 ≤ sectorEulerRank k := by decide +kernel
theorem sectorRank_le_two : ∀ k : Label, sectorRank k ≤ 2 := by decide +kernel
theorem trivial_rank : sectorRank 0 = 1 := by decide

def rankCensus (r : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Label => k ≠ 0 ∧ sectorRank k=r).card

theorem rankCensus_zero : rankCensus 0 = 9 := by decide +kernel
theorem rankCensus_one : rankCensus 1 = 36 := by decide +kernel
theorem rankCensus_two : rankCensus 2 = 18 := by decide +kernel
theorem nontrivial_count : (Finset.univ.filter fun k : Label => k≠0).card = 63 := by decide

theorem nontrivial_rank_sum :
    (∑ k : Label, if k=0 then 0 else sectorRank k) = 72 := by decide +kernel
theorem all_rank_sum : (∑ k : Label, sectorRank k) = 73 := by decide +kernel

def ramifiedLabels : Finset Label := Finset.univ.filter fun k => tauLabel k≠0
theorem ramifiedLabels_card : ramifiedLabels.card=32 := by decide +kernel
theorem ramified_nontrivial (k : Label) (hk : k∈ramifiedLabels) : k≠0 := by
  obtain ⟨_,ht⟩ := Finset.mem_filter.mp hk
  intro he
  subst k
  exact ht rfl

/-- Half the total toric rank predicts the determinant Hodge log term only
after actual equivariant period/Gram and stable-frame realization. -/
theorem hodge_log_coefficient : (36 : ℚ) = (72 : ℚ)/2 := by norm_num
theorem symSquare_log_coefficient : (108 : ℚ) = 3*(72 : ℚ)/2 := by norm_num

end ArithCoh.Parshin.Genus3MixedGraph
