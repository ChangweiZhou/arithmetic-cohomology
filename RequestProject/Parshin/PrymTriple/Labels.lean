module
public import RequestProject.Parshin.PrymTriple.Census
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
attribute [local instance 2000] Finset.decidableDforallFinset
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary

def censusSignature (C : Label) (z : Label × Label) : ℕ × ℕ × ℕ :=
  (2*internalEdges C z,hodgeChanges C z,grade C z)
def censusRow : Fin 4 → ℕ × ℕ × ℕ := ![(2,0,0),(0,1,1),(4,0,2),(0,2,4)]
def censusPart (C : Label) (i : Fin 4) : Finset (Label × Label) :=
  goodLabels.filter (fun z => censusSignature C z=censusRow i)

theorem censusRow_injective : Function.Injective censusRow := by decide

theorem census_parts_disjoint (C : Label) (i j : Fin 4) (hij : i≠j) :
    Disjoint (censusPart C i) (censusPart C j) := by
  apply Finset.disjoint_left.mpr
  intro z hi hj
  have he := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
  exact hij (censusRow_injective he)

theorem census_part_card (C : Label) (hC : C∈triples) (i : Fin 4) :
    (censusPart C i).card=(![180,240,120,20] : Fin 4 → ℕ) i := by
  have hc := census C hC
  fin_cases i
  · simpa [censusPart,censusSignature,censusRow] using hc.1
  · simpa [censusPart,censusSignature,censusRow] using hc.2.1
  · simpa [censusPart,censusSignature,censusRow] using hc.2.2.1
  · simpa [censusPart,censusSignature,censusRow] using hc.2.2.2


theorem census_cover (C : Label) (hC : C∈triples) :
    Finset.univ.biUnion (censusPart C)=goodLabels := by
  have hs : Finset.univ.biUnion (censusPart C)⊆goodLabels := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hi).1
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_biUnion (by intro i _ j _ hij; exact census_parts_disjoint C i j hij),
    good_pair_count]
  simp only [census_part_card C hC,Fin.sum_univ_succ]
  simp

theorem census_exhaustive : ∀ C∈triples, ∀ z∈goodLabels,
    (2*internalEdges C z,hodgeChanges C z,grade C z)=(2,0,0) ∨
    (2*internalEdges C z,hodgeChanges C z,grade C z)=(0,1,1) ∨
    (2*internalEdges C z,hodgeChanges C z,grade C z)=(4,0,2) ∨
    (2*internalEdges C z,hodgeChanges C z,grade C z)=(0,2,4) := by
  intro C hC z hz
  rw [←census_cover C hC] at hz
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
  have he := (Finset.mem_filter.mp hi).2
  fin_cases i
  · exact Or.inl (by simpa [censusSignature,censusRow] using he)
  · exact Or.inr (Or.inl (by simpa [censusSignature,censusRow] using he))
  · exact Or.inr (Or.inr (Or.inl (by simpa [censusSignature,censusRow] using he)))
  · exact Or.inr (Or.inr (Or.inr (by simpa [censusSignature,censusRow] using he)))


theorem grade_nonnegative : ∀ C∈triples, ∀ z∈goodLabels,
    2≤2*internalEdges C z+3*hodgeChanges C z := by
  intro C hC z hz
  rcases census_exhaustive C hC z hz with he|he|he|he <;>
    have ha := congrArg Prod.fst he <;>
    have hb := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) he <;>
    simp only [Prod.fst,Prod.snd] at ha hb <;> omega

end ArithCoh.Parshin.PrymTriple
