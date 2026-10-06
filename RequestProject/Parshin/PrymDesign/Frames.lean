module
public import RequestProject.Parshin.PrymDesign.Design
public import RequestProject.Parshin.PrymPair.Determinant
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary

/-- Ascending label orientation, with no division and valid over any ring. -/
def edgeDifference {R : Type*} [CommRing R] (a : Fin 8 → R) (e : Edge) : R :=
  ∑ i ∈ e, ∑ j ∈ e, if i < j then a i - a j else 0

def orientation {R : Type*} [CommRing R] (i j : Fin 8) : R :=
  if i < j then 1 else -1

theorem oriented_difference {R : Type*} [CommRing R] (a : Fin 8 → R)
    (i j : Fin 8) (hij : i ≠ j) :
    a i-a j = orientation i j * edgeDifference a {i,j} := by
  by_cases h : i < j
  · have hn : ¬ j < i := not_lt.mpr (le_of_lt h)
    simp [orientation, edgeDifference, hij, h, hn]
  · have hj : j < i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij)
    simp [orientation, edgeDifference, hij, h, hj]

def leftEnd : Fin 7 → Fin 8 := ![1,1,1,1,0,0,0]
def rightEnd : Fin 7 → Fin 8 := ![0,2,3,4,5,6,7]
def rawEdge (l : Fin 8 ≃ Fin 8) (k : Fin 7) : Edge := {l (leftEnd k), l (rightEnd k)}
def rawSupport (l : Fin 8 ≃ Fin 8) : Finset Edge := Finset.univ.image (rawEdge l)
def frameSign {R : Type*} [CommRing R] (l : Fin 8 ≃ Fin 8) : R :=
  ∏ k : Fin 7, orientation (l (leftEnd k)) (l (rightEnd k))

theorem endpoints_distinct (k : Fin 7) : leftEnd k ≠ rightEnd k := by
  fin_cases k <;> decide

theorem rawEdge_injective (l : Fin 8 ≃ Fin 8) : Function.Injective (rawEdge l) := by
  intro k m he
  have hh := (edge_equality _ _ _ _).mp he
  have h : (leftEnd k=leftEnd m ∧ rightEnd k=rightEnd m) ∨
      (leftEnd k=rightEnd m ∧ rightEnd k=leftEnd m) := by
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨l.injective h1,l.injective h2⟩
    · exact Or.inr ⟨l.injective h1,l.injective h2⟩
  fin_cases k <;> fin_cases m <;> simp_all [leftEnd,rightEnd]

theorem frame_determinant {R : Type*} [CommRing R] (a : Fin 8 → R)
    (l : Fin 8 ≃ Fin 8) :
    (branchMatrix (a ∘ l)).det = frameSign l * ∏ e ∈ rawSupport l, edgeDifference a e := by
  rw [seven_factor_determinant]
  have hp : branchDet (a ∘ l) =
      ∏ k : Fin 7, (a (l (leftEnd k))-a (l (rightEnd k))) := by
    simp [branchDet,leftEnd,rightEnd,Fin.prod_univ_succ]
    ring
  rw [hp]
  simp_rw [oriented_difference a _ _ (l.injective.ne (endpoints_distinct _))]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [rawSupport, Finset.prod_image]
  · rfl
  · intro k _ m _ he
    exact rawEdge_injective l he

theorem frameSign_isUnit {R : Type*} [CommRing R] (l : Fin 8 ≃ Fin 8) :
    IsUnit (frameSign (R := R) l) := by
  apply IsUnit.prod_iff.mpr
  intro k _
  unfold orientation
  split <;> simp

theorem product_sign {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R) (hf : ∀ i ∈ s, f i=1 ∨ f i= -1) :
    (∏ i ∈ s, f i)=1 ∨ (∏ i ∈ s, f i)= -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hh := hf i (Finset.mem_insert_self i s)
    have ht := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rcases hh with hh | hh <;> rcases ht with ht | ht <;> simp [hh,ht]

theorem frameSign_eq_one_or_neg_one {R : Type*} [CommRing R] (l : Fin 8 ≃ Fin 8) :
    frameSign (R := R) l=1 ∨ frameSign (R := R) l= -1 := by
  apply product_sign
  intro k _
  unfold orientation
  split <;> simp

/-- Product identity for actual six by six matrices in relabelled branch frames.
The sole family input identifies the seven-edge supports, not determinants. -/
theorem determinant_norm {R : Type*} [CommRing R] (a : Fin 8 → R)
    (l : Label × Label → (Fin 8 ≃ Fin 8))
    (hs : ∀ z ∈ goodLabels, rawSupport (l z)=pairSupport z.1 z.2) :
    (∏ z ∈ goodLabels, (branchMatrix (a ∘ l z)).det) =
      (∏ z ∈ goodLabels, frameSign (R := R) (l z)) *
        (discriminant (edgeDifference a))^70 := by
  calc
    _ = ∏ z ∈ goodLabels, frameSign (R := R) (l z) * monomial (edgeDifference a) z := by
      apply Finset.prod_congr rfl
      intro z hz
      rw [frame_determinant,hs z hz]
      rfl
    _ = _ := signed_norm _ _
end ArithCoh.Parshin.PrymDesign
