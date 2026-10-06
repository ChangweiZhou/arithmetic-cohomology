module
public import RequestProject.Parshin.PrymDesign.Enumeration
public import RequestProject.Parshin.PrymPair.Choices
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymDesign
open PrymPair PrymBoundary

/-- Seven points form one cluster; label seven remains separate. -/
def sevenClusterWeight (e : Edge) : ℕ := if (7 : Fin 8) ∈ e then 0 else 1

theorem endpoint_degree_bound : ∀ v : Fin 8,
    (Finset.univ.filter (fun k : Fin 7 => v=leftEnd k ∨ v=rightEnd k)).card ≤ 4 := by decide

theorem raw_degree_bound (l : Fin 8 ≃ Fin 8) (v : Fin 8) :
    ((rawSupport l).filter (fun e => v ∈ e)).card ≤ 4 := by
  have he : (rawSupport l).filter (fun e => v ∈ e) =
      (Finset.univ.filter (fun k : Fin 7 => l.symm v=leftEnd k ∨ l.symm v=rightEnd k)).image (rawEdge l) := by
    ext e
    simp only [rawSupport,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,
      rawEdge]
    constructor
    · rintro ⟨⟨k,rfl⟩,hv⟩
      refine ⟨k,?_,rfl⟩
      have hvo : v=l (leftEnd k) ∨ v=l (rightEnd k) := by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hv
      rcases hvo with hv | hv
      · exact Or.inl (by rw [hv]; simp)
      · exact Or.inr (by rw [hv]; simp)
    · rintro ⟨k,hk,rfl⟩
      refine ⟨⟨k,rfl⟩,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases hk with hk | hk
      · exact Or.inl (by simpa using congrArg l hk)
      · exact Or.inr (by simpa using congrArg l hk)
  rw [he,Finset.card_image_of_injective _ (rawEdge_injective l)]
  exact endpoint_degree_bound (l.symm v)

theorem every_bistar_meets_cluster (z : Label × Label) (hz : z ∈ goodLabels) :
    3 ≤ ∑ e ∈ pairSupport z.1 z.2, sevenClusterWeight e := by
  have hd := raw_degree_bound (frames z) 7
  rw [frames_support z hz] at hd
  have hc := Finset.card_filter_add_card_filter_not (s := pairSupport z.1 z.2)
    (p := fun e => (7 : Fin 8) ∈ e)
  rw [support_size z hz] at hc
  have he : (∑ e ∈ pairSupport z.1 z.2, sevenClusterWeight e) =
      ((pairSupport z.1 z.2).filter (fun e => (7 : Fin 8) ∉ e)).card := by
    have hh := Finset.sum_filter (s := pairSupport z.1 z.2)
      (fun e => (7 : Fin 8) ∉ e) (fun _ => (1 : ℕ))
    simpa [sevenClusterWeight] using hh.symm
  rw [he]
  omega

theorem cluster_minimum_attained :
    ({0,7},{0,1,2,3}) ∈ goodLabels ∧
      (∑ e ∈ pairSupport {0,7} {0,1,2,3}, sevenClusterWeight e)=3 := by
  constructor
  · simp [goodLabels,twoLabels,fourLabels,Finset.mem_powersetCard]
  · decide

/-- Columns q(0,1), q(7,1), q(0,7), x*q(0,1), x²*q(0,1), y.
They are from three two-point blocks and one four-partition block. -/
def mixedMinor {R : Type*} [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  !![0,7,0,0,0,0; -1,-8,-7,0,0,0; 1,1,1,-1,0,0;
     0,0,0,1,-1,0; 0,0,0,0,1,0; 0,0,0,0,0,1]

/-- The witness columns really occur in the previously formalized Prym
block matrices. Its last column is the universal four-partition y column. -/
theorem mixed_columns {R : Type*} [CommRing R] (F G : Fin 5 → R) (i : Fin 6) :
    mixedMinor i 0=twoTwoMatrix (0:R) 1 0 1 i 0 ∧
    mixedMinor i 1=twoTwoMatrix (7:R) 1 7 1 i 0 ∧
    mixedMinor i 2=twoTwoMatrix (0:R) 7 0 7 i 0 ∧
    mixedMinor i 3=twoTwoMatrix (0:R) 1 0 1 i 1 ∧
    mixedMinor i 4=twoTwoMatrix (0:R) 1 0 1 i 2 ∧
    mixedMinor i 5=jointMatrix (0:R) 1 F G i 5 := by
  fin_cases i <;> simp [mixedMinor,twoTwoMatrix,jointMatrix] <;> norm_num

theorem mixed_integer_determinant : (mixedMinor (R := ℤ)).det= -42 := by decide

theorem mixed_determinant {R : Type*} [CommRing R] : (mixedMinor (R := R)).det= -42 := by
  have he : (Int.castRingHom R).mapMatrix (mixedMinor (R := ℤ))=mixedMinor (R := R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedMinor]
  rw [← he, ← RingHom.map_det, mixed_integer_determinant]
  simp
end ArithCoh.Parshin.PrymDesign
