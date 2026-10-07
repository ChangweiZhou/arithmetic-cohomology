module
public import RequestProject.Parshin.PrymUniversal.MatrixImage
public import RequestProject.Parshin.PrymUniversal.CRT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R] {N : ℕ}

def branchForm (a : Fin N → R) (S : Finset (Fin N)) : R[X] :=
  ∏ i∈S, (X-C (a i))

theorem branchForm_degree (a : Fin N → R) (S : Finset (Fin N)) :
    (branchForm a S).degree≤S.card := by
  calc (branchForm a S).degree ≤ ∑ i∈S, (X-C (a i) : R[X]).degree := degree_prod_le S (fun i => (X-C (a i) : R[X]))
    _ ≤ ∑ _i∈S, (1 : WithBot ℕ) :=
      Finset.sum_le_sum (fun i _ => degree_X_sub_C_le (a i))
    _ = ↑S.card := by simp only [Finset.sum_const]; exact nsmul_one_degree _

/-- Every larger even-block polynomial factors through one of the pair
quadratics with the required degree bound. -/
theorem branch_product_mem_raw (a : Fin N → R) (n : ℕ) (S : Finset (Fin N))
    (hS : 2≤S.card) (k : ℕ) (hk : k+S.card≤n+2) :
    branchForm a S*X^k∈rawEven a n := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
  have hj' : j∈S.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  have h1 := Finset.mul_prod_erase S (fun l => (X-C (a l) : R[X])) hi
  have h2 := Finset.mul_prod_erase (S.erase i) (fun l => (X-C (a l) : R[X])) hj'
  let T := (S.erase i).erase j
  have he : branchForm a S=q (a i) (a j)*branchForm a T := by
    calc branchForm a S = (X-C (a i))*∏ l∈S.erase i, (X-C (a l)) := h1.symm
      _ = (X-C (a i))*((X-C (a j))*∏ l∈T, (X-C (a l))) := by rw [h2]
      _ = _ := by simp only [q,branchForm]; ring
  have ht : T.card=S.card-2 := by
    simp only [T,Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]; omega
  have hd : branchForm a T*X^k∈degreeLT R (n+1) := by
    apply mem_degreeLT.mpr
    calc (branchForm a T*X^k).degree ≤ (branchForm a T).degree+(X^k).degree := degree_mul_le _ _
      _ ≤ ↑T.card+↑k := add_le_add (branchForm_degree a T) (degree_X_pow_le k)
      _ < ↑(n+1) := by norm_cast; rw [ht]; omega
  rw [he,mul_assoc]
  exact raw_multiples_le a n i j hij (mul_mem_multiples _ _ n hd)

abbrev FullEvenIndex (N n : ℕ) :=
  {z : Finset (Fin N) × Fin (n+1) // 2≤z.1.card ∧ 2∣z.1.card ∧ z.2.val+z.1.card≤n+2}

def fullEven (a : Fin N → R) (n : ℕ) : Submodule R R[X] :=
  Submodule.span R (Set.range (fun z : FullEvenIndex N n => branchForm a z.val.1*X^z.val.2.val))

/-- The redundant even-subset packet has exactly the pair-generated
image, in arbitrary genus and over arbitrary commutative rings. -/
theorem full_even_compression (a : Fin N → R) (n : ℕ) : fullEven a n=rawEven a n := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact branch_product_mem_raw a n z.val.1 z.property.1 z.val.2 z.property.2.2
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    let S : Finset (Fin N) := {z.1.val.1,z.1.val.2}
    have hs : S.card=2 := by simp [S,ne_of_lt z.1.property]
    let w : FullEvenIndex N n := ⟨(S,z.2),by simp only [hs]; exact ⟨by omega,by norm_num,by omega⟩⟩
    have he : branchForm a S=q (a z.1.val.1) (a z.1.val.2) := by
      simp [branchForm,S,q,ne_of_lt z.1.property]
    have hm : branchForm a S*X^z.2.val∈fullEven a n := Submodule.subset_span ⟨w,rfl⟩
    rwa [he] at hm

def fullEvenFinMatrix (a : Fin N → R) (n : ℕ) :
    Matrix (Fin (n+3)) (Fin (Fintype.card (FullEvenIndex N n))) R :=
  fun i j => (branchForm a ((Fintype.equivFin (FullEvenIndex N n)).symm j).val.1*
    X^((Fintype.equivFin (FullEvenIndex N n)).symm j).val.2.val).coeff i.val

/-- Full mixed minors are preserved, not just the displayed triangle
minors. The proof compares the two actual coefficient images. -/
theorem full_even_minor_ideal (a : Fin N → R) (n : ℕ) :
    Envelope.minorIdeal (fullEvenFinMatrix a n)=Envelope.minorIdeal (rawFinMatrix a n) := by
  apply same_image_same_minors
  change LinearMap.range (Matrix.mulVecLin (fun i j =>
      (branchForm a ((Fintype.equivFin (FullEvenIndex N n)).symm j).val.1*
        X^((Fintype.equivFin (FullEvenIndex N n)).symm j).val.2.val).coeff i.val :
          Matrix (Fin (n+3)) _ R))=LinearMap.range (Matrix.mulVecLin
    (fun i j => (q (a ((Fintype.equivFin (RawIndex N n)).symm j).1.val.1)
      (a ((Fintype.equivFin (RawIndex N n)).symm j).1.val.2)*
        X^((Fintype.equivFin (RawIndex N n)).symm j).2.val).coeff i.val :
          Matrix (Fin (n+3)) _ R))
  rw [coefficient_matrix_image,coefficient_matrix_image]
  have hfull := span_reindex (Fintype.equivFin (FullEvenIndex N n)).symm
    (fun z : FullEvenIndex N n => branchForm a z.val.1*X^z.val.2.val)
  have hraw := span_reindex (Fintype.equivFin (RawIndex N n)).symm
    (fun z : RawIndex N n => q (a z.1.val.1) (a z.1.val.2)*X^z.2.val)
  simp only [Function.comp_def] at hfull hraw
  rw [hfull,hraw]
  change (fullEven a n).map (toFn (n+3))=(rawEven a n).map (toFn (n+3))
  rw [full_even_compression]

theorem full_even_raw_bound [IsDomain R] [IsDiscreteValuationRing R]
    (a : Fin N → R) (n : ℕ) (hN : 3≤N) :
    (N : ℕ∞)*(N-1 : ℕ)*PrymMixed.idealOrder (Envelope.minorIdeal (fullEvenFinMatrix a n)) ≤
      3*IsDiscreteValuationRing.addVal R (branchDiscriminant a) := by
  rw [full_even_minor_ideal]
  exact raw_bound a n hN

/-- Odd coordinates supplied by a quartet leave precisely the constructed
raw even cokernel. The map is the unsaturated integral quotient map. -/
def fullRawFunctional (a : Fin N → R) (n k : ℕ) (r s : Fin N) :
    (degreeLT R (n+3) × (Fin k → R)) →ₗ[R]
      (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (crtFunctional a n r s).comp (LinearMap.fst R _ _)

theorem fullRaw_kernel (a : Fin N → R) (n k : ℕ) (hn : 1≤n)
    (r s : Fin N) (hrs : r≠s) (hab : IsUnit (a s-a r)) :
    LinearMap.ker (fullRawFunctional a n k r s)=
      (rawSubmodule a n).prod (⊤ : Submodule R (Fin k → R)) := by
  ext p
  simp only [LinearMap.mem_ker,fullRawFunctional,LinearMap.comp_apply,LinearMap.fst_apply,
    Submodule.mem_prod,Submodule.mem_top,and_true]
  rw [raw_submodule_kernel a n hn r s hrs hab]
  rfl

def fullRawCokernelEquiv (a : Fin N → R) (n k : ℕ) (hn : 1≤n)
    (r s : Fin N) (hrs : r≠s) (hab : IsUnit (a s-a r)) :
    ((degreeLT R (n+3) × (Fin k → R)) ⧸
      (rawSubmodule a n).prod (⊤ : Submodule R (Fin k → R))) ≃ₗ[R]
        (R ⧸ evaluationIdeal a (a r)) × (R ⧸ evaluationIdeal a (a s)) :=
  (Submodule.quotEquivOfEq _ _ (fullRaw_kernel a n k hn r s hrs hab).symm).trans
    ((fullRawFunctional a n k r s).quotKerEquivOfSurjective (by
      intro y
      obtain ⟨x,hx⟩ := crt_surjective a n r s hab y
      exact ⟨(x,0),hx⟩))
end ArithCoh.Parshin.PrymUniversal
