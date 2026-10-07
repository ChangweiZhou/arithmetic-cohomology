module
public import RequestProject.Parshin.PrymTriple.Examples
public import RequestProject.Parshin.PrymTriple.EvenOdd
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

def fixedSelection : Fin 12 → PacketIndex :=
  ![firstSelection 0,firstSelection 1,firstSelection 2,firstSelection 3,firstSelection 4,firstSelection 5,
    repairSelection 0,repairSelection 1,repairSelection 2,repairSelection 3,repairSelection 4,repairSelection 5]
def fixedEvenSelection : Fin 5 → Fin 12 := ![0,2,6,7,8]
def fixedStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 12) R :=
  (stablePacket r b failureCluster).submatrix id fixedSelection

def fixedEvenFormula (r : R) (b : Fin 8 → R) : Matrix (Fin 5) (Fin 5) R :=
  !![b 0*b 1,0,b 2*b 5,0,0;
    -r^2*(b 0+b 1),0,-(r^2*b 2+b 5),r^2*b 2*b 5,0;
    r^2,b 0*b 1,1,-(r^2*b 2+b 5),r^2*b 2*b 5;
    0,-(b 0+b 1),0,1,-(r^2*b 2+b 5);
    0,1,0,0,1]

theorem fixed_even_formula (r : R) (b : Fin 8 → R) :
    evenMinor (fixedStable r b) fixedEvenSelection=fixedEvenFormula r b := by
  have h01 : hit failureCluster {0,1}=0 := by decide
  have h25 : hit failureCluster {2,5}=1 := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [evenMinor,fixedStable,fixedSelection,fixedEvenSelection,firstSelection,repairSelection,
      stablePacket,stableColumn,constantSupport,weight,pairWeight,fourWeight,h01,h25,failureCluster,
      fullPacket,fullColumn,qColumn,branches,fixedEvenFormula] <;> ring

theorem fixed_even_zero_determinant (b : Fin 8 → R) :
    (fixedEvenFormula 0 b).det=b 0*b 1*b 5*(b 0-b 5)*(b 1-b 5) := by
  simp [fixedEvenFormula,Matrix.det_succ_row_zero,Matrix.det_fin_one,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.predAbove]
  ring

theorem fixed_even_map {S : Type*} [CommRing S] (f : R →+* S) (r : R) (b : Fin 8 → R) :
    (fixedEvenFormula r b).map f=fixedEvenFormula (f r) (f ∘ b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fixedEvenFormula]

theorem fixed_weights : ∀ j, weight failureCluster (fixedSelection j)=
    ![2,1,0,0,2,1,0,0,0,0,2,1] j := by decide

theorem fixed_odd_row (r : R) (b : Fin 8 → R) (j : Fin 12) :
    fixedStable r b 5 j=if j=5 ∨ j=11 then r else 0 := by
  fin_cases j <;> simp [fixedStable,fixedSelection,firstSelection,repairSelection,
    stablePacket,stableColumn,fullPacket,fullColumn,qColumn,oddColumn,extended,
    weight,pairWeight,fourWeight,hit,failureCluster]

theorem fixed_odd_column (r : R) (b : Fin 8 → R) (i : Fin 6) :
    fixedStable r b i 5=if i=5 then r else 0 := by
  fin_cases i <;> simp [fixedStable,fixedSelection,firstSelection,
    stablePacket,stableColumn,constantSupport,fullPacket,fullColumn,oddColumn,
    weight,fourWeight,hit,failureCluster]

variable [IsLocalRing R]

theorem fixed_even_unit (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : IsUnit (evenMinor (fixedStable r b) fixedEvenSelection).det := by
  rw [fixed_even_formula]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have hr0 : IsLocalRing.residue R r=0 := by
    by_contra hn; exact hr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  rw [RingHom.map_det]
  change ((fixedEvenFormula r b).map (IsLocalRing.residue R)).det≠0
  rw [fixed_even_map,hr0,fixed_even_zero_determinant]
  have hu : IsUnit (b 0*b 1*b 5*(b 0-b 5)*(b 1-b 5)) :=
    ((((h.outside_unit 0 (by decide)).mul (h.outside_unit 1 (by decide))).mul
      (h.outside_unit 5 (by decide))).mul
      (h.outside_difference 0 5 (by decide) (by decide) (by decide))).mul
      (h.outside_difference 1 5 (by decide) (by decide) (by decide))
  simpa [map_mul,map_sub] using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu

/-- The cokernel follows from five computed unit pivots and the exact odd row. -/
def fixedCokernelEquiv (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) :
    ((Fin 6 → R) ⧸ LinearMap.range (fixedStable r b).mulVecLin) ≃ₗ[R] R ⧸ Ideal.span {r} :=
  evenOddCokernelEquiv _ fixedEvenSelection 5 r (fixed_even_unit r hr b h)
    (by intro j; fin_cases j <;> simp [fixed_odd_row,fixedEvenSelection])
    (fixed_odd_column r b)
    (by intro j; rw [fixed_odd_row]; split_ifs <;> simp)

theorem fixed_fitting (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Envelope.minorIdeal (fixedStable r b)=Ideal.span {r} :=
  even_odd_fitting _ fixedEvenSelection 5 r (fixed_even_unit r hr b h)
    (by intro j; fin_cases j <;> simp [fixed_odd_row,fixedEvenSelection])
    (fixed_odd_column r b)
    (by intro j; rw [fixed_odd_row]; split_ifs <;> simp)

theorem fixed_length [IsDomain R] [IsDiscreteValuationRing R] (r : R)
    (hr0 : r≠0) (hr : ¬IsUnit r) (b : Fin 8 → R) (h : Separated b failureCluster) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (fixedStable r b).mulVecLin)=addVal R r := by
  rw [(fixedCokernelEquiv r hr b h).length_eq,quotient_length r hr0]

def repairedSelection : Fin 13 → PacketIndex :=
  ![firstSelection 0,firstSelection 1,firstSelection 2,firstSelection 3,firstSelection 4,firstSelection 5,
    repairSelection 0,repairSelection 1,repairSelection 2,repairSelection 3,repairSelection 4,repairSelection 5,
    .inr (⟨{0,2,5,6},by decide⟩,2)]
def repairedStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 13) R :=
  (stablePacket r b failureCluster).submatrix id repairedSelection
def repairedEvenSelection : Fin 5 → Fin 13 := ![0,2,6,7,8]

theorem repaired_even (r : R) (b : Fin 8 → R) :
    evenMinor (repairedStable r b) repairedEvenSelection=evenMinor (fixedStable r b) fixedEvenSelection := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem repaired_even_odd_zero (r : R) (b : Fin 8 → R) (j : Fin 5) :
    repairedStable r b 5 (repairedEvenSelection j)=0 := by
  have he : repairedStable r b 5 (repairedEvenSelection j)=fixedStable r b 5 (fixedEvenSelection j) := by
    fin_cases j <;> rfl
  rw [he]
  fin_cases j <;> simp [fixedEvenSelection,fixed_odd_row]

theorem repaired_odd_column (r : R) (b : Fin 8 → R) (i : Fin 6) :
    repairedStable r b i 12=if i=5 then 1 else 0 := by
  fin_cases i <;> simp [repairedStable,repairedSelection,stablePacket,stableColumn,
    constantSupport,fullPacket,fullColumn,oddColumn,weight,fourWeight,hit,failureCluster]

theorem repaired_surjective (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Function.Surjective (repairedStable r b).mulVec := by
  intro y
  have hs : IsUnit (evenMinor (repairedStable r b) repairedEvenSelection).det := by
    rw [repaired_even]; exact fixed_even_unit r hr b h
  have hy := (even_odd_image (repairedStable r b) repairedEvenSelection 12 1 hs
    (repaired_even_odd_zero r b) (repaired_odd_column r b) (fun _ => one_dvd _) y).mpr (one_dvd _)
  exact hy

def fixedRaw (a : Fin 8 → R) : Matrix (Fin 6) (Fin 12) R :=
  (fullPacket a).submatrix id fixedSelection
def fixedRawSelection : Fin 6 → Fin 12 := ![0,1,2,6,7,5]

theorem fixed_raw_coprime (a : Fin 8 → R) :
    (fixedRaw a).submatrix id fixedRawSelection=
      jointMatrix (a 0) (a 1) (quadratic (a 2) (a 5)) (shiftedQuadratic (a 2) (a 5)) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem fixed_raw_surjective (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Function.Surjective (fixedRaw (branches r b failureCluster)).mulVec := by
  apply PrymUniversal.surjective_of_unit_minor _ fixedRawSelection
  rw [fixed_raw_coprime,coprime_determinant]
  change IsUnit ((b 0-r^2*b 2)*(b 0-b 5)*(b 1-r^2*b 2)*(b 1-b 5))
  exact (((outside_scaled_sub_unit r _ _ hr (h.outside_unit 0 (by decide))).mul
    (h.outside_difference 0 5 (by decide) (by decide) (by decide))).mul
    (outside_scaled_sub_unit r _ _ hr (h.outside_unit 1 (by decide)))).mul
    (h.outside_difference 1 5 (by decide) (by decide) (by decide))

end ArithCoh.Parshin.PrymTriple
