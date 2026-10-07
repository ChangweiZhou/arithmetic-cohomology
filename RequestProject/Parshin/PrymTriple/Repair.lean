module
public import RequestProject.Parshin.PrymTriple.Fixed
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed
variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- All three square columns of the added quartet, together with the original
four blocks. The shorter repair matrix is a selection from this actual packet. -/
def fullRepairSelection : Fin 15 → PacketIndex :=
  fun i => Fin.addCases (m:=12) (n:=3) (motive:=fun _ => PacketIndex)
    fixedSelection (fun j => Sum.inr (⟨{0,2,5,6},by decide⟩,j)) i
def fullRepairStable (r : R) (b : Fin 8 → R) : Matrix (Fin 6) (Fin 15) R :=
  (stablePacket r b failureCluster).submatrix id fullRepairSelection
def repairEmbedding : Fin 13 → Fin 15 := ![0,1,2,3,4,5,6,7,8,9,10,11,14]

theorem repair_submatrix (r : R) (b : Fin 8 → R) :
    (fullRepairStable r b).submatrix id repairEmbedding=repairedStable r b := by
  ext i j; fin_cases j <;>
    simp [fullRepairStable,fullRepairSelection,repairEmbedding,repairedStable,
      repairedSelection,fixedSelection,Fin.addCases]

theorem full_repair_surjective (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Function.Surjective (fullRepairStable r b).mulVec := by
  change Function.Surjective (fullRepairStable r b).mulVecLin
  have hs : Function.Surjective (repairedStable r b).mulVecLin := repaired_surjective r hr b h
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←LinearMap.range_eq_top.mpr hs]
  rw [←repair_submatrix,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨repairEmbedding j,rfl⟩

end ArithCoh.Parshin.PrymTriple
