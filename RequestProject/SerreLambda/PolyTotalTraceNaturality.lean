module

public import RequestProject.SerreLambda.PolyTotalMorphism

/-! Strict naturality of the original Laurent total residue-trace map for
actual same-column polynomial chain maps. Both sides retain the original
primal/transpose totalization signs. The square is proved on cochains by
finite matrix transpose and the actual Laurent multiplication identity. -/

@[expose] public section
noncomputable section
open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
namespace PolyDataHom
variable {R : Type} [CommRing R] {N : ℕ}
  {P Q : PolyData R N} (f : PolyDataHom P Q)

/-- The finite-window residue pairing transposes the same actual polynomial
matrix in every column. No perfection or cohomological equality is assumed. -/
theorem totPairing_naturality (B : Finset ℤ) (k : ℤ) (y x : Amb R N) :
    totPairing R N P B k (f.dual.columnMap y) x =
      totPairing R N Q B k y (f.columnMap x) := by
  classical
  rw [totPairing_apply, totPairing_apply]
  apply sum_congr rfl
  intro j hj
  have hd (a : ℕ) (ha : a ∈ range (P.rank j)) :
      f.dual.columnMap y (-j) a =
        ∑ b ∈ range (Q.rank j), mulCochain (f.mat j b a) (y (-j) b) := by
    rw [columnMap_apply]
    simp only [PolyData.dual_rank, neg_neg]
    rw [if_pos (mem_range.mp ha)]
    simp only [dual, neg_neg]
  have hp (b : ℕ) (hb : b ∈ range (Q.rank j)) :
      f.columnMap x j b =
        ∑ a ∈ range (P.rank j), mulCochain (f.mat j b a) (x j a) := by
    rw [columnMap_apply, if_pos (mem_range.mp hb)]
  calc
    (∑ a ∈ range (P.rank j), laurentPairing (N - k - j).toNat (x j a)
        (f.dual.columnMap y (-j) a)) =
        ∑ a ∈ range (P.rank j), ∑ b ∈ range (Q.rank j),
          laurentPairing (N - k - j).toNat (x j a)
            (mulCochain (f.mat j b a) (y (-j) b)) := by
      apply sum_congr rfl
      intro a ha
      rw [hd a ha, laurentPairing_sum_right]
    _ = ∑ b ∈ range (Q.rank j), ∑ a ∈ range (P.rank j),
          laurentPairing (N - k - j).toNat (mulCochain (f.mat j b a) (x j a))
            (y (-j) b) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro a ha
      exact (laurentPairing_mulCochain _ _ _ _).symm
    _ = ∑ b ∈ range (Q.rank j), laurentPairing (N - k - j).toNat
          (f.columnMap x j b) (y (-j) b) := by
      apply sum_congr rfl
      intro b hb
      rw [hp b hb, laurentPairing_sum_left]

/-- The all-column pairing has the same naturality, using its genuine finite
window in each total degree rather than imposing a global truncation. -/
theorem localTotPairing_naturality (k : ℤ) (y x : Amb R N) :
    localTotPairing P k (f.dual.columnMap y) x =
      localTotPairing Q k y (f.columnMap x) :=
  f.totPairing_naturality (Icc (-k) (N - k)) k y x

/-- The exact geometric trace square on the original total complexes.
This is an equality of cochain maps with the actual shifted dual map. -/
theorem localTotTraceMap_naturality :
    f.dualTotalMap ≫ localTotTraceMap R N P (allSlots P) (allSlots_ok P) =
      localTotTraceMap R N Q (allSlots Q) (allSlots_ok Q) ≫
        dualCxMap (N := (N : ℤ)) f.primalTotalMap := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change localTotPairing P k (f.dual.columnMap y.val) x.val =
    localTotPairing Q k y.val (f.columnMap x.val)
  exact f.localTotPairing_naturality k y.val x.val

end PolyDataHom
end ArithCoh.SerreLambda
