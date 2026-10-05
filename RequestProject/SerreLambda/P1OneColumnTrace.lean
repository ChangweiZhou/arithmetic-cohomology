module

public import RequestProject.SerreLambda.P1S3BAugmentationTrace
public import RequestProject.SerreLambda.P1HarmonicTraceNormalization

/-! The one-column endpoint of the actual P¹ augmentation trace square.
The existing slot isomorphisms use literal `ev 0 0` and `insLin 0 0`.
The actual total trace in degrees zero and one is the original harmonic
residue coefficient, with the exact complementary-monomial normalization. -/

@[expose] public section
noncomputable section
open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (n : ℤ)

theorem p1OneColumn_allSlots :
    allSlots (p1OneColumnPolyData R n) = incOne (p1OneColumnPolyData R n) 0 0 := by
  funext j l
  apply propext
  by_cases hj : j = 0 <;>
    simp [allSlots, incOne, p1OneColumnPolyData, hj, Nat.lt_one_iff]

/-- The existing single-slot isomorphism for the actual one-column primal
total; its definition is the original zero-slot evaluation/insertion pair. -/
def p1OneColumnPrimalSlotIso :
    (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).complex ≅
        (slotCx R 1 n 0 1).complex := by
  have e := slotIsoT R 1 (p1OneColumnPolyData R n) 0 0
    (show 0 < (p1OneColumnPolyData R n).rank 0 by simp [p1OneColumnPolyData])
  simpa only [← p1OneColumn_allSlots R n, Int.negOnePow_zero] using e

/-- The same literal slot coordinates on the original reversed dual total. -/
def p1OneColumnDualSlotIso :
    (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).complex ≅
        (slotCx R 1 (-n - 2) 0 1).complex := by
  have e := slotIsoG R 1 (p1OneColumnPolyData R n) 0 0
    (show 0 < (p1OneColumnPolyData R n).rank 0 by simp [p1OneColumnPolyData])
  have hd : (p1OneColumnPolyData R n).dual.deg 0 = -n - 2 := by
    simp only [PolyData.dual_deg, p1OneColumnPolyData]
    ring
  simpa only [← p1OneColumn_allSlots R n, hd, neg_zero] using e

/-- On the actual degree window, rank zero removes every column except
zero and rank one removes every slot except zero. No cohomology is used. -/
theorem p1OneColumn_localTotPairing (k : ℤ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (y x : Amb R 1) :
    localTotPairing (p1OneColumnPolyData R n) k y x =
      laurentPairing (1 - k).toNat (x 0 0) (y 0 0) := by
  rw [localTotPairing, totPairing_apply, sum_eq_single 0]
  · simp [p1OneColumnPolyData]
  · intro j hj hj0
    simp [p1OneColumnPolyData, hj0]
  · intro h
    exact False.elim (h (by simp only [mem_Icc]; omega))

/-- Literal degree-zero evaluation of the actual one-column trace map. -/
theorem p1OneColumn_trace_zero
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 0)
    (x : (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 1) :
    ((localTotTraceMap R 1 (p1OneColumnPolyData R n)
      (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n))).f 0).hom y x =
      laurentPairing 1 (x.val 0 0) (y.val 0 0) :=
  p1OneColumn_localTotPairing R n 0 le_rfl (by decide) y.val x.val

/-- Literal degree-one evaluation uses the same positive residue convention. -/
theorem p1OneColumn_trace_one
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 1)
    (x : (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 0) :
    ((localTotTraceMap R 1 (p1OneColumnPolyData R n)
      (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n))).f 1).hom y x =
      laurentPairing 0 (x.val 0 0) (y.val 0 0) :=
  p1OneColumn_localTotPairing R n 1 (by decide) le_rfl y.val x.val

/-- The original one-column trace's degree-one matrix in its actual harmonic
monomial coordinates is the identity, rather than an unknown unit multiple. -/
theorem p1OneColumn_trace_one_harmonic
    (i j : polyFin 1 n)
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 1)
    (x : (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 0)
    (hy : y.val 0 0 = (hNBasis R 1 (-n - 2)
      (reflectEquiv (show (-n - 2) + n = -(1 : ℤ) - 1 by omega) j)).val)
    (hx : x.val 0 0 = (h0Basis R 1 n i).val) :
    ((localTotTraceMap R 1 (p1OneColumnPolyData R n)
      (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n))).f 1).hom y x =
        if i = j then 1 else 0 := by
  rw [p1OneColumn_trace_one, hx, hy]
  exact p1HarmonicTrace1_basis R n i j

/-- The complementary harmonic matrix fixes degree zero with the same
normalization, including the negative-twist regime. -/
theorem p1OneColumn_trace_zero_harmonic
    (i j : polyFin 1 (-n - 2))
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 0)
    (x : (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X 1)
    (hy : y.val 0 0 = (h0Basis R 1 (-n - 2) j).val)
    (hx : x.val 0 0 = (hNBasis R 1 n
      (reflectEquiv (show n + (-n - 2) = -(1 : ℤ) - 1 by omega) i)).val) :
    ((localTotTraceMap R 1 (p1OneColumnPolyData R n)
      (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n))).f 0).hom y x =
        if i = j then 1 else 0 := by
  rw [p1OneColumn_trace_zero, hx, hy]
  exact p1HarmonicTrace0_basis R n i j

end ArithCoh.SerreLambda
