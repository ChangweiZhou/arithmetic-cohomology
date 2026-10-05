module

public import RequestProject.PNSerreDuality.LaurentTotalWindow

/-! Same-column polynomial chain maps on the original Laurent total complexes.
Only the polynomial chain equation is input. The actual total chain maps and
their transposes are constructed with the frozen totalization signs. -/

@[expose] public section
noncomputable section
open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R] {N : ℕ}

/-- A genuine degree-zero matrix map between polynomial complexes. The row
index belongs to Q, and the column index to P. -/
structure PolyDataHom (P Q : PolyData R N) where
  mat : ℤ → ℕ → ℕ → L (Fin (N + 1)) R
  poly : ∀ j b a, ∀ α ∈ (mat j b a).support,
    (∀ i, 0 ≤ α i) ∧ ∑ i, α i = Q.deg j - P.deg j
  comm : ∀ j b a, b < Q.rank j → a < P.rank (j - 1) →
    (∑ t ∈ range (P.rank j), toLaurentAlg (mat j b t) * toLaurentAlg (P.mat j t a)) =
      ∑ t ∈ range (Q.rank (j - 1)), toLaurentAlg (Q.mat j b t) *
        toLaurentAlg (mat (j - 1) t a)

namespace PolyDataHom
variable {P Q : PolyData R N} (f : PolyDataHom P Q)

/-- The original transpose, with negated column indices and no added scalar. -/
def dual : PolyDataHom Q.dual P.dual where
  mat j b a := f.mat (-j) a b
  poly j b a α hα := by
    obtain ⟨hp, hd⟩ := f.poly (-j) a b α hα
    refine ⟨hp, ?_⟩
    simp only [PolyData.dual_deg]
    rw [hd]
    ring
  comm j b a hb ha := by
    have h := f.comm (1 - j) a b
      (by simpa only [PolyData.dual_rank, show -(j - 1) = 1 - j by ring] using ha)
      (by simpa only [PolyData.dual_rank, show 1 - j - 1 = -j by ring] using hb)
    simp only [PolyData.dual_rank, PolyData.dual_mat,
      show -(j - 1) = 1 - j by ring] at ⊢
    rw [show 1 - j - 1 = -j by ring] at h
    simpa only [mul_comm] using h.symm

open scoped Classical in
/-- Literal matrix multiplication on each Laurent column, zero outside the
actual target rank. No cohomological splitting is used. -/
def columnMap : Amb R N →ₗ[R] Amb R N :=
  LinearMap.pi fun j => LinearMap.pi fun b =>
    if b < Q.rank j then
      ∑ a ∈ range (P.rank j), (mulLin R N (f.mat j b a)).comp (ev R N j a)
    else 0

open scoped Classical in
theorem columnMap_apply (x : Amb R N) (j : ℤ) (b : ℕ) :
    f.columnMap x j b = if b < Q.rank j then
      ∑ a ∈ range (P.rank j), mulCochain (f.mat j b a) (x j a) else 0 := by
  simp only [columnMap, LinearMap.pi_apply]
  split_ifs <;> simp only [LinearMap.sum_apply, LinearMap.comp_apply, ev_apply,
    mulLin_apply, LinearMap.zero_apply]

theorem columnMap_mem {k : ℤ} {x : Amb R N}
    (hx : x ∈ totTerm P (allSlots P) k) :
    f.columnMap x ∈ totTerm Q (allSlots Q) k := by
  intro j b
  constructor
  · intro hb
    change b < Q.rank j at hb
    rw [columnMap_apply, if_pos hb]
    exact sum_mem fun a ha => mulCochain_mem (f.poly j b a) (by ring)
      ((hx j a).1 (mem_range.mp ha))
  · intro hb
    change ¬ b < Q.rank j at hb
    rw [columnMap_apply, if_neg hb]

/-- The polynomial chain equation gives equality of the actual horizontal
cochain maps, coefficient by coefficient. -/
theorem columnMap_horizontal (x : Amb R N) (j : ℤ) (b : ℕ) (hb : b < Q.rank j) :
    (∑ t ∈ range (P.rank j), mulCochain (f.mat j b t)
      (∑ a ∈ range (P.rank (j - 1)), mulCochain (P.mat j t a) (x (j - 1) a))) =
    ∑ t ∈ range (Q.rank (j - 1)), mulCochain (Q.mat j b t)
      (∑ a ∈ range (P.rank (j - 1)), mulCochain (f.mat (j - 1) t a) (x (j - 1) a)) := by
  simp_rw [mulCochain_sum', mulCochain_mulCochain]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  funext I
  simp only [Finset.sum_apply]
  change (∑ t ∈ range (P.rank j),
      (toLaurentAlg (f.mat j b t) * toLaurentAlg (P.mat j t a)) *
        toLaurentAlg (x (j - 1) a I)) =
    ∑ t ∈ range (Q.rank (j - 1)),
      (toLaurentAlg (Q.mat j b t) * toLaurentAlg (f.mat (j - 1) t a)) *
        toLaurentAlg (x (j - 1) a I)
  rw [← Finset.sum_mul, ← Finset.sum_mul, f.comm j b a hb (mem_range.mp ha)]

/-- The actual matrix map commutes with either frozen total differential.
The same column sign occurs on source and target, without a new convention. -/
theorem columnMap_D (vS : ℤ → ℤˣ) (h : ℤˣ) (x : Amb R N) :
    f.columnMap (totD P (allSlots P) vS h x) =
      totD Q (allSlots Q) vS h (f.columnMap x) := by
  classical
  funext j b
  rw [columnMap_apply, totD_apply]
  by_cases hb : b < Q.rank j
  · rw [if_pos hb, if_pos (show allSlots Q j b from hb), columnMap_apply, if_pos hb]
    have hP (a : ℕ) (ha : a ∈ range (P.rank j)) :
        totD P (allSlots P) vS h x j a =
          (vS j : ℤ) • (constSys (Fin (N + 1)) R).d (x j a) +
            (h : ℤ) • ∑ t ∈ range (P.rank (j - 1)),
              mulCochain (P.mat j a t) (x (j - 1) t) := by
      rw [totD_apply, if_pos (show allSlots P j a from mem_range.mp ha)]
    rw [sum_congr rfl (fun a ha => congrArg (mulCochain (f.mat j b a)) (hP a ha))]
    have hQ (a : ℕ) (ha : a ∈ range (Q.rank (j - 1))) :
        f.columnMap x (j - 1) a =
          ∑ t ∈ range (P.rank (j - 1)), mulCochain (f.mat (j - 1) a t) (x (j - 1) t) := by
      rw [columnMap_apply, if_pos (mem_range.mp ha)]
    rw [sum_congr rfl (fun a ha => congrArg (mulCochain (Q.mat j b a)) (hQ a ha))]
    simp only [mulCochain_add', mulCochain_zsmul', sum_add_distrib,
      ← smul_sum, map_sum, d_mulCochain]
    rw [f.columnMap_horizontal x j b hb]
  · rw [if_neg hb, if_neg (show ¬ allSlots Q j b from hb)]

/-- Totalization of an actual same-column map, with either set of signs. -/
def totalMap (vS hS : ℤ → ℤˣ) (hs : SignOK vS hS) :
    (totCx R N P (allSlots P) (allSlots_ok P) vS hS hs).complex ⟶
      (totCx R N Q (allSlots Q) (allSlots_ok Q) vS hS hs).complex :=
  GradedCx.hom _ _ (fun _ => f.columnMap)
    (fun _ _ hx => f.columnMap_mem hx) (fun k x _ => f.columnMap_D vS (hS k) x)

/-- The map on the original primal Laurent total. -/
def primalTotalMap :
    (totT R N P (allSlots P) (allSlots_ok P)).complex ⟶
      (totT R N Q (allSlots Q) (allSlots_ok Q)).complex :=
  f.totalMap (fun j => j.negOnePow) (fun _ => 1) signOK_T

/-- The contravariant map on the original transposed Laurent total. -/
def dualTotalMap :
    (totG R N Q (allSlots Q) (allSlots_ok Q)).complex ⟶
      (totG R N P (allSlots P) (allSlots_ok P)).complex :=
  f.dual.totalMap (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow) signOK_G

end PolyDataHom
end ArithCoh.SerreLambda
