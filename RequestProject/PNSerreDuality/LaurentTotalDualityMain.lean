module

public import RequestProject.PNSerreDuality.LaurentTotalDuality

/-!
# Derived Serre duality for polynomial complexes on `ℙᴺ`: the induction

`totTraceMap_quasiIso`: for a polynomial complex with columns in `[lo, hi]`, the total trace map
`totG ⟶ dualCx totT N` is a quasi-isomorphism, by induction on the number of slots
(`totTraceMap_step`), starting from the empty slot set.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### The theorem -/

section Final

variable (P : PolyData R N)

/-- The statement proved by induction on the number of slots. -/
def TotGood (B : Finset ℤ) (inc : ℤ → ℕ → Prop) : Prop :=
  ∀ (ok : IncOK P inc) (hB : ∀ j l, inc j l → j ∈ B), QuasiIso (totTraceMap R N P inc ok B hB)

lemma incIv_box {lo hi H : ℤ} (hH : hi ≤ H) (r : ℕ) :
    ∀ j l, incIv P lo hi r j l → j ∈ Icc lo H := by
  rintro j l ⟨-, h1, h2 | ⟨h2, -⟩⟩ <;> exact mem_Icc.2 ⟨h1, by omega⟩

theorem totGood_iv (hN : 0 < N) (lo H : ℤ) (n : ℕ) :
    ∀ r : ℕ, r ≤ P.rank (lo - 1 + n) → lo - 1 + n ≤ H →
      TotGood P (Icc lo H) (incIv P lo (lo - 1 + n) r) := by
  induction n with
  | zero =>
    intro r _ _ ok hB
    exact totTraceMap_empty_quasiIso P _ ok _ hB fun j l h =>
      incIv_empty P lo r j l (by simpa using h)
  | succ n ihn =>
    intro r
    induction r with
    | zero =>
      intro _ hH
      have heq : incIv P lo (lo - 1 + ((n + 1 : ℕ) : ℤ)) 0 =
          incIv P lo (lo - 1 + n) (P.rank (lo - 1 + n)) := by
        rw [incIv_zero]
        congr 2 <;> push_cast <;> ring
      rw [heq]
      exact ihn _ le_rfl (by push_cast at hH; omega)
    | succ r ihr =>
      intro hr hH ok hB
      have hB' := incIv_box P (lo := lo) hH r
      exact totTraceMap_step P hN lo _ (by push_cast; omega) r (by omega) _
        (mem_Icc.2 ⟨by push_cast; omega, hH⟩) hB hB'
        (ihr (by omega) hH (incIv_ok P lo _ r) hB')

/-- **Derived Serre duality for polynomial complexes on `ℙᴺ`, Laurent model.** For a polynomial
complex whose columns lie in `[lo, hi]`, the total trace chain map from the dual total complex to
the `N`-shifted linear dual of the primal total complex is a quasi-isomorphism. -/
theorem totTraceMap_quasiIso (hN : 0 < N) (lo hi : ℤ) (hlohi : lo ≤ hi + 1) :
    QuasiIso (totTraceMap R N P (incIv P lo hi (P.rank hi)) (incIv_ok P lo hi (P.rank hi))
      (Icc lo hi) (incIv_box P le_rfl (P.rank hi))) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, lo - 1 + n = hi := ⟨(hi - lo + 1).toNat, by omega⟩
  subst hn
  exact totGood_iv P hN lo _ n _ le_rfl le_rfl _ _

end Final

end ArithCoh.PNSerre
