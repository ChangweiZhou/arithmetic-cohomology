module

/-
  HodgeIndex.lean — thin assembly for Theorem 4 (arithmetic Hodge index).

  Faltings, "Calculus on Arithmetic Surfaces", Annals 119 (1984), §5.
  Assembles: 4a (NSD + radical = fibre line), 4b (NSD on ⊕ V_v),
  4c ((D,D) = −2[K:ℚ]·ĥ, derived from Riemann–Roch), 4d (signature),
  4e (NSD ⊥ fibre). Deep inputs stay named in HodgeIndex_Interfaces.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_ThmAB
public import RequestProject.Faltings.Calculus.HodgeIndex_ThmC
public import RequestProject.Faltings.Calculus.HodgeIndex_ThmDE

namespace FaltingsCalculus

/-- Master statement: the proved content of Theorem 4. -/
public theorem hodgeIndex_master (F : FibreFamily) (mwRank : ℕ)
    (b : TotalFibre F) :
    totalPair F b b ≤ 0
    ∧ hodgeMinusCount F mwRank
        = (∑ v : F.Place, F.rank v) - Fintype.card F.Place + mwRank + 1 :=
  ⟨hodge4b F b, hodgeTheorem4d F mwRank⟩

end FaltingsCalculus
