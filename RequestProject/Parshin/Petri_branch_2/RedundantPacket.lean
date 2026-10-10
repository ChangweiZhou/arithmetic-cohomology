import RequestProject.Parshin.Petri_branch_2.FibreAlgebras
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Fifteen fixed, unsplit quartic coordinate algebras. -/
abbrev FixedPacket (a : R) (l : Rˣ) := (j : Fin 15) → Fibre a (j.val:R) l

def fixedPacketBasis (a : R) (l : Rˣ) :
    Module.Basis ((j : Fin 15) × Fin 4) R (FixedPacket a l) :=
  Pi.basis (fun j : Fin 15 => fibreBasis a (j.val:R) l)

theorem fixedPacket_finite (a : R) (l : Rˣ) : Module.Finite R (FixedPacket a l) :=
  Module.Finite.of_basis (fixedPacketBasis a l)

theorem fixedPacket_finrank [StrongRankCondition R] (a : R) (l : Rˣ) :
    Module.finrank R (FixedPacket a l)=60 := by
  rw [Module.finrank_eq_card_basis (fixedPacketBasis a l)]
  decide

/-- The branch-count bound is an input; Riemann--Hurwitz is not assumed proved. -/
theorem three_good_values (bad : Finset (Fin 15)) (h : bad.card ≤ 12) :
    ∃ good : Finset (Fin 15), good ⊆ Finset.univ \ bad ∧ good.card=3 := by
  apply Finset.exists_subset_card_eq
  have hc := Finset.le_card_sdiff bad (Finset.univ : Finset (Fin 15))
  have hn : (Finset.univ : Finset (Fin 15)).card=15 := by decide
  omega

end ArithCoh.Parshin.Petri_branch_2
