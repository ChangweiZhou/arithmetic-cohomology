import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.Basis.Prod

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch
open Polynomial ArithCoh.Parshin.FermatTameNormalization
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Monic inverse equation for a unit finite base value c. -/
def inverseFibrePolynomial (c : Rˣ) : R[X] := X^2-C (↑(c⁻¹):R)*X-1

lemma inverseFibrePolynomial_monic (c : Rˣ) : (inverseFibrePolynomial c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · unfold inverseFibrePolynomial
    compute_degree!
  · simp [inverseFibrePolynomial,Polynomial.coeff_one]

lemma inverseFibrePolynomial_degree (c : Rˣ) : (inverseFibrePolynomial c).natDegree=2 := by
  apply le_antisymm
  · unfold inverseFibrePolynomial;compute_degree!
  · apply le_natDegree_of_ne_zero
    simp [inverseFibrePolynomial,Polynomial.coeff_one]

abbrev ConicFibre (c : Rˣ) := AdjoinRoot (inverseFibrePolynomial c)

def conicFibreBasis (c : Rˣ) : Module.Basis (Fin 2) R (ConicFibre c) :=
  (AdjoinRoot.powerBasis' (inverseFibrePolynomial_monic c)).basis.reindex
    (finCongr (inverseFibrePolynomial_degree c))

def fibreOctic (c : Rˣ) : ConicFibre c :=
  AdjoinRoot.root (inverseFibrePolynomial c)^8+
    AdjoinRoot.root (inverseFibrePolynomial c)^4+1

abbrev FiniteFibre (c : Rˣ) := KummerAlgebra (ConicFibre c) 2 (fibreOctic c)

instance conicFibre_nontrivial (c : Rˣ) : Nontrivial (ConicFibre c) := by
  apply AdjoinRoot.nontrivial
  rw [Polynomial.degree_eq_natDegree (inverseFibrePolynomial_monic c).ne_zero,
    inverseFibrePolynomial_degree]
  decide

/-- An actual rank-four free algebra is constructed without splitting points. -/
def finiteFibreBasis (c : Rˣ) : Module.Basis (Fin 2×Fin 2) R (FiniteFibre c) :=
  (conicFibreBasis c).smulTower (kummerBasis (ConicFibre c) 2 (fibreOctic c) (by decide))

abbrev ZeroFibre (R : Type*) [CommRing R] := KummerAlgebra R 2 1×KummerAlgebra R 2 1
abbrev InfinityFibre (R : Type*) [CommRing R] := KummerAlgebra R 2 3×KummerAlgebra R 2 3

def zeroFibreBasis : Module.Basis (Fin 2⊕Fin 2) R (ZeroFibre R) :=
  (kummerBasis R 2 1 (by decide)).prod (kummerBasis R 2 1 (by decide))

def infinityFibreBasis : Module.Basis (Fin 2⊕Fin 2) R (InfinityFibre R) :=
  (kummerBasis R 2 3 (by decide)).prod (kummerBasis R 2 3 (by decide))

abbrev ThreeFibrePacket (c : Rˣ) := (ZeroFibre R×InfinityFibre R)×FiniteFibre c

/-- Twelve basis vectors of the actual unsplit special-conic cover packet.
Identification with a finite flat divisor on a stable integral curve remains
separate from this free-algebra construction. -/
def threeFibreBasis (c : Rˣ) :
    Module.Basis (((Fin 2⊕Fin 2)⊕(Fin 2⊕Fin 2))⊕(Fin 2×Fin 2)) R (ThreeFibrePacket c) :=
  (zeroFibreBasis.prod infinityFibreBasis).prod (finiteFibreBasis c)

theorem threeFibre_finite (c : Rˣ) : Module.Finite R (ThreeFibrePacket c) :=
  Module.Finite.of_basis (threeFibreBasis c)

theorem threeFibre_finrank [StrongRankCondition R] (c : Rˣ) :
    Module.finrank R (ThreeFibrePacket c)=12 := by
  rw [Module.finrank_eq_card_basis (threeFibreBasis c)]
  decide

end ArithCoh.Parshin.Petri_branch
