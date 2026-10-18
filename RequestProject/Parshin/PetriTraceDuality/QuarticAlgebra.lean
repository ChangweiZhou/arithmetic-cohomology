import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Basis

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

def monicQuartic (c : Fin 4 → R) : R[X] :=
  X^4+C (c 3)*X^3+C (c 2)*X^2+C (c 1)*X+C (c 0)
lemma monicQuartic_monic (c : Fin 4 → R) : (monicQuartic c).Monic := by
  unfold monicQuartic; monicity!
lemma monicQuartic_degree (c : Fin 4 → R) : (monicQuartic c).natDegree=4 := by
  unfold monicQuartic; compute_degree!
abbrev Quartic (c : Fin 4 → R) := AdjoinRoot (monicQuartic c)
def root (c : Fin 4 → R) : Quartic c := AdjoinRoot.root (monicQuartic c)
def basis (c : Fin 4 → R) : Module.Basis (Fin 4) R (Quartic c) :=
  (AdjoinRoot.powerBasis' (monicQuartic_monic c)).basis.reindex
    (finCongr (monicQuartic_degree c))
lemma basis_apply (c : Fin 4 → R) (i : Fin 4) : basis c i=root c^i.val := by
  simp only [basis,Module.Basis.reindex_apply]
  rw [(AdjoinRoot.powerBasis' (monicQuartic_monic c)).basis_eq_pow]
  rfl
lemma root_relation (c : Fin 4 → R) :
    root c^4+(c 3) • root c^3+(c 2) • root c^2+(c 1) • root c+(c 0) • (1:Quartic c)=0 := by
  have h := AdjoinRoot.eval₂_root (monicQuartic c)
  change (monicQuartic c).eval₂ (algebraMap R (Quartic c)) (root c)=0 at h
  simpa only [monicQuartic,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    Algebra.smul_def,mul_one] using h

/-- Coefficient of T³ in the unique degree-less-than-four representative. -/
def residue (c : Fin 4 → R) : Quartic c →ₗ[R] R := (basis c).coord 3

lemma residue_small (c : Fin 4 → R) (i : Fin 4) :
    residue c (root c^i.val)=if i=3 then 1 else 0 := by
  rw [←basis_apply]
  simp [residue,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

lemma residue_recurrence (c : Fin 4 → R) (n : ℕ) :
    residue c (root c^(n+4))+
    c 3*residue c (root c^(n+3))+c 2*residue c (root c^(n+2))+
    c 1*residue c (root c^(n+1))+c 0*residue c (root c^n)=0 := by
  have h := congrArg (fun z : Quartic c => root c^n*z) (root_relation c)
  have hr : root c^(n+4)+(c 3) • root c^(n+3)+(c 2) • root c^(n+2)+
      (c 1) • root c^(n+1)+(c 0) • root c^n=0 := by
    simp only [Algebra.smul_def] at h ⊢
    linear_combination h
  have ht := congrArg (residue c) hr
  simpa only [map_add,map_smul,smul_eq_mul,map_zero] using ht

lemma residue_powers (c : Fin 4 → R) :
    residue c (root c^0)=0 ∧ residue c (root c^1)=0 ∧
    residue c (root c^2)=0 ∧ residue c (root c^3)=1 ∧
    residue c (root c^4)=-c 3 ∧ residue c (root c^5)=(c 3)^2-c 2 ∧
    residue c (root c^6)=-(c 3)^3+2*c 2*c 3-c 1 := by
  have h0 : residue c (root c^0)=0 := by
    simpa only [show (0:Fin 4).val=0 by rfl, show (0:Fin 4) ≠ 3 by decide, if_false] using residue_small c 0
  have h1 : residue c (root c^1)=0 := by
    simpa only [show (1:Fin 4).val=1 by rfl, show (1:Fin 4) ≠ 3 by decide, if_false] using residue_small c 1
  have h2 : residue c (root c^2)=0 := by
    simpa only [show (2:Fin 4).val=2 by rfl, show (2:Fin 4) ≠ 3 by decide, if_false] using residue_small c 2
  have h3 : residue c (root c^3)=1 := by
    simpa only [show (3:Fin 4).val=3 by rfl, if_pos rfl] using residue_small c 3
  have h4 := residue_recurrence c 0
  have h5 := residue_recurrence c 1
  have h6 := residue_recurrence c 2
  norm_num only [Nat.reduceAdd] at h4 h5 h6
  refine ⟨h0,h1,h2,h3,?_,?_,?_⟩
  · linear_combination h4-c 3*h3-c 2*h2-c 1*h1-c 0*h0
  · linear_combination h5-c 3*h4+((c 3)^2-c 2)*h3+
      (c 3*c 2-c 1)*h2+(c 3*c 1-c 0)*h1+c 3*c 0*h0
  · linear_combination h6-c 3*h5+((c 3)^2-c 2)*h4+
      (-(c 3)^3+2*c 2*c 3-c 1)*h3+
      (-(c 3)^2*c 2+c 2^2+c 3*c 1-c 0)*h2+
      (-(c 3)^2*c 1+c 2*c 1+c 3*c 0)*h1+
      (-(c 3)^2*c 0+c 2*c 0)*h0

end ArithCoh.Parshin.PetriTraceDuality
