import RequestProject.Parshin.GlobalConjugacy.SourceSymmetry
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic
/-! Constructs the order-three automorphism on the ACTUAL source polynomial's
root field over any coefficient field containing i. Irreducibility and chart
exclusions are explicit inputs, supplied by the prior number-field construction;
no unproved concrete degree fact is promoted to an axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.GlobalConjugacy.SourceAutomorphism
open SourceSymmetry
variable {K : Type*} [Field K] [CharZero K]

def sourcePoly : K[X] :=
  451080529^2*(4*(X-2)*(X+1)*(X^2+2*X+10)*(5*X^2-2*X+2))^2-
  9184114578^2*((X^2+2)*(X^2+8*X-2)*(X^4-4*X^3+8*X^2+8*X+4)*
    (17*X^4+20*X^3-24*X^2-40*X+68))

variable [Fact (Irreducible (sourcePoly (K:=K)))]
abbrev E := AdjoinRoot (sourcePoly (K:=K))
instance : CharZero (E (K:=K)) := Algebra.charZero_of_charZero K E
def qRoot : E (K:=K) := AdjoinRoot.root sourcePoly
def iRoot (i : K) : E (K:=K) := algebraMap K E i

theorem eval_source (x : E (K:=K)) :
    aeval x (sourcePoly (K:=K))=actualEquation x 1 := by
  simp only [sourcePoly, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_X]
  unfold actualEquation sourceN sourceD
  ring

theorem root_equation : actualEquation (qRoot (K:=K)) 1=0 := by
  rw [← eval_source]
  rw [aeval_def, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root sourcePoly

theorem iRoot_square (i : K) (hi : i^2 = -1) : (iRoot i)^2 = -1 := by
  unfold iRoot
  rw [← map_pow, hi, map_neg, map_one]

def tau (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0) :
    E (K:=K) →ₐ[K] E (K:=K) :=
  AdjoinRoot.liftAlgHom sourcePoly (Algebra.ofId K E) (T qRoot (iRoot i)) (by
    change aeval (T qRoot (iRoot i)) sourcePoly=0
    rw [eval_source]
    exact actual_root_preserved _ _ (iRoot_square i hi) hd root_equation)

theorem tau_root (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0) :
    tau i hi hd qRoot=T qRoot (iRoot i) := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem tau_i (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0) :
    tau i hi hd (iRoot i)=iRoot i := (tau i hi hd).commutes i

theorem tau_T (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0)
    (x : E (K:=K)) : tau i hi hd (T x (iRoot i))=T (tau i hi hd x) (iRoot i) := by
  unfold T num den
  simp only [map_div₀, map_add, map_sub, map_neg, map_one, map_mul, map_ofNat, tau_i]

theorem tau_cube (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0)
    (hd2 : num (qRoot (K:=K)) (iRoot i)+(1-iRoot i)*den qRoot (iRoot i) ≠ 0) :
    (tau i hi hd).comp ((tau i hi hd).comp (tau i hi hd))=AlgHom.id K E := by
  apply AdjoinRoot.algHom_ext
  change tau i hi hd (tau i hi hd (tau i hi hd qRoot))=qRoot
  rw [tau_root, tau_T, tau_root, tau_T, tau_T, tau_root]
  exact T_cubed _ _ (iRoot_square i hi) hd hd2

/-- The inverse is tau squared, constructed from the cube identity. -/
def sourceEquiv (i : K) (hi : i^2 = -1) (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0)
    (hd2 : num (qRoot (K:=K)) (iRoot i)+(1-iRoot i)*den qRoot (iRoot i) ≠ 0) :
    E (K:=K) ≃ₐ[K] E (K:=K) := by
  apply AlgEquiv.ofAlgHom (tau i hi hd) ((tau i hi hd).comp (tau i hi hd))
  · exact tau_cube i hi hd hd2
  · rw [AlgHom.comp_assoc]
    exact tau_cube i hi hd hd2

end ArithCoh.Parshin.GlobalConjugacy.SourceAutomorphism
