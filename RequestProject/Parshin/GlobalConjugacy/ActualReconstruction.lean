import RequestProject.Parshin.GlobalConjugacy.SourceAutomorphism
import RequestProject.Parshin.GlobalConjugacy.RawScalar
import RequestProject.Parshin.GlobalConjugacy.QuadraticConjugacy
/-! Connects the actual source root-field automorphism with the retained HSS
inventory and universal quadratic algebra construction. The prior concrete
number-field identification/irreducibility and valid integral charts are inputs. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.GlobalConjugacy.ActualReconstruction
open SourceSymmetry SourceAutomorphism RawScalar
variable {K : Type*} [Field K] [CharZero K]
  [Fact (Irreducible (sourcePoly (K:=K)))]
variable (i : K) (hi : i^2 = -1)
  (hd : den (qRoot (K:=K)) (iRoot i) ≠ 0)
  (hd2 : num (qRoot (K:=K)) (iRoot i)+(1-iRoot i)*den qRoot (iRoot i) ≠ 0)
  (hold : oldD (num (qRoot (K:=K)) (iRoot i)) (den qRoot (iRoot i)) (iRoot i) ≠ 0)
  (hnew : newD (qRoot (K:=K)) 1 (iRoot i) ≠ 0)
  (hden : Wden (qRoot (K:=K)) (iRoot i) ≠ 0)

include hi hd hd2 hold hnew hden

theorem actual_scalar_conjugacy :
    sourceEquiv i hi hd hd2 (oldScalar qRoot (iRoot i))=
      newScalar qRoot (iRoot i)*(squareWitness qRoot (iRoot i))^2 := by
  change tau i hi hd (oldScalar qRoot (iRoot i))=_
  change (tau i hi hd).toRingHom (oldScalar qRoot (iRoot i))=_
  rw [oldScalar_map (tau i hi hd).toRingHom]
  change oldScalar (tau i hi hd qRoot) (tau i hi hd (iRoot i))=_
  rw [tau_root, tau_i]
  exact raw_conjugacy qRoot (iRoot i) (iRoot_square i hi) hd hold hnew hden

def actualQuadraticEquiv (hW : squareWitness (qRoot (K:=K)) (iRoot i) ≠ 0) :
    AdjoinRoot (QuadraticConjugacy.quad (oldScalar (qRoot (K:=K)) (iRoot i))) ≃+*
      AdjoinRoot (QuadraticConjugacy.quad (newScalar (qRoot (K:=K)) (iRoot i))) :=
  QuadraticConjugacy.conjugacy (sourceEquiv i hi hd hd2).toRingEquiv _ _ _ hW
    (actual_scalar_conjugacy i hi hd hd2 hold hnew hden)

section NumberFields
variable [Fact (Irreducible (QuadraticConjugacy.quad (oldScalar (qRoot (K:=K)) (iRoot i))))]
  [Fact (Irreducible (QuadraticConjugacy.quad (newScalar (qRoot (K:=K)) (iRoot i))))]
  [NumberField (AdjoinRoot (QuadraticConjugacy.quad (oldScalar (qRoot (K:=K)) (iRoot i))))]
  [NumberField (AdjoinRoot (QuadraticConjugacy.quad (newScalar (qRoot (K:=K)) (iRoot i))))]

theorem actual_discriminants (hW : squareWitness (qRoot (K:=K)) (iRoot i) ≠ 0) :
    NumberField.discr (AdjoinRoot (QuadraticConjugacy.quad (oldScalar (qRoot (K:=K)) (iRoot i))))=
      NumberField.discr (AdjoinRoot (QuadraticConjugacy.quad (newScalar (qRoot (K:=K)) (iRoot i)))) :=
  NumberField.discr_eq_discr_of_ringEquiv _
    (actualQuadraticEquiv i hi hd hd2 hold hnew hden hW)
end NumberFields
end ArithCoh.Parshin.GlobalConjugacy.ActualReconstruction
