import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-! A concrete symmetric degree-two module attached to an actual rank-three
basis. Its generators live in the actual symmetric algebra. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

def quadraticIndex : Fin 6 → (Fin 3 →₀ ℕ) :=
  ![Finsupp.single 0 2,Finsupp.single 1 2,
    Finsupp.single 1 1+Finsupp.single 2 1,Finsupp.single 2 2,
    Finsupp.single 0 1+Finsupp.single 1 1,Finsupp.single 0 1+Finsupp.single 2 1]

lemma quadraticIndex_injective : Function.Injective quadraticIndex := by
  intro i j h
  have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
  have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
  clear h
  fin_cases i <;> fin_cases j <;> simp_all [quadraticIndex, Finsupp.single_apply]

def quadraticGenerators (b : Module.Basis (Fin 3) R E) (i : Fin 6) : SymmetricAlgebra R E :=
  b.symmetricAlgebra (quadraticIndex i)

lemma quadratic_generators_independent (b : Module.Basis (Fin 3) R E) :
    LinearIndependent R (quadraticGenerators b) :=
  b.symmetricAlgebra.linearIndependent.comp quadraticIndex quadraticIndex_injective

abbrev SymmetricQuadratics (b : Module.Basis (Fin 3) R E) :=
  Submodule.span R (Set.range (quadraticGenerators b))

def symmetricQuadraticBasis (b : Module.Basis (Fin 3) R E) :
    Module.Basis (Fin 6) R (SymmetricQuadratics b) :=
  Module.Basis.span (quadratic_generators_independent b)

lemma symmetricQuadraticBasis_apply (b : Module.Basis (Fin 3) R E) (i : Fin 6) :
    (symmetricQuadraticBasis b i : SymmetricAlgebra R E)=quadraticGenerators b i :=
  Module.Basis.span_apply _ i

/-- All six generators are the literal products of the three Hodge generators,
in the source's order 00,11,12,22,01,02. -/
theorem quadratic_generators_products (b : Module.Basis (Fin 3) R E) (i : Fin 6) :
    quadraticGenerators b i =
      ![(SymmetricAlgebra.ι R E (b 0))^2,(SymmetricAlgebra.ι R E (b 1))^2,
        SymmetricAlgebra.ι R E (b 1)*SymmetricAlgebra.ι R E (b 2),
        (SymmetricAlgebra.ι R E (b 2))^2,
        SymmetricAlgebra.ι R E (b 0)*SymmetricAlgebra.ι R E (b 1),
        SymmetricAlgebra.ι R E (b 0)*SymmetricAlgebra.ι R E (b 2)] i := by
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  fin_cases i <;>
    simp [quadraticGenerators,Module.Basis.symmetricAlgebra,quadraticIndex,
      MvPolynomial.monomial_add_single,MvPolynomial.monomial_single_add,
      MvPolynomial.monomial_eq, Fin.prod_univ_succ, Finsupp.single_apply]
end ArithCoh.Parshin.PicardTheoremBFromStableModel
