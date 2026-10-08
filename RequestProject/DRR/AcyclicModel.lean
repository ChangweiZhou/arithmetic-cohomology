module

public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.DRR.InsertionMaps.Tensor
public import RequestProject.SerreLambda.IntegralModelDeterminant

/-!
# Actual normalized determinant comparison on the H¹-acyclic locus

An actual H⁰ module and its geometric kernel equivalence produce a genuine
finite projective model concentrated in degree zero. The existing normalized
integral cone comparison then identifies every finite model determinant with
the actual H⁰ determinant lattice. Compatibility with changing the finite
model is proved using the existing comparison triangle, with no new sign or
normalization chosen. H¹ vanishing remains explicit; no integral torsion in
nonzero H¹ is discarded.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v

namespace ArithCoh.DRR.AcyclicModel
open InsertionMaps SerreLambda

section Algebra
variable {R : Type*} [CommRing R]
  {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] (d : P0 →ₗ[R] P1)

/-- Vanishing of the full integral cokernel makes the actual differential
surjective. This is stronger than generic-fibre rank equality. -/
theorem surjective_of_H1_subsingleton [Subsingleton (TwoTermH1 d)] :
    Function.Surjective d := by
  intro y
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (Subsingleton.elim (Submodule.Quotient.mk y : TwoTermH1 d) 0)

/-- The actual kernel/inclusion/differential row of a surjective complex. -/
def kernelRow (hd : Function.Surjective d) : ExactRow R (TwoTermH0 d) P0 P1 where
  i := (LinearMap.ker d).subtype
  q := d
  injective := Subtype.val_injective
  surjective := hd
  exact := by
    intro y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2

/-- The actual H⁰ kernel is a projective direct summand, proved from the
projectivity of both finite-model terms and the full integral surjectivity. -/
theorem kernel_projective [Module.Projective R P0] [Module.Projective R P1]
    (hd : Function.Surjective d) : Module.Projective R (TwoTermH0 d) := by
  let E := kernelRow d hd
  haveI : Module.Projective R ((TwoTermH0 d) × P1) :=
    Module.Projective.of_equiv (E.split E.chooseSection).symm
  exact Module.Projective.of_split (LinearMap.inl R (TwoTermH0 d) P1)
    (LinearMap.fst R (TwoTermH0 d) P1) (by ext x; rfl)

end Algebra

section Concentration
variable {R : Type u} [CommRing R]
  {C0 C1 A : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup A] [Module R A]
  {δ : C0 →ₗ[R] C1} [Module.Finite R A] [Module.Projective R A]
  [Subsingleton (TwoTermH1 δ)]

/-- The comparison to the ambient complex is the actual H⁰ kernel inclusion,
not a rank-based or independently supplied quasi-isomorphism. -/
def concentratedModel (e : A ≃ₗ[R] TwoTermH0 δ) : FiniteProjectiveModel R δ where
  P0 := A
  P1 := PUnit.{u + 1}
  d := 0
  toC := {
    f0 := (LinearMap.ker δ).subtype ∘ₗ e.toLinearMap
    f1 := 0
    comm := by
      ext x
      exact (e x).2 }
  quasiIso := by
    constructor
    · constructor
      · intro x y h
        apply Subtype.ext
        apply e.injective
        exact h
      · intro y
        exact ⟨⟨e.symm y, by simp⟩, Subtype.ext (by simp)⟩
    · constructor
      · intro x y _
        exact Subsingleton.elim x y
      · intro y
        exact ⟨0, Subsingleton.elim _ _⟩

end Concentration

section Determinants
variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]

/-- The empty determinant has its specified integral unit lattice and the
empty generic basis. No free generator of any nonzero determinant is chosen. -/
def zeroDeterminantData : IntegralDeterminantData R K PUnit.{u + 1} where
  rank := 0
  basis := Module.Basis.empty (ι := Fin 0) (R := K) (K ⊗[R] PUnit.{u + 1})
  lattice := 1
  lattice_eq := by
    rw [Units.val_one, Submodule.one_eq_span, detIdeal]
    change Submodule.span R {(1 : K)} = Submodule.span R _
    congr 1
    ext x
    constructor
    · intro hx
      have hx' : x = 1 := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨fun i => Fin.elim0 i, by simp⟩
    · rintro ⟨v, rfl⟩
      simp

/-- Delete exactly the empty degree-one determinant through the established
inverse-lattice evaluation and coordinate unit identification. -/
def concentratedLambdaEquiv (a : (Submodule R K)ˣ) :
    LambdaLine a (zeroDeterminantData (R := R) (K := K)).lattice ≃ₗ[R] a :=
  (lambdaLatticeEquiv a 1).trans
    (latticeCongr (congrArg Units.val (by simp : a * (1 : (Submodule R K)ˣ)⁻¹ = a)))

variable {C0 C1 A : Type u} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup A] [Module R A]
  {δ : C0 →ₗ[R] C1} [Module.Finite R A] [Module.Projective R A]
  [Subsingleton (TwoTermH1 δ)]
  (M : FiniteProjectiveModel R δ) (e : A ≃ₗ[R] TwoTermH0 δ)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (a : IntegralDeterminantData R K A)

/-- The actual H⁰ determinant comparison uses the existing normalized
integral model map, including all its cone and graded signs. -/
def modelToH0 : LambdaLine p0.lattice p1.lattice ≃ₗ[R] a.lattice :=
  (modelDeterminantComparison M (concentratedModel e) p0 p1 a
    (zeroDeterminantData (R := R) (K := K))).trans
      (concentratedLambdaEquiv a.lattice)

/-- Every genuine comparison over the ambient complex yields the same H⁰
determinant map; chain homotopy and normalization are retained. -/
theorem modelToH0_eq_of_comparison
    (f : TwoTermHom M.d (concentratedModel e).d) (hf : IsQuasiIso f)
    (H : TwoTermHomotopy ((concentratedModel e).toC.comp f) M.toC) :
    (twoTermDetTransport p0 p1 a (zeroDeterminantData (R := R) (K := K)) f hf).trans
      (concentratedLambdaEquiv a.lattice) = modelToH0 M e p0 p1 a := by
  rw [modelDeterminantComparison_unique M (concentratedModel e) p0 p1 a
    (zeroDeterminantData (R := R) (K := K)) f hf H]
  rfl

/-- Independently chosen finite projective models compare to the same
actual H⁰ determinant in a commuting integral triangle. -/
theorem modelToH0_modelChange (N : FiniteProjectiveModel R δ)
    (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1) :
    (modelDeterminantComparison M N p0 p1 q0 q1).trans
      (modelToH0 N e q0 q1 a) = modelToH0 M e p0 p1 a := by
  unfold modelToH0
  rw [← LinearEquiv.trans_assoc,
    modelDeterminantComparison_trans M N (concentratedModel e) p0 p1 q0 q1 a
      (zeroDeterminantData (R := R) (K := K))]

end Determinants
end ArithCoh.DRR.AcyclicModel
