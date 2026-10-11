module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Determinant action on an actual alternating product of an arbitrary
family, without a basis premise for that family. -/

@[expose] public noncomputable section

open Matrix Module
namespace ArithCoh.Archimedean

 theorem alternatingMap_matrix_action
    {R M P ι : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] [Fintype ι] [DecidableEq ι]
    (f : M [⋀^ι]→ₗ[R] P) (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  let b := Pi.basisFun R ι
  let g := f.compLinearMap (b.constr R v)
  have hg : g b = f v := by
    simp [g, AlternatingMap.compLinearMap_apply]
  have he : g = b.det.smulRight (f v) := by
    refine b.ext_alternating fun t ht => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht)
    change g (b ∘ σ) = (b.det.smulRight (f v)) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, hg]
    simp [AlternatingMap.smulRight_apply, Module.Basis.det_self]
  have ha := congrArg (fun F : (ι → R) [⋀^ι]→ₗ[R] P => F A) he
  simpa [g, b, AlternatingMap.compLinearMap_apply,
    Module.Basis.constr_apply_fintype, AlternatingMap.smulRight_apply,
    Pi.basisFun_det_apply] using ha

 theorem exteriorPower_matrix_action
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun i => ∑ j, A i j • v j) =
      A.det • exteriorPower.ιMulti R n v :=
  alternatingMap_matrix_action (exteriorPower.ιMulti R n) A v

end ArithCoh.Archimedean
