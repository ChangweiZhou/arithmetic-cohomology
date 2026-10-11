import RequestProject.Archimedean.ConormalWedgeEquivalence
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! The independently descended adjunction map changes by the actual
conormal basis determinant. This is the transition law needed to tensor
with the dual conormal determinant and glue the local maps. -/

noncomputable section
open Matrix Module
namespace ArithCoh.Archimedean
variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n : ℕ}
  (f : N →ₗ[R] M)

 def conormalWedgeAlternating (x : M) :
    N [⋀^Fin n]→ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M :=
  (-1 : ℤ) ^ n • ((exteriorPower.ιMulti R (n + 1)).curryLeft x).compLinearMap f

 theorem conormalWedgeAlternating_apply (x : M) (v : Fin n → N) :
    conormalWedgeAlternating f x v =
      exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (v j)) x) := by
  simp only [conormalWedgeAlternating, AlternatingMap.smul_apply,
    AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply]
  symm
  simpa only [Fin.val_last, Fin.insertNth_last] using
    (exteriorPower.ιMulti R (n + 1)).map_insertNth (Fin.last n) x (f ∘ v)

 theorem conormalWedgeMap_basisChange
    (b b' : Module.Basis (Fin n) R N) (x : M) :
    conormalWedgeMap f b' x = b.det b' • conormalWedgeMap f b x := by
  have h := alternatingMap_matrix_action (conormalWedgeAlternating f x)
    (b.toMatrix b').transpose b
  simp only [Matrix.transpose_apply, Module.Basis.toMatrix_apply,
    Module.Basis.sum_repr, Matrix.det_transpose, ← Module.Basis.det_apply] at h
  simpa only [conormalWedgeAlternating_apply, conormalWedgeMap] using h

 theorem conormalWedgeDescent_basisChange
    (b b' : Module.Basis (Fin n) R N)
    (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g) :
    conormalWedgeDescent f b' g hExact hg =
      b.det b' • conormalWedgeDescent f b g hExact hg := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := hg z
  simp only [LinearMap.smul_apply, conormalWedgeDescent_apply]
  exact conormalWedgeMap_basisChange f b b' x

end ArithCoh.Archimedean
