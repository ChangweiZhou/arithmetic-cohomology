import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Basis.Defs

/-! The determinant adjunction map starts from the literal wedge of conormal
vectors and any lift of the quotient vector. Alternation kills the original
conormal image, so the map descends uniquely through the actual quotient.
No splitting or choice of lift is part of its definition. -/

noncomputable section
open scoped BigOperators
namespace ArithCoh.Archimedean
variable {R N M Q : Type*} [CommRing R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] {n : ℕ}
  (f : N →ₗ[R] M) (b : Module.Basis (Fin n) R N)

 def conormalWedgeMap : M →ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M where
  toFun x := exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x)
  map_add' x y := (exteriorPower.ιMulti R (n + 1)).toMultilinearMap.snoc_add
    (fun j => f (b j)) x y
  map_smul' c x := (exteriorPower.ιMulti R (n + 1)).toMultilinearMap.snoc_smul
    (fun j => f (b j)) c x

 theorem conormalWedgeMap_basis (j : Fin n) :
    conormalWedgeMap f b (f (b j)) = 0 := by
  apply (exteriorPower.ιMulti R (n + 1)).map_eq_zero_of_eq
    (i := j.castSucc) (j := Fin.last n)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · exact Fin.castSucc_ne_last j

 theorem conormalWedgeMap_image (x : N) :
    conormalWedgeMap f b (f x) = 0 := by
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, conormalWedgeMap_basis, smul_zero, Finset.sum_const_zero]

variable (g : M →ₗ[R] Q) (hExact : Function.Exact f g) (hg : Function.Surjective g)

 def conormalWedgeDescent : Q →ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M :=
  (g.ker.liftQ (conormalWedgeMap f b) (by
    intro x hx
    obtain ⟨y, rfl⟩ := (hExact x).mp hx
    exact conormalWedgeMap_image f b y)).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap

 theorem conormalWedgeDescent_apply (x : M) :
    conormalWedgeDescent f b g hExact hg (g x) =
      exteriorPower.ιMulti R (n + 1) (Fin.snoc (fun j => f (b j)) x) := by
  simp only [conormalWedgeDescent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

 theorem conormalWedgeDescent_unique
    (l : Q →ₗ[R] ExteriorAlgebra.exteriorPower R (n + 1) M)
    (hl : ∀ x, l (g x) = exteriorPower.ιMulti R (n + 1)
      (Fin.snoc (fun j => f (b j)) x)) :
    l = conormalWedgeDescent f b g hExact hg := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := hg q
  exact (hl x).trans (conormalWedgeDescent_apply f b g hExact hg x).symm

end ArithCoh.Archimedean
