import RequestProject.Infrastructure.DetLine
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Lines: determinant lines of rank-one complexes, and isomorphisms matching generators

General infrastructure.

* `lineEquiv bX bY`: for free rank-one modules with bases indexed by one-point types, the
  isomorphism sending the basis vector to the basis vector.
* `det_rankOne`: for a rank-one basis `b`, `b.det v` is the coordinate of `v`.
* `rankOneIso eb fb : DetLine B E F ≃ F ⊗ E^∨` for `E`, `F` of rank one. `rankOneIso_gen` shows it
  is **independent of the bases** used to build it: for every pair of bases `eb'`, `fb'`,
  `gen eb' fb' ↦ fb' ⊗ eb'^∨`. So it is the canonical identification
  `det F ⊗ (det E)^∨ = F ⊗ E^∨`.
-/

noncomputable section

open Module TensorProduct

namespace ArithCoh.Infrastructure

variable {B : Type*} [CommRing B]

section Line

variable {ι ι' X Y : Type*} [Unique ι] [Unique ι'] [AddCommMonoid X] [Module B X]
  [AddCommMonoid Y] [Module B Y]

/-- The isomorphism of free rank-one modules matching the given generators. -/
def lineEquiv (bX : Basis ι B X) (bY : Basis ι' B Y) : X ≃ₗ[B] Y :=
  bX.equiv bY (Equiv.ofUnique ι ι')

lemma lineEquiv_apply (bX : Basis ι B X) (bY : Basis ι' B Y) (i : ι) :
    lineEquiv bX bY (bX i) = bY default := by
  rw [lineEquiv, Basis.equiv_apply]
  rfl

end Line

/-- For a basis indexed by a one-point type, `b.det v` is the coordinate of `v default`. -/
lemma det_rankOne {ι M : Type*} [Unique ι] [DecidableEq ι] [AddCommGroup M] [Module B M]
    (b : Basis ι B M) (v : ι → M) : b.det v = b.repr (v default) default := by
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]

section RankOne

variable {E F : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]
  [Unique (Fin (finrank B E))] [Unique (Fin (finrank B F))]

instance uniqueProd {α β : Type*} [Unique α] [Unique β] : Unique (α × β) :=
  ⟨⟨(default, default)⟩, fun _ => Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩

/-- **`DetLine B E F ≃ F ⊗ E^∨`** for rank-one `E`, `F`. -/
def rankOneIso (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    DetLine B E F ≃ₗ[B] F ⊗[B] Module.Dual B E :=
  lineEquiv (genBasis eb fb) (fb.tensorProduct eb.dualBasis)

lemma rankOneIso_gen_self (eb : Basis (Fin (finrank B E)) B E)
    (fb : Basis (Fin (finrank B F)) B F) :
    rankOneIso eb fb (gen eb fb) = fb default ⊗ₜ eb.coord default := by
  rw [← genBasis_apply eb fb 0, rankOneIso, lineEquiv_apply, Basis.tensorProduct_apply,
    Basis.coe_dualBasis]
  rfl

/-- In rank one, `v = (b.det v) • b`. -/
lemma rankOne_eq_det_smul {M : Type*} [AddCommGroup M] [Module B M] [Unique (Fin (finrank B M))]
    (b v : Basis (Fin (finrank B M)) B M) (i : Fin (finrank B M)) : v i = b.det v • b i := by
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  rw [Subsingleton.elim i default]
  conv_lhs => rw [← b.sum_repr (v default)]
  rw [Fintype.sum_unique]

/-- In rank one, `v^∨ = (v.det b) • b^∨`. -/
lemma rankOne_coord_eq {M : Type*} [AddCommGroup M] [Module B M] [Unique (Fin (finrank B M))]
    (b v : Basis (Fin (finrank B M)) B M) (i : Fin (finrank B M)) :
    v.coord i = v.det b • b.coord i := by
  refine b.ext fun j => ?_
  rw [Subsingleton.elim j i, LinearMap.smul_apply, Basis.coord_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  rw [
    Subsingleton.elim i default]

/-- **Basis independence**: `rankOneIso eb fb (gen eb' fb') = fb' ⊗ eb'^∨` for every pair of
bases. -/
theorem rankOneIso_gen (eb eb' : Basis (Fin (finrank B E)) B E)
    (fb fb' : Basis (Fin (finrank B F)) B F) :
    rankOneIso eb fb (gen eb' fb') = fb' default ⊗ₜ eb'.coord default := by
  rw [gen_change eb eb' fb fb', map_smul, rankOneIso_gen_self, rankOne_eq_det_smul fb fb',
    rankOne_coord_eq eb eb', TensorProduct.smul_tmul_smul, mul_comm]

end RankOne

end ArithCoh.Infrastructure
