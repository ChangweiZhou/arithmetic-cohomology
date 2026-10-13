module

public import RequestProject.DRR.InsertionMaps.RowFiltrationCore

/-! Exact original full integral determinant-map filtration identity. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

section Rows
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

@[simp] theorem rowDeterminantMap_tmul_coordinate
    (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
    (c : IntegralDeterminantData R K C) (P : ExactRow R A B C)
    (s : P.Section) (x : (a.lattice : Submodule R K))
    (y : (c.lattice : Submodule R K)) :
    (rowDeterminantMap a b c P s (x ⊗ₜ[R] y) : K) =
      rowScalar a b c P s * ((x : K) * (y : K)) := rfl

/-- Equality of the actual determinant-module maps for the four exact rows.
The result holds on the full tensor product, not only on chosen generators. -/
theorem rowDeterminantMap_filtration
    (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
    (c : IntegralDeterminantData R K C) (d : IntegralDeterminantData R K D)
    (e : IntegralDeterminantData R K E) (f : IntegralDeterminantData R K F)
    {P : ExactRow R A B C} {Q : ExactRow R B D E}
    {U : ExactRow R C F E} {V : ExactRow R A D F}
    (H : FiltrationSquare P Q U V)
    (s : P.Section) (t : Q.Section) (r : U.Section) (w : V.Section) :
    ((rowDeterminantMap a b c P s).rTensor (e.lattice : Submodule R K)).trans
        (rowDeterminantMap b d e Q t) =
      (TensorProduct.assoc R (a.lattice : Submodule R K) (c.lattice : Submodule R K)
        (e.lattice : Submodule R K)).trans
        (((rowDeterminantMap c f e U r).lTensor (a.lattice : Submodule R K)).trans
          (rowDeterminantMap a d f V w)) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_threefold
  intro x y z
  apply Subtype.ext
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.rTensor_tmul, LinearEquiv.lTensor_tmul, TensorProduct.assoc_tmul,
    rowDeterminantMap_tmul_coordinate]
  calc
    _ = (rowScalar b d e Q t * rowScalar a b c P s) * ((x : K) * y * z) := by ring
    _ = _ := by rw [rowScalar_filtration a b c d e f H s t r w]; ring

end Rows

end ArithCoh.DRR.InsertionMaps
