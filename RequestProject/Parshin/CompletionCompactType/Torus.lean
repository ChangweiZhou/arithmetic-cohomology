module
public import RequestProject.Parshin.CompletionCompactType.Correspondence
public import Mathlib.Algebra.Group.TypeTags.Basic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CompletionCompactType
noncomputable section
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- The universal invertible coordinate, with its Laurent inverse. -/
def torusCoordinate : (AddMonoidAlgebra R ℤ)ˣ where
  val := AddMonoidAlgebra.single 1 1
  inv := AddMonoidAlgebra.single (-1) 1
  val_inv := by
    change AddMonoidAlgebra.single (1 : ℤ) (1 : R) * AddMonoidAlgebra.single (-1 : ℤ) 1 = AddMonoidAlgebra.single 0 1
    rw [AddMonoidAlgebra.single_mul_single]; norm_num
  inv_val := by
    change AddMonoidAlgebra.single (-1 : ℤ) (1 : R) * AddMonoidAlgebra.single (1 : ℤ) 1 = AddMonoidAlgebra.single 0 1
    rw [AddMonoidAlgebra.single_mul_single]; norm_num

theorem torus_coordinate_pow_ne_one (m : ℕ) (hm : 0 < m) :
    (torusCoordinate (R := R))^m ≠ 1 := by
  intro h
  have hv := congrArg (fun u : (AddMonoidAlgebra R ℤ)ˣ => (u : AddMonoidAlgebra R ℤ)) h
  exact torus_multiplication_nonconstant (R := R) m hm (by simpa [torusCoordinate] using hv)

/-- A positive-rank split torus has a point over its Laurent coordinate ring
that is not killed by m, even when the coefficient ring has characteristic m. -/
theorem split_torus_witness (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    ∃ t : Additive (Fin r → (AddMonoidAlgebra R ℤ)ˣ), m • t ≠ 0 := by
  refine ⟨Additive.ofMul (fun _ => torusCoordinate), ?_⟩
  intro h
  have hmul := congrArg Additive.toMul h
  have hcoord := congrArg (fun f : Fin r → (AddMonoidAlgebra R ℤ)ˣ => f ⟨0, hr⟩) hmul
  apply torus_coordinate_pow_ne_one (R := R) m hm
  simpa only [toMul_nsmul, toMul_ofMul, toMul_zero,
    Pi.pow_apply, Pi.one_apply] using hcoord

/-- The torus obstruction evaluated on Laurent-ring points. Geometric use must
supply the actual functorial embedding and vanishing restrictions there. -/
theorem split_torus_rank_zero {J I : Type*} [AddCommGroup J] [Fintype I]
    (r m : ℕ) (hm : 0 < m) (N : I → J →+ J)
    (ι : Additive (Fin r → (AddMonoidAlgebra R ℤ)ˣ) →+ J)
    (hsum : ∀ x, ∑ i, N i x = m • x)
    (hzero : ∀ i t, N i (ι t) = 0) (hinj : Function.Injective ι) : r = 0 := by
  by_contra hr
  exact no_multiplication_witness N ι m hsum hzero hinj
    (split_torus_witness (R := R) r m (Nat.pos_of_ne_zero hr) hm)
end
end ArithCoh.Parshin.CompletionCompactType
