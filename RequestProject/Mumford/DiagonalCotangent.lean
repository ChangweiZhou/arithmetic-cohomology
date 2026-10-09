module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Actual diagonal conormal action under factor interchange

For an affine scheme `Spec S` over `Spec R`, the diagonal ideal is the
kernel of multiplication `S tensor_R S -> S`. Factor interchange preserves
this actual ideal and induces minus the identity on its actual conormal
module `I/I^2 = Omega(S/R)`. This is the local equivariant input to the
curve-diagonal fixed-point construction; no determinant or Mumford map is
assumed or constructed here.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The actual automorphism interchanging the two affine factors. -/
def diagonalSwap : S ⊗[R] S ≃ₐ[R] S ⊗[R] S :=
  Algebra.TensorProduct.comm R S S

@[simp] theorem diagonalSwap_tmul (s t : S) :
    diagonalSwap R S (s ⊗ₜ[R] t) = t ⊗ₜ[R] s := rfl

@[simp] theorem diagonalSwap_twice (x : S ⊗[R] S) :
    diagonalSwap R S (diagonalSwap R S x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s t => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The structure map of the diagonal is invariant under the swap. -/
theorem diagonalSwap_lmul (x : S ⊗[R] S) :
    Algebra.TensorProduct.lmul' R (diagonalSwap R S x) =
      Algebra.TensorProduct.lmul' R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s t => simp only [diagonalSwap_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The affine diagonal ideal is preserved; this is an actual kernel calculation. -/
theorem diagonalSwap_mem {x : S ⊗[R] S} (hx : x ∈ KaehlerDifferential.ideal R S) :
    diagonalSwap R S x ∈ KaehlerDifferential.ideal R S := by
  change Algebra.TensorProduct.lmul' R (diagonalSwap R S x) = 0
  rw [diagonalSwap_lmul]
  exact hx

/-- On the diagonal ideal, interchange is negation modulo its actual square. -/
theorem diagonalSwap_add_mem_square {x : S ⊗[R] S}
    (hx : x ∈ KaehlerDifferential.ideal R S) :
    diagonalSwap R S x + x ∈ (KaehlerDifferential.ideal R S) ^ 2 := by
  have hs : x ∈ Submodule.span S
      (Set.range fun s : S => (1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) := by
    rwa [KaehlerDifferential.submodule_span_range_eq_ideal]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨s, rfl⟩
    have hzero : diagonalSwap R S ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) +
        ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] (1 : S)) = 0 := by
      rw [map_sub, diagonalSwap_tmul, diagonalSwap_tmul]
      abel
    rw [hzero]
    exact Ideal.zero_mem _
  · simp only [map_zero, add_zero]
    exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, add_add_add_comm]
    exact Ideal.add_mem _ hx hy
  · intro s x hx hxsum
    have hxI : x ∈ KaehlerDifferential.ideal R S := by
      rwa [KaehlerDifferential.submodule_span_range_eq_ideal] at hx
    have hds : s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s ∈
        KaehlerDifferential.ideal R S := by
      simpa only [neg_sub] using
        (KaehlerDifferential.ideal R S).neg_mem
          (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R s)
    have heq : diagonalSwap R S (s • x) + s • x =
        ((1 : S) ⊗ₜ[R] s) * (diagonalSwap R S x + x) +
        (s ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] s) * x := by
      simp only [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, diagonalSwap, map_mul,
        Algebra.TensorProduct.comm_tmul, RingHom.id_apply]
      ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxsum)
      (by simpa only [pow_two] using Submodule.mul_mem_mul hds hxI)

/-- The map on `I/I^2` is induced by the factor swap, not postulated as negation. -/
def diagonalCotangentSwap : KaehlerDifferential R S →ₗ[R] KaehlerDifferential R S :=
  Ideal.mapCotangent (KaehlerDifferential.ideal R S) (KaehlerDifferential.ideal R S)
    (diagonalSwap R S).toAlgHom (fun _ hx => diagonalSwap_mem R S hx)

/-- The induced map is exactly minus the identity on the actual conormal module. -/
theorem diagonalCotangentSwap_apply (eta : KaehlerDifferential R S) :
    diagonalCotangentSwap R S eta = -eta := by
  obtain ⟨x, rfl⟩ := (KaehlerDifferential.ideal R S).toCotangent_surjective eta
  change (KaehlerDifferential.ideal R S).toCotangent
      ⟨diagonalSwap R S x, diagonalSwap_mem R S x.2⟩ =
    -(KaehlerDifferential.ideal R S).toCotangent x
  rw [← map_neg, Ideal.toCotangent_eq]
  simpa only [Submodule.coe_neg, sub_neg_eq_add] using
    diagonalSwap_add_mem_square R S x.2

/-- On the diagonal the semilinear factor swap becomes an `S`-linear map. -/
def diagonalCotangentSwapLinear :
    KaehlerDifferential R S →ₗ[S] KaehlerDifferential R S where
  toFun := diagonalCotangentSwap R S
  map_add' := (diagonalCotangentSwap R S).map_add
  map_smul' s eta := by
    simp only [diagonalCotangentSwap_apply, smul_neg, RingHom.id_apply]

theorem diagonalCotangentSwapLinear_eq_neg :
    diagonalCotangentSwapLinear R S = -(LinearMap.id :
      KaehlerDifferential R S →ₗ[S] KaehlerDifferential R S) := by
  apply LinearMap.ext
  intro eta
  exact diagonalCotangentSwap_apply R S eta

end ArithCoh.Mumford
