module

public import RequestProject.DRR.ModuleDet
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# CUBE-H6 (b): multiplicativity of the finite norm on invertible modules

Let `R` be a Dedekind domain with fraction field `K` and `B` a commutative `R`-algebra that is
finite as an `R`-module. For a `B`-module `P` that is finite over `R` put

`N_{B/R}(P) = Det_R(P) · Det_R(B)⁻¹ ∈ Pic R`  (`normClass`),

with `Det_R = modDet` the determinant class of a finitely generated `R`-module. For `B = H⁰(D, 𝒪_D)`
and `P = H⁰(D, L)` this is the finite-flat norm line `normLineClass` of CUBE-H3.

* `exists_ideal_of_invertible`: an invertible `B`-module is isomorphic to an ideal `J ⊆ B` that
  contains a nonzero element of `R`. `B` is Noetherian, so Mathlib represents the module by an ideal.
  The ideal is faithful, hence contains a non-zero-divisor `x`. A monic equation of `x` over `R`
  then puts a nonzero coefficient into `J`.
* `isArtinianRing_quotient`: then `B ⧸ J` is Artinian: every prime lies over a nonzero, hence
  maximal, prime of `R`, and `B` is integral over `R`.
* **`modDet_tensor_mul`.** For invertible `B`-modules `P`, `Q`:
  `Det_R(P ⊗_B Q) · Det_R(B) = Det_R(P) · Det_R(Q)`.
  Take `Q ≅ J` as above and tensor `0 → J → B → B ⧸ J → 0` with the flat module `P`. Since
  `Pic(B ⧸ J)` is trivial, `P ⊗_B (B ⧸ J) ≅ B ⧸ J`. Both sequences then share the cokernel class
  `Det_R(B ⧸ J)`.
* `normClass_tensor`: `N_{B/R}(P ⊗_B Q) = N_{B/R}(P) · N_{B/R}(Q)`, and `normClass_self`:
  `N_{B/R}(B) = 1`.

No flatness of `B` over `R` is needed here. Flatness enters only through the projectivity of the
modules `H⁰(D, L)` (CUBE-H3 (b)).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

universe u

/-- A finite algebra over a Noetherian ring is a Noetherian ring. -/
theorem isNoetherianRing_of_finite (R : Type u) [CommRing R] [IsNoetherianRing R] (B : Type u)
    [CommRing B] [Algebra R B] [Module.Finite R B] : IsNoetherianRing B :=
  isNoetherian_of_tower R inferInstance

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  {B : Type u} [CommRing B] [Algebra R B] [Module.Finite R B]

include R in
/-- **An invertible module is an ideal meeting `R`.** Every invertible `B`-module is isomorphic to
an ideal `J ⊆ B` containing the image of some nonzero `r ∈ R`. -/
theorem exists_ideal_of_invertible (Q : Type u) [AddCommGroup Q] [Module B Q]
    [Module.Invertible B Q] :
    ∃ (J : Ideal B) (r : R), r ≠ 0 ∧ algebraMap R B r ∈ J ∧ Nonempty (Q ≃ₗ[B] J) := by
  haveI : IsNoetherianRing B := isNoetherianRing_of_finite R B
  obtain ⟨J, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal B Q
  haveI : Module.Invertible B J := Module.Invertible.congr e
  obtain ⟨x, hxJ, hx⟩ := Ideal.nonempty_inter_nonZeroDivisors_of_faithfulSMul (I := J)
  obtain ⟨p, hpmonic, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) x
  obtain ⟨i, hi, hmem⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_non_zero_divisor_root_mem
    (f := algebraMap R B) (I := J) (fun {y} hy => (mem_nonZeroDivisors_iff.mp hx).2 y hy) hxJ
    hpmonic.ne_zero hp
  exact ⟨J, p.coeff i, hi, hmem, ⟨e⟩⟩

/-- **Quotients by ideals meeting `R` are Artinian.** If `J ⊆ B` contains the image of a nonzero
`r ∈ R`, every prime of `B ⧸ J` lies over a nonzero, hence maximal, prime of the Dedekind domain
`R`; it is maximal because `B ⧸ J` is integral over `R`. -/
theorem isArtinianRing_quotient (J : Ideal B) {r : R} (hr : r ≠ 0) (hrJ : algebraMap R B r ∈ J) :
    IsArtinianRing (B ⧸ J) := by
  haveI : IsNoetherianRing B := isNoetherianRing_of_finite R B
  have : Ring.KrullDimLE 0 (B ⧸ J) := Ring.krullDimLE_zero_iff.mpr fun 𝔓 h𝔓 ↦
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R) _ <| by
      refine Ideal.IsPrime.isMaximal (h𝔓.comap _) fun hbot => hr ?_
      have hmem : r ∈ 𝔓.comap (algebraMap R (B ⧸ J)) := by
        rw [Ideal.mem_comap, ← Ideal.Quotient.mk_algebraMap,
          Ideal.Quotient.eq_zero_iff_mem.mpr hrJ]
        exact 𝔓.zero_mem
      rw [hbot] at hmem
      exact (Submodule.mem_bot R).mp hmem
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- Over an Artinian quotient `B ⧸ J`, an invertible module becomes free of rank one:
`Pic(B ⧸ J)` is trivial because `B ⧸ J` has finitely many maximal ideals. -/
theorem nonempty_quotient_tensor_equiv (J : Ideal B) [IsArtinianRing (B ⧸ J)] (P : Type u)
    [AddCommGroup P] [Module B P] [Module.Invertible B P] :
    Nonempty ((B ⧸ J) ⊗[B] P ≃ₗ[B ⧸ J] (B ⧸ J)) :=
  Module.Invertible.free_iff_linearEquiv.mp inferInstance

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Multiplicativity of the finite norm, class level.** For invertible `B`-modules `P`, `Q`,

`Det_R(P ⊗_B Q) · Det_R(B) = Det_R(P) · Det_R(Q)` in `Pic R`. -/
theorem modDet_tensor_mul (P Q : Type u) [AddCommGroup P] [Module B P] [Module R P]
    [IsScalarTower R B P] [Module.Invertible B P] [AddCommGroup Q] [Module B Q] [Module R Q]
    [IsScalarTower R B Q] [Module.Invertible B Q] [Module.Finite R P] [Module.Finite R Q]
    [Module.Finite R (P ⊗[B] Q)] :
    modDet (R := R) K (P ⊗[B] Q) * modDet (R := R) K B =
      modDet (R := R) K P * modDet (R := R) K Q := by
  haveI : IsNoetherianRing B := isNoetherianRing_of_finite R B
  obtain ⟨J, r, hr, hrJ, ⟨e⟩⟩ := exists_ideal_of_invertible (R := R) (B := B) Q
  haveI := isArtinianRing_quotient J hr hrJ
  obtain ⟨f⟩ := nonempty_quotient_tensor_equiv J P
  haveI : Module.Finite R J := Module.Finite.trans B J
  haveI : Module.Finite R (B ⧸ J) := Module.Finite.trans B (B ⧸ J)
  haveI : Module.Finite R (P ⊗[B] J) := Module.Finite.trans B (P ⊗[B] J)
  haveI : Module.Finite R (P ⊗[B] B) := Module.Finite.trans B (P ⊗[B] B)
  haveI : Module.Finite R (P ⊗[B] (B ⧸ J)) := Module.Finite.trans B (P ⊗[B] (B ⧸ J))
  -- `0 → J → B → B ⧸ J → 0`
  have h1 : modDet (R := R) K B = modDet (R := R) K J * modDet (R := R) K (B ⧸ J) :=
    modDet_exact K (J.subtype.restrictScalars R) (J.mkQ.restrictScalars R)
      Subtype.val_injective (Submodule.mkQ_surjective J) (LinearMap.exact_subtype_mkQ J)
  -- the same sequence tensored with the flat module `P`
  have h2 : modDet (R := R) K (P ⊗[B] B) =
      modDet (R := R) K (P ⊗[B] J) * modDet (R := R) K (P ⊗[B] (B ⧸ J)) :=
    modDet_exact K ((J.subtype.lTensor P).restrictScalars R)
      ((J.mkQ.lTensor P).restrictScalars R)
      (Module.Flat.lTensor_preserves_injective_linearMap J.subtype Subtype.val_injective)
      (LinearMap.lTensor_surjective P (Submodule.mkQ_surjective J))
      (lTensor_exact P (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J))
  have h3 : modDet (R := R) K (P ⊗[B] B) = modDet (R := R) K P :=
    modDet_congr K ((TensorProduct.rid B P).restrictScalars R)
  have h4 : modDet (R := R) K (P ⊗[B] (B ⧸ J)) = modDet (R := R) K (B ⧸ J) :=
    modDet_congr K (((TensorProduct.comm B P (B ⧸ J)).restrictScalars R).trans
      (f.restrictScalars R))
  have h5 : modDet (R := R) K (P ⊗[B] Q) = modDet (R := R) K (P ⊗[B] J) :=
    modDet_congr K ((e.lTensor P).restrictScalars R)
  have h6 : modDet (R := R) K Q = modDet (R := R) K J :=
    modDet_congr K (e.restrictScalars R)
  rw [h5, h6, h1, ← h3, h2, h4]
  rw [mul_comm (modDet (R := R) K J), ← mul_assoc,
    mul_right_comm _ (modDet (R := R) K (B ⧸ J))]

variable (R B) in
/-- **The finite norm class** `N_{B/R}(P) = Det_R(P) · Det_R(B)⁻¹ ∈ Pic R` of a `B`-module `P`
that is finite over `R`. -/
def normClass (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] : CommRing.Pic R :=
  modDet (R := R) K P * (modDet (R := R) K B)⁻¹

/-- The norm class only depends on `P` up to `R`-linear isomorphism. -/
theorem normClass_congr {P P' : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup P'] [Module R P'] [Module.Finite R P'] (e : P ≃ₗ[R] P') :
    normClass R B K P = normClass R B K P' := by
  rw [normClass, normClass, modDet_congr K e]

/-- `N_{B/R}(B) = 1`. -/
theorem normClass_self : normClass R B K B = 1 := mul_inv_cancel _

/-- **`N_{B/R}` is multiplicative on invertible modules:**
`N_{B/R}(P ⊗_B Q) = N_{B/R}(P) · N_{B/R}(Q)`. -/
theorem normClass_tensor (P Q : Type u) [AddCommGroup P] [Module B P] [Module R P]
    [IsScalarTower R B P] [Module.Invertible B P] [AddCommGroup Q] [Module B Q] [Module R Q]
    [IsScalarTower R B Q] [Module.Invertible B Q] [Module.Finite R P] [Module.Finite R Q]
    [Module.Finite R (P ⊗[B] Q)] :
    normClass R B K (P ⊗[B] Q) = normClass R B K P * normClass R B K Q := by
  have h := modDet_tensor_mul (R := R) (B := B) K P Q
  unfold normClass
  apply Additive.ofMul.injective
  have h' : Additive.ofMul (modDet (R := R) K (P ⊗[B] Q)) = Additive.ofMul (modDet (R := R) K P) +
      Additive.ofMul (modDet (R := R) K Q) - Additive.ofMul (modDet (R := R) K B) := by
    rw [eq_sub_iff_add_eq, ← ofMul_mul, h, ofMul_mul]
  simp only [ofMul_mul, ofMul_inv]
  rw [h']
  abel

end ArithCoh.DRR.Divisor
