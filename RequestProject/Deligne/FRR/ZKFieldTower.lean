import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Algebraic.Integral
import RequestProject.Deligne.FRR.ZDualLattice

/-! # Row Z15 `hdual` (R1'): `K(X)` over `K(x)` from a chart ring finite over `K[x]` (worker wF1)

Pure algebra. `K ⊆ F` fields, `A ⊆ F` a `K`-subalgebra with `F = Frac A` (`hfrac`: every `f` is `a / b`),
`x ∈ A`, `A` finite over `K[X]` acting through `x` (`frrZKPolyAlg`). On the generic fibre: `F = K(X)`,
`A = A₀ = K·Γ(V₀)` (`ZKSecField`), `x` the chart coordinate.
* `frrZK_isIntegral_adjoin`: elements of `A` are integral over `K(x) = K⟮x⟯`;
* **`frrZK_finiteDimensional`**: `[F : K(x)] < ∞` (`F = K(x)(generators of A)`);
* **`frrZK_transcendental`**: `x` is transcendental over `K` if some `f ∈ F` is (else `F/K` finite);
* `frrZK_isSeparable`: `F/K(x)` separable in characteristic `0`;
* `frrZKUnit` (`x` as a unit of `K(x)`), `frrZKUnit_transcendental`, **`frrZKUnit_hfrac`**: `E = K(x)` is
  the fraction field of `K[x]` in the form `hfrac` of `zd_lattice_model_exists`;
* **`frrZK_exists_transcendental_of_local`**: a local `K`-subalgebra `O ⊆ F` that is not a field has a
  transcendental element (a nonzero `π ∈ 𝔪_O`; algebraic `π` has `π⁻¹ ∈ K[π] ⊆ O`).
-/

noncomputable section
set_option autoImplicit false
open Polynomial IntermediateField

namespace ArithCoh.Deligne.FRR
universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/-- `K[X]` acting on a `K`-subalgebra through one of its elements. -/
abbrev frrZKPolyAlg (A : Subalgebra K F) (x : A) : Algebra K[X] A := (aeval x).toAlgebra

theorem frrZK_coe_aeval (A : Subalgebra K F) (x : A) (p : K[X]) :
    ((aeval x p : A) : F) = aeval (x : F) p :=
  (Polynomial.aeval_algHom_apply A.val x p).symm

theorem frrZK_coe_aeval_adjoin (y : F) (p : K[X]) :
    ((aeval (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) p : K⟮y⟯) : F) = aeval y p :=
  (Polynomial.aeval_algHom_apply (K⟮y⟯).val (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) p).symm

variable (A : Subalgebra K F) (x : A)

/-- Elements of a `K[x]`-finite `A` are integral over `K(x)`. -/
theorem frrZK_isIntegral_adjoin (hfin : letI := frrZKPolyAlg A x; Module.Finite K[X] A) (a : A) :
    IsIntegral K⟮(x : F)⟯ (a : F) := by
  letI := frrZKPolyAlg A x
  obtain ⟨p, hp, hev⟩ := IsIntegral.of_finite K[X] a
  let φ : K[X] →+* K⟮(x : F)⟯ := (aeval (⟨(x : F), mem_adjoin_simple_self K (x : F)⟩ : K⟮(x : F)⟯)).toRingHom
  refine ⟨p.map φ, hp.map φ, ?_⟩
  have hcomp : (algebraMap K⟮(x : F)⟯ F).comp φ = A.val.toRingHom.comp (algebraMap K[X] A) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      change _ = ((aeval x (C c) : A) : F)
      rw [aeval_C]; rfl
    · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      change _ = ((aeval x X : A) : F)
      rw [aeval_X]; rfl
  have h2 := Polynomial.hom_eval₂ p (algebraMap K[X] A) A.val.toRingHom a
  rw [hev, map_zero] at h2
  rw [eval₂_map, hcomp]
  exact h2.symm

variable (hfin : letI := frrZKPolyAlg A x; Module.Finite K[X] A)
  (hfrac : ∀ f : F, ∃ a ∈ A, ∃ b ∈ A, f = a / b)

include hfin hfrac in
/-- **`K(X)` is finite over `K(x)`** when `K(X) = Frac A` and `A` is finite over `K[x]`. -/
theorem frrZK_finiteDimensional : FiniteDimensional K⟮(x : F)⟯ F := by
  letI := frrZKPolyAlg A x
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := K[X]) (M := A)
  set M := IntermediateField.adjoin K⟮(x : F)⟯ (Set.range fun i => (g i : F))
  haveI : FiniteDimensional K⟮(x : F)⟯ M := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i, rfl⟩; exact frrZK_isIntegral_adjoin A x hfin (g i))
  have hA : ∀ a : A, (a : F) ∈ M := fun a => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K[X]).mp (hg ▸ Submodule.mem_top (x := a))
    rw [← hc, AddSubmonoidClass.coe_finset_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    change ((aeval x (c i) : A) : F) ∈ M
    rw [frrZK_coe_aeval, ← frrZK_coe_aeval_adjoin]
    exact M.algebraMap_mem _
  have htop : M = ⊤ := eq_top_iff.mpr fun f _ => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfrac f
    exact div_mem (hA ⟨a, ha⟩) (hA ⟨b, hb⟩)
  haveI : FiniteDimensional K⟮(x : F)⟯ (⊤ : IntermediateField K⟮(x : F)⟯ F) := htop ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

include hfin hfrac in
/-- **`x` is transcendental over `K`** as soon as `K(X)` is not algebraic over `K`. -/
theorem frrZK_transcendental (htr : ∃ f : F, Transcendental K f) : Transcendental K (x : F) := by
  intro halg
  haveI := frrZK_finiteDimensional A x hfin hfrac
  haveI : FiniteDimensional K K⟮(x : F)⟯ := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  haveI : FiniteDimensional K F := Module.Finite.trans K⟮(x : F)⟯ F
  obtain ⟨f, hf⟩ := htr
  exact hf (Algebra.IsAlgebraic.isAlgebraic f)

include hfin hfrac in
/-- In characteristic `0`, `K(X)/K(x)` is separable. -/
theorem frrZK_isSeparable [CharZero K] : Algebra.IsSeparable K⟮(x : F)⟯ F := by
  haveI := frrZK_finiteDimensional A x hfin hfrac
  haveI : CharZero K⟮(x : F)⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  infer_instance

/-- `x` as a unit of `K(x)`. -/
def frrZKUnit (y : F) (hy : Transcendental K y) : (K⟮y⟯)ˣ :=
  Units.mk0 ⟨y, mem_adjoin_simple_self K y⟩ fun h => hy (by
    rw [Subtype.ext_iff] at h; rw [show y = 0 from h]; exact isAlgebraic_zero)

theorem frrZKUnit_coe (y : F) (hy : Transcendental K y) :
    ((frrZKUnit y hy : K⟮y⟯) : F) = y := rfl

theorem frrZKUnit_transcendental (y : F) (hy : Transcendental K y) :
    Transcendental K ((frrZKUnit y hy : K⟮y⟯) : K⟮y⟯) := by
  rw [← transcendental_algebraMap_iff (algebraMap K⟮y⟯ F).injective]
  exact hy

/-- **`E = K(x)` is the fraction field of `K[x]`** in the form `hfrac` of `zd_lattice_model_exists`. -/
theorem frrZKUnit_hfrac (y : F) (hy : Transcendental K y) (e : K⟮y⟯) :
    ∃ p q : K[X], zdφ0 K (frrZKUnit y hy) q ≠ 0 ∧ e * zdφ0 K (frrZKUnit y hy) q = zdφ0 K (frrZKUnit y hy) p := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K (e : F)).mp e.2
  have hφ : ∀ p : K[X], ((zdφ0 K (frrZKUnit y hy) p : K⟮y⟯) : F) = aeval y p := fun p =>
    frrZK_coe_aeval_adjoin y p
  by_cases hs : aeval y s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hs, div_zero] at hrs
    have he : e = 0 := Subtype.ext hrs
    rw [map_zero, he, zero_mul]
  · refine ⟨r, s, fun h => hs (by rw [← hφ, h]; rfl), Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, hφ, hφ, hrs, div_mul_cancel₀ _ hs]

/-- **A local subring that is not a field gives a transcendental element**: a nonzero element `π` of the
maximal ideal of a local `K`-subalgebra `O ⊆ F` is transcendental over `K` (an algebraic `π` would have
its inverse in `K[π] ⊆ O`). Used with `O = O_{X,y}` a DVR at a closed point of `X_K`. -/
theorem frrZK_exists_transcendental_of_local (O : Subalgebra K F) [IsLocalRing O]
    (hO : ¬ IsField O) : ∃ f : F, Transcendental K f := by
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hO ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h))
  refine ⟨(π : F), fun halg => ?_⟩
  have hinv := O.inv_mem_of_algebraic halg
  have hu : IsUnit π := by
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : O) (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ fun h => hπ0 (Subtype.ext h)
  exact (IsLocalRing.mem_maximalIdeal π).mp hπm hu

end ArithCoh.Deligne.FRR
