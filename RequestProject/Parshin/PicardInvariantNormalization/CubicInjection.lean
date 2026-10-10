import RequestProject.Parshin.PicardInvariantNormalization.GradedNormality
import RequestProject.Parshin.PicardToricIntegration.CompletedChart
import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
open ArithCoh.Parshin.FermatTameNormalization

/-- Projection onto distinct grading components separates a finite sum. -/
theorem distinct_homogeneous_sum {I S J : Type*} [AddMonoid I] [DecidableEq I]
    [CommRing S] [Fintype J] [DecidableEq J]
    (G : I → AddSubgroup S) [GradedRing G] (k : J → I)
    (hk : Function.Injective k) (v : J → S) (hv : ∀ i, v i ∈ G (k i))
    (h : ∑ i, v i = 0) : ∀ i, v i = 0 := by
  intro i
  have hh := congrArg (GradedRing.proj G (k i)) h
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hh
  · simpa only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same G (hv i)] using hh
  · intro j _ hji
    exact DirectSum.decompose_of_mem_ne G (hv j) (fun he => hji (hk he))
  · simp

/-- A monic cubic cover injects into a graded domain via its three distinct
characters. No source-domain or source-torsion-freeness hypothesis is needed. -/
theorem cubic_map_injective {B T : Type*} [CommRing B] [Nontrivial B]
    [CommRing T] [IsDomain T] (G : ZMod 3 → AddSubgroup T) [GradedRing G]
    (f : B →+* T) (hf : Function.Injective f) (hbase : ∀ b, f b ∈ G 0)
    (c : B) (y : T) (hy : y ∈ G 2) (hyn : y ≠ 0)
    (j : KummerAlgebra B 3 c →+* T)
    (hjbase : ∀ b, j (algebraMap B _ b) = f b)
    (hjroot : j (kummerRoot B 3 c) = y) : Function.Injective j := by
  let basis := kummerBasis B 3 c (by decide)
  let k : Fin 3 → ZMod 3 := fun i => i.val • (2 : ZMod 3)
  have hk : Function.Injective k := by decide
  apply (injective_iff_map_eq_zero j).mpr
  intro x hx
  let v : Fin 3 → T := fun i => f (basis.repr x i) * y^i.val
  have hv : ∀ i, v i ∈ G (k i) := by
    intro i
    simpa [v,k] using SetLike.GradedMul.mul_mem (hbase (basis.repr x i))
      (SetLike.pow_mem_graded i.val hy)
  have hsum : ∑ i, v i = 0 := by
    have hh := congrArg j (basis.sum_repr x)
    simp only [map_sum, Algebra.smul_def, map_mul, hjbase,
      basis, kummerBasis_apply, map_pow, hjroot] at hh
    exact hh.trans hx
  have hz := distinct_homogeneous_sum G k hk v hv hsum
  apply basis.repr.injective
  ext i
  have hc : f (basis.repr x i) = 0 :=
    (mul_eq_zero.mp (hz i)).resolve_right (pow_ne_zero _ hyn)
  simpa using hf (hc.trans (map_zero f).symm)
end ArithCoh.Parshin.PicardInvariantNormalization
