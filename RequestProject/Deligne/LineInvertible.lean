import RequestProject.Deligne.ProjDet
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Support

/-!
# Finite projective modules of rank one are invertible

Over an arbitrary commutative ring `R`, a finite projective `R`-module `L` of constant rank `1`
is invertible in the sense of Mathlib (`Module.Invertible`: `Lᵛ ⊗ L → R` is bijective). The
argument is global and elementary:
* `⋀² L = 0` gives `f x • y = f y • x` for `f ∈ Lᵛ` (`smul_comm_of_rank_one`);
* with a dual basis `(fⱼ, xⱼ)` and `T = ∑ fⱼ ⊗ xⱼ`, every `u ∈ Lᵛ ⊗ L` is `contract(u) • T`,
  which gives injectivity;
* `t = contract T` satisfies `(1 − t) • L = 0`, so `1 − t` lies in the annihilator, which is
  nilpotent because `L` has full support. Since `1 − t` is also idempotent, `t = 1`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]

/-- The alternating map `(x, y) ↦ f x • y − f y • x`. -/
def swapAlt (f : Module.Dual R L) : L [⋀^Fin 2]→ₗ[R] L where
  toFun v := f (v 0) • v 1 - f (v 1) • v 0
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp <;> module
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [smul_sub, smul_smul, mul_comm]
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    fin_cases i <;> fin_cases j <;> simp_all

variable [Module.Finite R L] [Module.Projective R L]

/-- **In rank one, `f x • y = f y • x`**, because `⋀² L = 0`. -/
theorem smul_comm_of_rank_one (hL : HasRank (R := R) L 1) (f : Module.Dual R L) (x y : L) :
    f x • y = f y • x := by
  have hs := subsingleton_exteriorPower_of_lt L hL (show 1 < 2 by omega)
  have h := congrArg (exteriorPower.alternatingMapLinearEquiv (swapAlt f))
    (Subsingleton.elim (exteriorPower.ιMulti R 2 ![x, y]) 0)
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h
  have : f x • y - f y • x = 0 := by simpa [swapAlt] using h
  exact sub_eq_zero.mp this

/-- The functional version: `f y • g = g y • f`. -/
theorem smul_dual_comm_of_rank_one (hL : HasRank (R := R) L 1) (f g : Module.Dual R L) (y : L) :
    f y • g = g y • f := by
  ext x
  have := congrArg f (smul_comm_of_rank_one hL g x y)
  simp only [map_smul, smul_eq_mul] at this
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm (f y), this, mul_comm]

/-- The annihilator of a module of constant rank `1` is nil. -/
theorem isNilpotent_of_smul_eq_zero (hL : HasRank (R := R) L 1) {r : R} (hr : ∀ x : L, r • x = 0) :
    IsNilpotent r := by
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  have hp : (⟨J, hJ⟩ : PrimeSpectrum R) ∈ Module.support R L := by
    rw [← rankAtStalk_pos_iff_mem_support, hL]; omega
  have hann : r ∈ Module.annihilator R L := Module.mem_annihilator.mpr hr
  exact Module.annihilator_le_of_mem_support hp hann

/-- **A finite projective module of constant rank one is invertible.** -/
theorem invertible_of_hasRank_one (hL : HasRank (R := R) L 1) : Module.Invertible R L := by
  obtain ⟨n, F, G, -, -, hFG⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
  -- the dual basis
  let fj : Fin n → Module.Dual R L := fun j => LinearMap.proj j ∘ₗ G
  let xj : Fin n → L := fun j => F (Pi.single j 1)
  have hdb : ∀ x, x = ∑ j, fj j x • xj j := by
    intro x
    conv_lhs => rw [← LinearMap.id_apply (R := R) x, ← hFG, LinearMap.comp_apply,
      pi_eq_sum_univ (G x)]
    simp only [map_sum, map_smul, fj, xj, LinearMap.comp_apply, LinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  let T : Module.Dual R L ⊗[R] L := ∑ j, fj j ⊗ₜ xj j
  -- every element is `contract(u) • T`
  have hT : ∀ u : Module.Dual R L ⊗[R] L, u = contractLeft R L u • T := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul g y =>
      rw [contractLeft_apply]
      conv_lhs => rw [hdb y]
      simp only [T, tmul_sum, Finset.smul_sum, tmul_smul, ← smul_tmul']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_tmul', smul_dual_comm_of_rank_one hL (fj j) g y, smul_tmul']
    | add u v hu hv => rw [map_add, add_smul, ← hu, ← hv]
  refine ⟨⟨fun u v huv => ?_, fun r => ?_⟩⟩
  · rw [hT u, hT v, huv]
  · -- `t = contract T` equals `1`
    set t := contractLeft R L T
    have htt : t * t = t := by
      have := congrArg (contractLeft R L) (hT T)
      rw [map_smul, smul_eq_mul] at this
      exact this.symm
    have hann : ∀ x : L, (1 - t) • x = 0 := by
      intro x
      have : t • x = x := by
        have ht : t = ∑ j, fj j (xj j) := by simp [t, T, map_sum, contractLeft_apply]
        rw [ht, Finset.sum_smul]
        conv_rhs => rw [hdb x]
        exact Finset.sum_congr rfl fun j _ => smul_comm_of_rank_one hL (fj j) (xj j) x
      rw [sub_smul, one_smul, this, sub_self]
    have hid : IsIdempotentElem (1 - t) := by
      unfold IsIdempotentElem; rw [sub_mul, one_mul, mul_sub, mul_one, htt]; ring
    have h1 : 1 - t = 0 := hid.eq_zero_of_isNilpotent (isNilpotent_of_smul_eq_zero hL hann)
    refine ⟨r • T, ?_⟩
    rw [map_smul, smul_eq_mul]
    change r * t = r
    rw [show t = 1 by linear_combination -h1, mul_one]

end ArithCoh.Deligne
