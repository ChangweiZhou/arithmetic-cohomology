import RequestProject.Infrastructure.DetLine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant line of `E → F` with cokernel of rank one

General infrastructure, over any nontrivial commutative ring `A`. Let `d : E → F` and
`p : F → Q` satisfy `p ∘ d = 0`, with `E` free of rank one and `F` free of rank two. Call a pair of
bases `(e, f)` **adapted** if `f₀ = d(e₀)`. Then the map

  `detCoker : DetLine E F → Q`,  `gen e f ↦ p(f₁)`,

does not depend on the adapted pair (`detCoker_gen`). It is the determinant of the exact sequence
`0 → E → F → Q → 0`. Only `p ∘ d = 0` is needed for the formula; when `p(f₁)` generates `Q` it is
an isomorphism of lines.
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable {A : Type*} [CommRing A] [Nontrivial A]
variable {E F Q : Type*} [AddCommGroup E] [Module A E] [AddCommGroup F] [Module A F]
  [AddCommGroup Q] [Module A Q]

/-- The index `0` of a rank-one basis. -/
def iE (hE : finrank A E = 1) : Fin (finrank A E) := Fin.cast hE.symm 0
/-- The index `0` of a rank-two basis. -/
def iF0 (hF : finrank A F = 2) : Fin (finrank A F) := Fin.cast hF.symm 0
/-- The index `1` of a rank-two basis. -/
def iF1 (hF : finrank A F = 2) : Fin (finrank A F) := Fin.cast hF.symm 1

lemma det_rank_one {M : Type*} [AddCommGroup M] [Module A M] {m : ℕ} (hm : m = 1)
    (b b' : Basis (Fin m) A M) :
    b.det b' = b.repr (b' (Fin.cast hm.symm 0)) (Fin.cast hm.symm 0) := by
  subst hm
  rw [Basis.det_apply, Matrix.det_unique]
  rfl

lemma det_rank_two {M : Type*} [AddCommGroup M] [Module A M] {m : ℕ} (hm : m = 2)
    (b b' : Basis (Fin m) A M) :
    b.det b' = b.repr (b' (Fin.cast hm.symm 0)) (Fin.cast hm.symm 0) *
        b.repr (b' (Fin.cast hm.symm 1)) (Fin.cast hm.symm 1) -
      b.repr (b' (Fin.cast hm.symm 1)) (Fin.cast hm.symm 0) *
        b.repr (b' (Fin.cast hm.symm 0)) (Fin.cast hm.symm 1) := by
  subst hm
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

variable (d : E →ₗ[A] F) (p : F →ₗ[A] Q)

/-- The map `gen e f ↦ p(f₁)` attached to one pair of bases. -/
def detCoker (hF : finrank A F = 2) (e : Basis (Fin (finrank A E)) A E)
    (fb : Basis (Fin (finrank A F)) A F) : DetLine A E F →ₗ[A] Q :=
  LinearMap.smulRight (coeff e fb) (p (fb (iF1 hF)))

/-- **`detCoker` does not depend on the adapted pair of bases**: for every adapted `(e₂, f₂)`,
`gen e₂ f₂ ↦ p(f₂₁)`. -/
theorem detCoker_gen (hpd : p ∘ₗ d = 0) (hE : finrank A E = 1) (hF : finrank A F = 2)
    (e : Basis (Fin (finrank A E)) A E) (fb : Basis (Fin (finrank A F)) A F)
    (ha : fb (iF0 hF) = d (e (iE hE)))
    (e₂ : Basis (Fin (finrank A E)) A E) (fb₂ : Basis (Fin (finrank A F)) A F)
    (ha₂ : fb₂ (iF0 hF) = d (e₂ (iE hE))) :
    detCoker p hF e fb (gen e₂ fb₂) = p (fb₂ (iF1 hF)) := by
  have hc := gen_change e e₂ fb fb₂
  simp only [detCoker, LinearMap.smulRight_apply, hc, map_smul, coeff_gen, smul_eq_mul, mul_one, one_smul]
  -- coordinates
  set lam2 := e.repr (e₂ (iE hE)) (iE hE)
  set μ := e₂.repr (e (iE hE)) (iE hE)
  have he₂ : e₂ (iE hE) = lam2 • e (iE hE) := by
    conv_lhs => rw [← e.sum_repr (e₂ (iE hE))]
    have : (Finset.univ : Finset (Fin (finrank A E))) = {iE hE} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := i.isLt; simp [iE]; omega)
    rw [this, Finset.sum_singleton]
  have hlm : lam2 * μ = 1 := by
    have h1 := Basis_det_mul_det e e₂
    rw [det_rank_one hE, det_rank_one hE] at h1
    exact h1
  have hd : fb.repr (fb₂ (iF0 hF)) = lam2 • Finsupp.single (iF0 hF) 1 := by
    rw [ha₂, he₂, map_smul, ← ha, map_smul, Basis.repr_self]
  have hne : iF0 hF ≠ iF1 hF := by
    intro h; have := congrArg Fin.val h; simp [iF0, iF1] at this
  have h00 : fb.repr (fb₂ (iF0 hF)) (iF0 hF) = lam2 := by rw [hd]; simp
  have h01 : fb.repr (fb₂ (iF0 hF)) (iF1 hF) = 0 := by
    rw [hd]; simp [Finsupp.single_apply, hne]
  have hdet : fb.det fb₂ = lam2 * fb.repr (fb₂ (iF1 hF)) (iF1 hF) := by
    rw [det_rank_two hF]
    simp only [show Fin.cast hF.symm 0 = iF0 hF from rfl, show Fin.cast hF.symm 1 = iF1 hF from rfl]
    rw [h00, h01, mul_zero, sub_zero]
  have hdetE : e₂.det e = μ := det_rank_one hE e₂ e
  rw [hdet, hdetE]
  -- `p (fb₂ 1) = b • p (fb 1)`
  have hsum : fb₂ (iF1 hF) = fb.repr (fb₂ (iF1 hF)) (iF0 hF) • fb (iF0 hF) +
      fb.repr (fb₂ (iF1 hF)) (iF1 hF) • fb (iF1 hF) := by
    conv_lhs => rw [← fb.sum_repr (fb₂ (iF1 hF))]
    have : (Finset.univ : Finset (Fin (finrank A F))) = {iF0 hF, iF1 hF} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have := i.isLt
      rcases Nat.lt_or_ge i.val 1 with h | h
      · left; exact Fin.ext (by simp [iF0]; omega)
      · right; exact Fin.ext (by simp [iF1]; omega)
    rw [this, Finset.sum_pair hne]
  have hpd' : p (d (e (iE hE))) = 0 := by
    have := congrArg (fun f => f (e (iE hE))) hpd
    simpa using this
  conv_rhs => rw [hsum, map_add, map_smul, map_smul, ha, hpd', smul_zero, zero_add]
  congr 1
  linear_combination (fb.repr (fb₂ (iF1 hF)) (iF1 hF)) * hlm

end ArithCoh.Infrastructure
