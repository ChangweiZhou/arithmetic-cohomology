module

public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-!
# Norm transport through the actual complex-point insertion

Uncompiled preparation.

This owner constructs norm functions on the actual exterior determinant lines
using the checked original-Ext insertion. A fibre coordinate is auxiliary only:
the pure-tensor formulas prove independence of it. No determinant-line frame,
desired isometry, two-point coherence, or theta-descent comparison is an input.

The input fibre function has explicit complex homogeneity and strict positivity
away from zero. The input determinant function's norm laws are preserved.
The two transports are inverse for this same insertion map. This does not assert
two-point order independence, existence of a positive twist, geometric seed
finiteness, or divisor-presentation independence.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean.ComplexPointInsertion

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

/-- Expansion in an auxiliary coordinate on the actual geometric point fibre. -/
theorem pointFibreFrame_reconstruct
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (v : GeometricComplexPointFibre N p.val) :
    e v • e.symm 1 = v := by
  apply e.injective
  simp only [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]

theorem pointFibreFrame_ne_zero
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ) :
    e.symm 1 ≠ 0 := by
  intro ht
  have hz : (1 : ℂ) = 0 := by
    calc
      1 = e (e.symm 1) := (e.apply_symm_apply 1).symm
      _ = 0 := by rw [ht, LinearEquiv.map_zero e]
  exact one_ne_zero hz

/-- A local line frame supplies an auxiliary coordinate on the actual fibre.
The norm constructions below prove independence of this auxiliary choice. -/
def pointNormFibreCoordinate (hN : LocallyRankOne N) :
    GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ :=
  Classical.choice (geometricFibre_nonempty_linearEquiv N hN p.val)

variable (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)]
  [FiniteDimensional ℂ (pointH C σ N 1)]

include hExtP hInjP hN

/-- Tensor with a nonzero actual fibre vector, followed by the original
cohomology insertion. No determinant-line coordinate is chosen. -/
def pointFrameInsertion
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ) :
    pointLambda C σ (twistDown p.val N) ≃ₗ[ℂ] pointLambda C σ N :=
  (TensorProduct.rid ℂ (pointLambda C σ (twistDown p.val N))).symm.trans
    ((TensorProduct.congr
      (LinearEquiv.refl ℂ (pointLambda C σ (twistDown p.val N))) e.symm).trans
        (complexPointGeometricInsertion C σ p N hN))

@[simp]
theorem pointFrameInsertion_apply
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (a : pointLambda C σ (twistDown p.val N)) :
    pointFrameInsertion C σ p N hN e a =
      complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] e.symm 1) := by
  simp only [pointFrameInsertion, LinearEquiv.trans_apply,
    TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

theorem pointFrameInsertion_tmul
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (a : pointLambda C σ (twistDown p.val N))
    (v : GeometricComplexPointFibre N p.val) :
    complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] v) =
      e v • pointFrameInsertion C σ p N hN e a := by
  calc
    _ = complexPointGeometricInsertion C σ p N hN
        (a ⊗ₜ[ℂ] (e v • e.symm 1)) :=
      congrArg (fun w => complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] w))
        (pointFibreFrame_reconstruct C σ p N e v).symm
    _ = complexPointGeometricInsertion C σ p N hN
        (e v • (a ⊗ₜ[ℂ] e.symm 1)) :=
      congrArg (complexPointGeometricInsertion C σ p N hN)
        (TensorProduct.tmul_smul (R := ℂ) (e v) a (e.symm 1))
    _ = e v • complexPointGeometricInsertion C σ p N hN
        (a ⊗ₜ[ℂ] e.symm 1) :=
      LinearEquiv.map_smul (complexPointGeometricInsertion C σ p N hN)
        (e v) (a ⊗ₜ[ℂ] e.symm 1)
    _ = _ :=
      congrArg (fun b : pointLambda C σ N => e v • b)
        (pointFrameInsertion_apply C σ p N hN e a).symm

/-- Explicit downward norm transport with an auxiliary point-fibre coordinate. -/
def pointDownNormWithCoordinate
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (a : pointLambda C σ (twistDown p.val N)) : ℝ :=
  ν (pointFrameInsertion C σ p N hN e a) / κ (e.symm 1)

/-- Explicit upward norm transport through the inverse of that same map. -/
def pointUpNormWithCoordinate
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (b : pointLambda C σ N) : ℝ :=
  ν ((pointFrameInsertion C σ p N hN e).symm b) * κ (e.symm 1)

/-- The actual insertion satisfies the product norm formula by construction,
complex homogeneity, and expansion in the actual point fibre. -/
theorem pointDownNormWithCoordinate_isometry
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (ht : κ (e.symm 1) ≠ 0)
    (a : pointLambda C σ (twistDown p.val N))
    (v : GeometricComplexPointFibre N p.val) :
    ν (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] v)) =
      pointDownNormWithCoordinate C σ p N hN e ν κ a * κ v := by
  have hv : κ v = ‖e v‖ * κ (e.symm 1) := by
    calc
      κ v = κ (e v • e.symm 1) :=
        congrArg κ (pointFibreFrame_reconstruct C σ p N e v).symm
      _ = _ := hκ _ _
  rw [pointFrameInsertion_tmul, hν, hv, pointDownNormWithCoordinate]
  symm
  calc
    (ν (pointFrameInsertion C σ p N hN e a) / κ (e.symm 1)) *
        (‖e v‖ * κ (e.symm 1)) =
      (ν (pointFrameInsertion C σ p N hN e a) / κ (e.symm 1) *
        κ (e.symm 1)) * ‖e v‖ := by ac_rfl
    _ = ν (pointFrameInsertion C σ p N hN e a) * ‖e v‖ := by
      rw [div_mul_cancel₀ _ ht]
    _ = _ := mul_comm _ _

theorem pointUpNormWithCoordinate_isometry
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (a : pointLambda C σ (twistDown p.val N))
    (v : GeometricComplexPointFibre N p.val) :
    pointUpNormWithCoordinate C σ p N hN e ν κ
        (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] v)) =
      ν a * κ v := by
  have hv : κ v = ‖e v‖ * κ (e.symm 1) := by
    calc
      κ v = κ (e v • e.symm 1) :=
        congrArg κ (pointFibreFrame_reconstruct C σ p N e v).symm
      _ = _ := hκ _ _
  rw [pointUpNormWithCoordinate, pointFrameInsertion_tmul,
    LinearEquiv.map_smul (pointFrameInsertion C σ p N hN e).symm,
    LinearEquiv.symm_apply_apply, hν, hv]
  ac_rfl

/-- Every auxiliary point-fibre coordinate gives the same downward norm. -/
theorem pointDownNormWithCoordinate_independent
    (e e' : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    pointDownNormWithCoordinate C σ p N hN e ν κ =
      pointDownNormWithCoordinate C σ p N hN e' ν κ := by
  funext a
  have ht := ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e))
  have ht' := ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e'))
  apply mul_right_cancel₀ ht'
  exact (pointDownNormWithCoordinate_isometry C σ p N hN e ν κ hν hκ ht a
    (e'.symm 1)).symm.trans
      (pointDownNormWithCoordinate_isometry C σ p N hN e' ν κ hν hκ ht' a
        (e'.symm 1))

/-- Every auxiliary point-fibre coordinate gives the same upward norm. -/
theorem pointUpNormWithCoordinate_independent
    (e e' : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v) :
    pointUpNormWithCoordinate C σ p N hN e ν κ =
      pointUpNormWithCoordinate C σ p N hN e' ν κ := by
  funext b
  let a := (pointFrameInsertion C σ p N hN e).symm b
  have hb : complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] e.symm 1) = b := by
    rw [← pointFrameInsertion_apply]
    exact (pointFrameInsertion C σ p N hN e).apply_symm_apply b
  calc
    _ = pointUpNormWithCoordinate C σ p N hN e ν κ
        (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] e.symm 1)) :=
      congrArg (pointUpNormWithCoordinate C σ p N hN e ν κ) hb.symm
    _ = ν a * κ (e.symm 1) :=
      pointUpNormWithCoordinate_isometry C σ p N hN e ν κ hν hκ a _
    _ = pointUpNormWithCoordinate C σ p N hN e' ν κ
        (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] e.symm 1)) :=
      (pointUpNormWithCoordinate_isometry C σ p N hN e' ν κ hν hκ a _).symm
    _ = _ := congrArg (pointUpNormWithCoordinate C σ p N hN e' ν κ) hb

/-- The constructed norm on λ(N-p), with no coordinate in its inputs. -/
def pointDownNorm (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ) :
    pointLambda C σ (twistDown p.val N) → ℝ :=
  pointDownNormWithCoordinate C σ p N hN
    (pointNormFibreCoordinate C σ p N hN) ν κ

/-- The constructed norm on λ(N), using the inverse of the same insertion. -/
def pointUpNorm (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ) : pointLambda C σ N → ℝ :=
  pointUpNormWithCoordinate C σ p N hN
    (pointNormFibreCoordinate C σ p N hN) ν κ

theorem pointDownNorm_eq_withCoordinate
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    pointDownNorm C σ p N hN ν κ =
      pointDownNormWithCoordinate C σ p N hN e ν κ :=
  pointDownNormWithCoordinate_independent C σ p N hN _ e ν κ hν hκ hκpos

theorem pointUpNorm_eq_withCoordinate
    (e : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v) :
    pointUpNorm C σ p N hN ν κ =
      pointUpNormWithCoordinate C σ p N hN e ν κ :=
  pointUpNormWithCoordinate_independent C σ p N hN _ e ν κ hν hκ

/-- Actual single-point insertion is a product-norm isometry for the
constructed downward norm. This is a proved formula, not a supplied axiom. -/
theorem pointDownNorm_isometry
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v)
    (a : pointLambda C σ (twistDown p.val N))
    (v : GeometricComplexPointFibre N p.val) :
    ν (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] v)) =
      pointDownNorm C σ p N hN ν κ a * κ v :=
  pointDownNormWithCoordinate_isometry C σ p N hN _ ν κ hν hκ
    (ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N _))) a v

theorem pointUpNorm_isometry
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (a : pointLambda C σ (twistDown p.val N))
    (v : GeometricComplexPointFibre N p.val) :
    pointUpNorm C σ p N hN ν κ
        (complexPointGeometricInsertion C σ p N hN (a ⊗ₜ[ℂ] v)) =
      ν a * κ v :=
  pointUpNormWithCoordinate_isometry C σ p N hN _ ν κ hν hκ a v

section NormLaws
variable (κ : GeometricComplexPointFibre N p.val → ℝ)
  (hκpos : ∀ v, v ≠ 0 → 0 < κ v)

include hκpos

theorem pointDownNorm_nonneg (ν : pointLambda C σ N → ℝ)
    (hν : ∀ b, 0 ≤ ν b) (a : pointLambda C σ (twistDown p.val N)) :
    0 ≤ pointDownNorm C σ p N hN ν κ a := by
  exact div_nonneg (hν _)
    (le_of_lt (hκpos _ (pointFibreFrame_ne_zero C σ p N _)))

theorem pointUpNorm_nonneg (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (b : pointLambda C σ N) :
    0 ≤ pointUpNorm C σ p N hN ν κ b := by
  exact mul_nonneg (hν _)
    (le_of_lt (hκpos _ (pointFibreFrame_ne_zero C σ p N _)))

theorem pointDownNorm_eq_zero (ν : pointLambda C σ N → ℝ)
    (hν : ∀ b, ν b = 0 ↔ b = 0)
    (a : pointLambda C σ (twistDown p.val N)) :
    pointDownNorm C σ p N hN ν κ a = 0 ↔ a = 0 := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  have ht : κ (e.symm 1) ≠ 0 :=
    ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e))
  change ν (E a) / κ (e.symm 1) = 0 ↔ a = 0
  constructor
  · intro h
    have hz := congrArg (fun r : ℝ => r * κ (e.symm 1)) h
    change (ν (E a) / κ (e.symm 1)) * κ (e.symm 1) =
      0 * κ (e.symm 1) at hz
    rw [div_mul_cancel₀ _ ht, zero_mul] at hz
    apply E.injective
    exact ((hν _).mp hz).trans (LinearEquiv.map_zero E).symm
  · intro h
    rw [h, LinearEquiv.map_zero E, (hν 0).mpr rfl, zero_div]

theorem pointUpNorm_eq_zero (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (hν : ∀ a, ν a = 0 ↔ a = 0) (b : pointLambda C σ N) :
    pointUpNorm C σ p N hN ν κ b = 0 ↔ b = 0 := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  have ht : κ (e.symm 1) ≠ 0 :=
    ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e))
  change ν (E.symm b) * κ (e.symm 1) = 0 ↔ b = 0
  constructor
  · intro h
    have hz : ν (E.symm b) = 0 := (mul_eq_zero.mp h).resolve_right ht
    apply E.symm.injective
    exact ((hν _).mp hz).trans (LinearEquiv.map_zero E.symm).symm
  · intro h
    rw [h, LinearEquiv.map_zero E.symm, (hν 0).mpr rfl, zero_mul]

theorem pointDownNorm_add_le (ν : pointLambda C σ N → ℝ)
    (hν : ∀ b b', ν (b + b') ≤ ν b + ν b')
    (a a' : pointLambda C σ (twistDown p.val N)) :
    pointDownNorm C σ p N hN ν κ (a + a') ≤
      pointDownNorm C σ p N hN ν κ a + pointDownNorm C σ p N hN ν κ a' := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  change ν (E (a + a')) / κ (e.symm 1) ≤
    ν (E a) / κ (e.symm 1) + ν (E a') / κ (e.symm 1)
  calc
    ν (E (a + a')) / κ (e.symm 1) =
        ν (E a + E a') / κ (e.symm 1) :=
      congrArg (fun b : pointLambda C σ N => ν b / κ (e.symm 1))
        (LinearEquiv.map_add E a a')
    _ ≤ (ν (E a) + ν (E a')) / κ (e.symm 1) :=
      div_le_div_of_nonneg_right (hν (E a) (E a'))
        (le_of_lt (hκpos _ (pointFibreFrame_ne_zero C σ p N e)))
    _ = _ := add_div (ν (E a)) (ν (E a')) (κ (e.symm 1))

theorem pointUpNorm_add_le (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (hν : ∀ a a', ν (a + a') ≤ ν a + ν a') (b b' : pointLambda C σ N) :
    pointUpNorm C σ p N hN ν κ (b + b') ≤
      pointUpNorm C σ p N hN ν κ b + pointUpNorm C σ p N hN ν κ b' := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  change ν (E.symm (b + b')) * κ (e.symm 1) ≤
    ν (E.symm b) * κ (e.symm 1) + ν (E.symm b') * κ (e.symm 1)
  calc
    ν (E.symm (b + b')) * κ (e.symm 1) =
        ν (E.symm b + E.symm b') * κ (e.symm 1) :=
      congrArg (fun a : pointLambda C σ (twistDown p.val N) =>
        ν a * κ (e.symm 1)) (LinearEquiv.map_add E.symm b b')
    _ ≤ (ν (E.symm b) + ν (E.symm b')) * κ (e.symm 1) :=
      mul_le_mul_of_nonneg_right (hν (E.symm b) (E.symm b'))
        (le_of_lt (hκpos _ (pointFibreFrame_ne_zero C σ p N e)))
    _ = _ := add_mul (ν (E.symm b)) (ν (E.symm b')) (κ (e.symm 1))

end NormLaws

theorem pointDownNorm_smul (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (z : ℂ) (a : pointLambda C σ (twistDown p.val N)) :
    pointDownNorm C σ p N hN ν κ (z • a) =
      ‖z‖ * pointDownNorm C σ p N hN ν κ a := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  change ν (E (z • a)) / κ (e.symm 1) = ‖z‖ * (ν (E a) / κ (e.symm 1))
  rw [LinearEquiv.map_smul E, hν, mul_div_assoc]

theorem pointUpNorm_smul (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (z : ℂ) (b : pointLambda C σ N) :
    pointUpNorm C σ p N hN ν κ (z • b) =
      ‖z‖ * pointUpNorm C σ p N hN ν κ b := by
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  change ν (E.symm (z • b)) * κ (e.symm 1) = ‖z‖ * (ν (E.symm b) * κ (e.symm 1))
  calc
    ν (E.symm (z • b)) * κ (e.symm 1) =
        ν (z • E.symm b) * κ (e.symm 1) :=
      congrArg (fun a : pointLambda C σ (twistDown p.val N) =>
        ν a * κ (e.symm 1)) (LinearEquiv.map_smul E.symm z b)
    _ = (‖z‖ * ν (E.symm b)) * κ (e.symm 1) :=
      congrArg (fun r : ℝ => r * κ (e.symm 1)) (hν z (E.symm b))
    _ = _ := mul_assoc ‖z‖ (ν (E.symm b)) (κ (e.symm 1))

/-- Down then up at the same point is exact inverse cancellation.
No value of a Green function on the diagonal is used. -/
theorem pointUpNorm_downNorm (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    pointUpNorm C σ p N hN (pointDownNorm C σ p N hN ν κ) κ = ν := by
  funext b
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  have ht : κ (e.symm 1) ≠ 0 :=
    ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e))
  change ν (E (E.symm b)) / κ (e.symm 1) * κ (e.symm 1) = ν b
  rw [LinearEquiv.apply_symm_apply, div_mul_cancel₀ _ ht]

/-- Up then down is the other exact inverse cancellation for the same map. -/
theorem pointDownNorm_upNorm (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v) :
    pointDownNorm C σ p N hN (pointUpNorm C σ p N hN ν κ) κ = ν := by
  funext a
  let e := pointNormFibreCoordinate C σ p N hN
  let E := pointFrameInsertion C σ p N hN e
  have ht : κ (e.symm 1) ≠ 0 :=
    ne_of_gt (hκpos _ (pointFibreFrame_ne_zero C σ p N e))
  change (ν (E.symm (E a)) * κ (e.symm 1)) / κ (e.symm 1) = ν a
  rw [LinearEquiv.symm_apply_apply, mul_div_cancel_right₀ _ ht]

end ArithCoh.Archimedean.ComplexPointInsertion

