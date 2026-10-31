module

public import RequestProject.Jorgenson.ForwardJorgensonM0v2
public import RequestProject.Jorgenson.Degeneration.PairZeroPair

/-!
# M0v2: the low-genus clauses for the concrete (2,1) pair `PairZero.pairZero`

* `pairZero_base₁_genusOneModel`: the genus-1 base (marked flat torus, `b = 1`, spin character
  `(true, true)` = kind `.diagonal`, zero characteristic) is a `GenusOneModel` (flat torus case),
  for any member-1 Fay data whose fixed period matrix is `(i)` — e.g. `pairZero_N₁, pairZero_P₁`
  (`pairZero_base₁_genusOneModel'`);
* `pairZero_base₀_p1ModelOnTargets`: the genus-0 base is a P¹ model on targets;
* `pairZero_fibre₀_genusOneModel`: a genus-1 fibre (plumbed P¹) is a Tate model on targets once
  its period/characteristic data have the Tate θ-norm.
Hence these `LowGenusModelsOnTargets` fields are satisfiable by `pairZero` (the remaining
condition on the fibres is the θ-norm clause).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v2

open ArithCoh.Archimedean.AtlasPort.PaperJ ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.PairZero ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.ForwardElliptic (originalEllipticTau)

/-- **The genus-1 base of `pairZero` is a genus-one model** (marked flat torus, kind `.diagonal`),
whenever the member-1 fixed period matrix is `(i)`. -/
theorem pairZero_base₁_genusOneModel
    (N₁ : NormalizedSeedCollection (ι := pairZero.ι₁) pairZero.pair.B₁ pairZero.pair.S₁
      pairZero.pair.e₁₁ pairZero.pair.e₂₁)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₁ : FixedBPeriodData N₁ r hr hr1)
    (hP : P₁.oldPeriodMatrix = Ωt 1) :
    GenusOneModel (pairZero.pair.base₁ N₁ P₁) := by
  refine Or.inr ⟨1, one_pos, .diagonal, true, true, _, Unit, inferInstance, inferInstance,
    P₁.oldPeriodMatrix, 0, 0, rfl, rfl, rfl, ?_⟩
  rw [hP]
  have h1 : (Ωt 1 : Matrix Unit Unit ℂ) = fun _ _ : Unit => originalEllipticTau 0 1 := by
    funext i j
    simp [Ωt, originalEllipticTau]
  rw [h1]
  rfl

/-- The same for the concrete Fay data `pairZero_N₁, pairZero_P₁`. -/
theorem pairZero_base₁_genusOneModel' :
    GenusOneModel (pairZero.pair.base₁ pairZero_N₁ pairZero_P₁) :=
  pairZero_base₁_genusOneModel pairZero_N₁ pairZero_P₁ pairZero_thm24₁.1

/-- **The genus-0 base of `pairZero` is a P¹ model on targets.** -/
theorem pairZero_base₀_p1ModelOnTargets
    (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀ pairZero.pair.S₀
      pairZero.pair.e₁₀ pairZero.pair.e₂₀)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1) :
    P1ModelOnTargets (pairZero.pair.base₀ N₀ P₀) :=
  p1Model_onTargets (pairZero_p1Model N₀ P₀)

/-- **A genus-1 fibre of `pairZero` is a genus-one model** (Tate model on targets) as soon as its
period/characteristic data have the Tate θ-norm. -/
theorem pairZero_fibre₀_genusOneModel
    (N₀ : NormalizedSeedCollection (ι := pairZero.ι₀) pairZero.pair.B₀ pairZero.pair.S₀
      pairZero.pair.e₁₀ pairZero.pair.e₂₀)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (P₀ : FixedBPeriodData N₀ r hr hr1) (k₀ m : ℕ)
    (hθ : thetaCharNormSq (pairZero.pair.period₀ N₀ P₀ k₀ m) pairZero.pair.fibreα₀
        pairZero.pair.fibreβ₀ =
      thetaCharNormSq (tateOmega (pairZero.pair.τ m)) (tateCharA (pairZero.pair.τ m))
        (tateCharB (pairZero.pair.τ m))) :
    GenusOneModel (pairZero.pair.fibre₀ N₀ P₀ k₀ m) :=
  Or.inl (tateModelOnTargets_fibreSurface _ _ _ _ _ hθ)

end ArithCoh.Jorgenson.ForwardJorgensonM0v2
