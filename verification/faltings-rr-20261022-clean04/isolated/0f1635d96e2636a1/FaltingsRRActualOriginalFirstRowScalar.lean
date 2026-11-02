import FaltingsOriginalImageFieldRows
import FaltingsImageRowBaseChange
import RequestProject.Faltings.OriginalInsertionRowDeterminantCoordinates
import Mathlib.RingTheory.Flat.Stability

/-! literal first-row scalar application.
This uses the original J image, its original quotient map and retained Jsat
frame. The small range coordinate below is the same tensor-image map already
used over K in FaltingsOriginalImageGenericRows, now at the actual embedding.
It is not an assumed arrow square or a replacement determinant map. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct nonZeroDivisors
local macro "firstScalarCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "firstScalarActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "firstScalarFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/- These are the existing cancellation square and its range restriction,
proved with abstract carriers to avoid unfolding concrete cohomology modules. -/
section ScalarCancellation
variable {R F L : Type*} [CommRing R] [Field F] [Field L]
  [Algebra R F] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
  {M T : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T]

private theorem firstScalar_cancelBaseChange_naturality (g : M →ₗ[R] T) :
    (g.baseChange L).comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M).toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L T).toLinearMap.comp
        ((g.baseChange F).baseChange L) :=
  TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange R F L g

private theorem firstScalar_cancelBaseChange_range_naturality
    (g : M →ₗ[R] T)
    (e : (L ⊗[R] LinearMap.range g) ≃ₗ[L] LinearMap.range (g.baseChange L))
    (he : ∀ x, (e x).val = ((LinearMap.range g).subtype.baseChange L) x) :
    (g.baseChange L).rangeRestrict.comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M).toLinearMap =
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L
          (LinearMap.range g)).trans e).toLinearMap.comp
        ((g.rangeRestrict.baseChange F).baseChange L) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (g.baseChange L)
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M x) =
    (e (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L
      (LinearMap.range g) (((g.rangeRestrict.baseChange F).baseChange L) x))).val
  rw [he]
  calc
    _ = ((LinearMap.range g).subtype.baseChange L)
        ((g.rangeRestrict.baseChange L)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M x)) := by
      change (g.baseChange L)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M x) =
        (((LinearMap.range g).subtype.baseChange L).comp
          (g.rangeRestrict.baseChange L))
            (TensorProduct.AlgebraTensorModule.cancelBaseChange R F L L M x)
      rw [← LinearMap.baseChange_comp]
      rfl
    _ = _ := congrArg ((LinearMap.range g).subtype.baseChange L)
      (LinearMap.congr_fun
        (firstScalar_cancelBaseChange_naturality (F := F) (L := L) g.rangeRestrict) x)

end ScalarCancellation

/- The receiver is checked before any geometric carriers are substituted.
Its row and section are parameters, and hPi/hPq only identify their literal
base-changed arrows. No determinant, metric, or image compatibility is assumed. -/
section FirstScalarReceiver
variable {R F A₀ B₀ D₀ : Type*} [CommRing R] [Field F]
  [Algebra R F] [Algebra R ℂ] [Algebra F ℂ] [IsScalarTower R F ℂ]
  [AddCommGroup A₀] [Module R A₀] [Module.Finite R A₀]
  [AddCommGroup B₀] [Module R B₀] [Module.Finite R B₀]
  [AddCommGroup D₀] [Module R D₀]

private theorem firstScalar_exact_from_range
    (i : A₀ →ₗ[R] B₀) (g : B₀ →ₗ[R] D₀)
    (e : (ℂ ⊗[R] LinearMap.range g) ≃ₗ[ℂ] LinearMap.range (g.baseChange ℂ))
    (he : ∀ x, (e x).val = ((LinearMap.range g).subtype.baseChange ℂ) x)
    (hq : Function.Exact (i.baseChange ℂ) (g.rangeRestrict.baseChange ℂ)) :
    Function.Exact (i.baseChange ℂ) (g.baseChange ℂ) := by
  have hj : Function.Injective ((LinearMap.range g).subtype.baseChange ℂ) := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    simpa only [he] using h
  have hcomp : ((LinearMap.range g).subtype.baseChange ℂ).comp
      (g.rangeRestrict.baseChange ℂ) = g.baseChange ℂ := by
    rw [← LinearMap.baseChange_comp]
    rfl
  intro y
  constructor
  · intro hy
    have hy' : (g.rangeRestrict.baseChange ℂ) y = 0 := by
      apply hj
      rw [map_zero]
      exact (LinearMap.congr_fun hcomp y).trans hy
    exact (hq y).mp hy'
  · rintro ⟨x, rfl⟩
    have hx := congrArg ((LinearMap.range g).subtype.baseChange ℂ)
      (hq.apply_apply_eq_zero x)
    rw [map_zero] at hx
    change (((LinearMap.range g).subtype.baseChange ℂ).comp
      (g.rangeRestrict.baseChange ℂ)) ((i.baseChange ℂ) x) = 0 at hx
    rw [hcomp] at hx
    exact hx

private theorem firstScalar_originalRow_receiver
    (i : A₀ →ₗ[R] B₀) (g : B₀ →ₗ[R] D₀)
    (P : ExactRow F (F ⊗[R] A₀) (F ⊗[R] B₀) (F ⊗[R] LinearMap.range g))
    (s : P.Section)
    (hPi : P.i = i.baseChange F)
    (hPq : P.q = g.rangeRestrict.baseChange F)
    (hi : Function.Injective (i.baseChange ℂ))
    (hig : Function.Exact (i.baseChange ℂ) (g.baseChange ℂ))
    (e : (ℂ ⊗[R] LinearMap.range g) ≃ₗ[ℂ] LinearMap.range (g.baseChange ℂ))
    (he : ∀ x, (e x).val = ((LinearMap.range g).subtype.baseChange ℂ) x)
    {n m r : ℕ}
    (a : Basis (Fin n) F (F ⊗[R] A₀))
    (b : Basis (Fin r) F (F ⊗[R] B₀))
    (c : Basis (Fin m) F (F ⊗[R] LinearMap.range g))
    (hr : n + m = r) :
    imageRowDeterminantScalar (firstImageRow (i.baseChange ℂ) (g.baseChange ℂ) hi hig)
        (imageDensityBaseChangedBasis a
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀))
        (imageDensityBaseChangedBasis b
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀))
        (imageDensityBaseChangedBasis c
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ
            (LinearMap.range g)).trans e)) =
      algebraMap F ℂ
        (determinantScalar ((finProdBasis a c).reindex (finCongr hr)) b (P.split s)) := by
  refine imageDensity_rowScalar_baseChange P s
    (firstImageRow (i.baseChange ℂ) (g.baseChange ℂ) hi hig)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀)
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ
      (LinearMap.range g)).trans e) ?_ ?_ a b c hr
  · change (i.baseChange ℂ).comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ A₀).toLinearMap =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀).toLinearMap.comp
        (P.i.baseChange ℂ)
    rw [hPi]
    exact firstScalar_cancelBaseChange_naturality (F := F) (L := ℂ) i
  · change (g.baseChange ℂ).rangeRestrict.comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ B₀).toLinearMap =
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange R F ℂ ℂ
        (LinearMap.range g)).trans e).toLinearMap.comp (P.q.baseChange ℂ)
    rw [hPq]
    exact firstScalar_cancelBaseChange_range_naturality (F := F) (L := ℂ) g e he

end FirstScalarReceiver
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)

private def arithmeticOriginalComplexImageJ :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] originalImageJ C E N) ≃ₗ[ℂ]
      LinearMap.range ((originalImageRestriction C E N).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let q := originalImageRestriction C E N
  let j := (LinearMap.range q).subtype.baseChange ℂ
  have hj : ∀ x, j x ∈ LinearMap.range (q.baseChange ℂ) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul z x =>
        obtain ⟨b, hb⟩ := x.2
        refine ⟨z ⊗ₜ[𝓞 K] b, ?_⟩
        simp only [j, LinearMap.baseChange_tmul]
        exact congrArg (fun a => z ⊗ₜ[𝓞 K] a) hb
    | add x y hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by simpa only [map_add, ha, hb]⟩
  let f := j.codRestrict _ hj
  have hi : Function.Injective f := by
    intro x y h
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (LinearMap.range q).subtype Subtype.val_injective) (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨b, hb⟩ := x.2
    refine ⟨(q.rangeRestrict.baseChange ℂ) b, ?_⟩
    apply Subtype.ext
    change j ((q.rangeRestrict.baseChange ℂ) b) = x.val
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact hb
  exact LinearEquiv.ofBijective f ⟨hi, hs⟩

/-- The existing scalar-extension row theorem on the actual first field row,
with the original arithmetic A0/B0 and SAME retained Jsat image frame. -/
def arithmeticOriginalFirstRowScalar_baseChange :
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := (firstScalarCoord% originalHRFinite) C A hA 0
  letI := (firstScalarCoord% originalHRFinite) C N hN 0
  letI := (firstScalarActual% actualMiddleQ_finite) C E N hN
  letI := (firstScalarActual% actualMiddleQ_projective) C E N hN
  let P := originalImageFirstFieldRow C E N hN
  let s := originalImageFirstFieldSection C E N hN
  let f := (originalImageInclusion C E N 0).baseChange ℂ
  let q := (originalImageRestriction C E N).baseChange ℂ
  let hi : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (originalImageFirstIntegralRow C E N hN).i
      (originalImageFirstIntegralRow C E N hN).injective
  let hq : Function.Exact f
      ((originalImageRestriction C E N).rangeRestrict.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (originalImageFirstIntegralRow C E N hN).exact
  let hfq : Function.Exact f q :=
    firstScalar_exact_from_range
      (R := 𝓞 K)
      (A₀ := HR (baseHom C.f) (twistDown E.ι N) 0)
      (B₀ := HR (baseHom C.f) N 0)
      (D₀ := HR (baseHom C.f) (restrictQuot E.ι N) 0)
      (originalImageInclusion C E N 0) (originalImageRestriction C E N)
      (arithmeticOriginalComplexImageJ C E N σ) (fun _ => rfl) hq
  let Q := firstImageRow f q hi hfq
  let eA := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) A 0)
  let eB := TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) N 0)
  let eJ := (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (originalImageJ C E N)).trans
      (arithmeticOriginalComplexImageJ C E N σ)
  imageRowDeterminantScalar Q
      (imageDensityBaseChangedBasis
        ((firstScalarFrame% originalFirstA0basis) C E N hN) eA)
      (imageDensityBaseChangedBasis
        ((firstScalarFrame% originalFirstB0basis) C N hN) eB)
      (imageDensityBaseChangedBasis
        ((firstScalarFrame% originalFirstJbasis) C E N hN) eJ) =
    algebraMap K ℂ
      (determinantScalar
        ((finProdBasis
          ((firstScalarFrame% originalFirstA0basis) C E N hN)
          ((firstScalarFrame% originalFirstJbasis) C E N hN)).reindex
            (finCongr ((firstScalarFrame% originalFirst_rank) C E N hN)))
        ((firstScalarFrame% originalFirstB0basis) C N hN) (P.split s)) := by
  -- Construct the same complete proof without elaborator expected-type conversion.
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
  letI : Module.Flat (𝓞 K) ℂ := Module.Flat.trans (𝓞 K) K ℂ
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := (firstScalarCoord% originalHRFinite) C A hA 0
  letI := (firstScalarCoord% originalHRFinite) C N hN 0
  letI := (firstScalarActual% actualMiddleQ_finite) C E N hN
  letI := (firstScalarActual% actualMiddleQ_projective) C E N hN
  let P := originalImageFirstFieldRow C E N hN
  let s := originalImageFirstFieldSection C E N hN
  let f := (originalImageInclusion C E N 0).baseChange ℂ
  let q := (originalImageRestriction C E N).baseChange ℂ
  have hi : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ)
      (originalImageFirstIntegralRow C E N hN).i
      (originalImageFirstIntegralRow C E N hN).injective
  have hq : Function.Exact f
      ((originalImageRestriction C E N).rangeRestrict.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (originalImageFirstIntegralRow C E N hN).exact
  have hfq : Function.Exact f q :=
    firstScalar_exact_from_range
      (R := 𝓞 K)
      (A₀ := HR (baseHom C.f) (twistDown E.ι N) 0)
      (B₀ := HR (baseHom C.f) N 0)
      (D₀ := HR (baseHom C.f) (restrictQuot E.ι N) 0)
      (originalImageInclusion C E N 0) (originalImageRestriction C E N)
      (arithmeticOriginalComplexImageJ C E N σ) (fun _ => rfl) hq
  have h :=
    firstScalar_originalRow_receiver
      (R := 𝓞 K) (F := K)
      (A₀ := HR (baseHom C.f) (twistDown E.ι N) 0)
      (B₀ := HR (baseHom C.f) N 0)
      (D₀ := HR (baseHom C.f) (restrictQuot E.ι N) 0)
      (originalImageInclusion C E N 0) (originalImageRestriction C E N)
      P s rfl rfl hi hfq (arithmeticOriginalComplexImageJ C E N σ)
      (fun _ => rfl)
      ((firstScalarFrame% originalFirstA0basis) C E N hN)
      ((firstScalarFrame% originalFirstB0basis) C N hN)
      ((firstScalarFrame% originalFirstJbasis) C E N hN)
      ((firstScalarFrame% originalFirst_rank) C E N hN)
  -- This only assigns that constructed proof; the kernel still checks its type.
  run_tac Lean.Elab.Tactic.withMainContext (α := Unit) do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let proof ← Lean.Meta.getFVarFromUserName `h
    goal.assign proof
    Lean.Elab.Tactic.replaceMainGoal []

end ArithCoh.Faltings.RiemannRochConstruction
