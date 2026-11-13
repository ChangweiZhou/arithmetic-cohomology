import FaltingsRROriginalCartierTranslatedH0

/-! SOURCE ONLY / UNCOMPILED. Degree c+1 of the SAME unsigned translated
Cech complex. The homology coordinate is the full original cycles/boundaries
quotient. This is the degree-one companion of TranslatedH0, using the exact
model-map argument already present in OriginalCartierCommonH1Augmentation.
No torsion quotient, new finite model, connecting square or trace is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped TensorProduct nonZeroDivisors
local macro "translatedH1Finite%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "c" => (C.codimension : ℤ)
local notation "PF" => Scheme.Modules.pushforward C.embedding
local notation "e" => ComplexShape.embeddingUpIntGE c
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

private abbrev cartierH1Action (L : C.X.Modules) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  baseAction (pnBase R C.dimension) ((PF).obj L)

/-- The original full-Cech quotient, with only the existing identity-on-terms
short-complex comparison. -/
private def cartierFullH1Data (L : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((serreSheafCechFunctor R C.dimension).obj ((PF).obj L)).sc' 0 1 2).LeftHomologyData :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ShortComplex.LeftHomologyData.ofEpiOfIsIsoOfMono'
    (fullCechShortComplexIso (cartierH1Action C L) (pnSys R C.dimension) 0).hom
    (fullCechShortComplex (cartierH1Action C L) (pnSys R C.dimension) 0).moduleCatLeftHomologyData

private def cartierTranslatedH1Data (L : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((BC).obj (originalCartierTranslatedCech C L)).sc (c+1)).LeftHomologyData := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (((originalCartierTranslatedCech C L).sc' c (c+1) (c+2)).map F).LeftHomologyData
  exact (HomologicalComplex.extend.leftHomologyData
    ((serreSheafCechFunctor R C.dimension).obj ((PF).obj L)) e
    (i := 0) (j := 1) (k := 2)
    (by simp) (by rfl) (by simp) (by rfl) (by simp; omega)
    (cartierFullH1Data C L)).map F

/-- SAME full H1 quotient, followed by the original arithmetic Cech comparison. -/
def originalCartierTranslatedArithmeticH1 (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj (originalCartierTranslatedCech C L)).homology (c+1) ≃ₗ[ℂ]
      ℂ ⊗[R] HR (baseHom C.f) L 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierTranslatedH1Data C σ L).homologyIso.toLinearEquiv.trans
    ((commonCechTruncationH1 C₀ L hL).baseChange R ℂ _ _)

private def cartierTranslatedModelH1MapData (L : C.X.Modules)
    (M : FiniteProjectiveModel R (commonCechTruncation C₀ L)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) (c+1)).map
        ((BC).map (HomologicalComplex.extendMap (commonCechModelToFull C₀ L M) e)))
      (translatedH1Finite% cartierFiniteH1Data σ M c)
      (cartierTranslatedH1Data C σ L) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ := (shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) (c+1)).map
    ((BC).map (HomologicalComplex.extendMap (commonCechModelToFull C₀ L M) e))
  let h₁ := translatedH1Finite% cartierFiniteH1Data σ M c
  let h₂ := cartierTranslatedH1Data C σ L
  have hi : (F).map (ModuleCat.ofHom M.toC.f1) ≫ h₂.i = h₁.i ≫ φ.τ₂ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro z x
    simp only [h₁, h₂, φ, cartierTranslatedH1Data,
      translatedH1Finite% cartierFiniteH1Data,
      ShortComplex.LeftHomologyData.map_i, HomologicalComplex.extend.leftHomologyData_i,
      cartierFullH1Data, ShortComplex.LeftHomologyData.ofEpiOfIsIsoOfMono'_i,
      ShortComplex.moduleCatLeftHomologyData, fullCechShortComplexIso,
      ShortComplex.isoMk_hom_τ₂, Iso.refl_hom, inv_id, Category.comp_id,
      twoTermCochainH1Data, commonCechModelToFull, HomologicalComplex.comp_f,
      HomologicalComplex.extendMap_f, Functor.map_comp,
      ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
      twoTermCochainMap, fullCechTruncationInclusion]
    simp
  refine { φK := (F).map (ModuleCat.ofHom M.toC.f1)
           φH := (F).map (ModuleCat.ofHom M.toC.H1map)
           commi := hi
           commf' := ?_
           commπ := ?_ }
  · apply (cancel_mono h₂.i).1
    rw [Category.assoc, hi, ← Category.assoc, h₁.f'_i, Category.assoc, h₂.f'_i]
    exact φ.comm₁₂.symm
  · apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro z x
    simp only [h₁, h₂, cartierTranslatedH1Data,
      translatedH1Finite% cartierFiniteH1Data,
      ShortComplex.LeftHomologyData.map_π, HomologicalComplex.extend.leftHomologyData_π,
      cartierFullH1Data, ShortComplex.LeftHomologyData.ofEpiOfIsIsoOfMono'_π,
      ShortComplex.moduleCatLeftHomologyData, twoTermCochainH1Data,
      ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
    rfl

/-- The original finite model's degree-one augmentation has exactly its
existing full-H1 arithmetic and complex-fibre receiver. -/
theorem originalCartierTranslatedArithmeticH1_model
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (M : FiniteProjectiveModel R (commonCechTruncation C₀ L))
    (x : ((BC).obj (serreTranslatedFiniteModel M c)).homology (c+1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticPointH1 C₀ σ L hL
      (originalCartierTranslatedArithmeticH1 C σ L hL
        (homologyMap ((BC).map (HomologicalComplex.extendMap
          (commonCechModelToFull C₀ L M) e)) (c+1) x)) =
      originalCartierFinitePointH1 C₀ L hL M σ c x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x) (cartierTranslatedModelH1MapData C σ L M).homologyMap_comm
  simp only [ModuleCat.comp_apply] at h
  unfold originalCartierTranslatedArithmeticH1 originalCartierFinitePointH1
  simp only [LinearEquiv.trans_apply]
  rw [h]
  apply congrArg (arithmeticPointH1 C₀ σ L hL)
  change ((commonCechTruncationH1 C₀ L hL).baseChange R ℂ _ _)
      ((F).map (ModuleCat.ofHom M.toC.H1map) (originalCartierDirectFiniteH1 σ M c x)) =
    ((actualCanonicalModelH1 C₀ hL M).baseChange R ℂ _ _)
      (originalCartierDirectFiniteH1 σ M c x)
  generalize originalCartierDirectFiniteH1 σ M c x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [actualCanonicalModelH1, LinearEquiv.trans_apply,
        LinearEquiv.baseChange_tmul, ModuleCat.ExtendScalars.map_tmul]
      rfl

/-- The SAME original one-cocycle after unsigned translation and scalar
extension. The input is the actual cycle module, not a selected class lift. -/
def originalCartierTranslatedH1Cycle (L : C.X.Modules)
    (x : ℂ ⊗[R] baseCechCycles (cartierH1Action C L) (pnSys R C.dimension) 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj (originalCartierTranslatedCech C L)).X (c+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierTranslatedH1Data C σ L).i x

/-- Literal cochain receiver: actual cycle inclusion, then extendXIso.inv. -/
theorem originalCartierTranslatedH1Cycle_eq (L : C.X.Modules)
    (x : ℂ ⊗[R] baseCechCycles (cartierH1Action C L) (pnSys R C.dimension) 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTranslatedH1Cycle C σ L x =
      (F).map (ModuleCat.ofHom
        (baseCechCycles (cartierH1Action C L) (pnSys R C.dimension) 2).subtype ≫
        (((serreSheafCechFunctor R C.dimension).obj ((PF).obj L)).extendXIso
          e (i := 1) (by rfl)).inv) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierTranslatedH1Cycle, cartierTranslatedH1Data,
    ShortComplex.LeftHomologyData.map_i, HomologicalComplex.extend.leftHomologyData_i,
    cartierFullH1Data, ShortComplex.LeftHomologyData.ofEpiOfIsIsoOfMono'_i,
    ShortComplex.moduleCatLeftHomologyData, fullCechShortComplexIso,
    ShortComplex.isoMk_hom_τ₂, Iso.refl_hom, inv_id, Category.comp_id]

theorem originalCartierTranslatedH1Cycle_closed (L : C.X.Modules)
    (x : ℂ ⊗[R] baseCechCycles (cartierH1Action C L) (pnSys R C.dimension) 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj (originalCartierTranslatedCech C L)).d (c+1) (c+2)
      (originalCartierTranslatedH1Cycle C σ L x) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x) (cartierTranslatedH1Data C σ L).wi
  simpa only [ModuleCat.comp_apply, ModuleCat.zero_apply] using h

/-- Full-H1 cycle readback. The class is exactly mkQ of the SAME cocycle;
no translation sign, model inverse, or free-part quotient is introduced. -/
theorem originalCartierTranslatedArithmeticH1_cycle
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (x : ℂ ⊗[R] baseCechCycles (cartierH1Action C L) (pnSys R C.dimension) 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTranslatedArithmeticH1 C σ L hL
      (originalCartierTotalCycleClass ((BC).obj (originalCartierTranslatedCech C L))
        (c+1) (originalCartierTranslatedH1Cycle C σ L x)
        (originalCartierTranslatedH1Cycle_closed C σ L x)) =
      ((commonCechTruncationH1 C₀ L hL).baseChange R ℂ _ _)
        (((LinearMap.range (commonCechTruncation C₀ L)).mkQ).baseChange ℂ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [show originalCartierTotalCycleClass _ (c+1)
      (originalCartierTranslatedH1Cycle C σ L x) _ =
      (cartierTranslatedH1Data C σ L).homologyIso.inv
        ((cartierTranslatedH1Data C σ L).π x) from
    translatedH1Finite% cartierTotalCycleClass_data _ (c+1)
      (cartierTranslatedH1Data C σ L) x]
  change ((commonCechTruncationH1 C₀ L hL).baseChange R ℂ _ _)
      ((cartierTranslatedH1Data C σ L).homologyIso.hom
        ((cartierTranslatedH1Data C σ L).homologyIso.inv
          ((cartierTranslatedH1Data C σ L).π x))) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  apply congrArg ((commonCechTruncationH1 C₀ L hL).baseChange R ℂ _ _)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierTranslatedH1Data, ShortComplex.LeftHomologyData.map_π,
        HomologicalComplex.extend.leftHomologyData_π, cartierFullH1Data,
        ShortComplex.LeftHomologyData.ofEpiOfIsIsoOfMono'_π,
        ShortComplex.moduleCatLeftHomologyData, ModuleCat.ExtendScalars.map_tmul,
        LinearMap.baseChange_tmul]
      rfl

end ArithCoh.Faltings.RiemannRochConstruction
