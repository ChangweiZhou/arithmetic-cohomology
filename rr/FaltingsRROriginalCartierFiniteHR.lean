import FaltingsRROriginalCartierCycleLift
import FaltingsRROriginalCartierUnitTrace
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! SOURCE ONLY / UNCOMPILED. The direct O_K→C finite-model homology
coordinate is the mapped ORIGINAL kernel/cokernel homology data. The only
comparison with the existing twice-extended finite point model is the
original cancelBaseChange map. No cohomology equivalence is supplied and
no arbitrary total cycle is asserted to belong to the finite lift image. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.DRR.Divisor
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Actual cycle class in the usual Mathlib homology; no complement. -/
def originalCartierTotalCycleClass {R : Type} [CommRing R]
    (A : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    (x : A.X k) (hx : A.d k (k+1) x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    A.homology k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (A.sc k).homologyπ ((A.sc k).moduleCatCyclesIso.inv
    (⟨x,by simpa using hx⟩ : LinearMap.ker (A.sc k).g.hom))

private theorem cartierTotalCycleClass_data {R : Type} [CommRing R]
    (A : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    (h : (A.sc k).LeftHomologyData) (z : h.K) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalCycleClass A k (h.i z)
        (by have hw := congrArg (fun f => f z) h.wi; simpa using hw) =
      h.homologyIso.inv (h.π z) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (ModuleCat.mono_iff_injective h.homologyIso.hom).1 inferInstance
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  change h.homologyIso.hom ((A.sc k).homologyπ _) = h.π z
  rw [← ModuleCat.comp_apply,h.homologyπ_comp_homologyIso_hom,ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective h.i).1 inferInstance
  rw [← ModuleCat.comp_apply,h.cyclesIso_hom_comp_i]
  rw [← ModuleCat.comp_apply,(A.sc k).moduleCatCyclesIso_inv_iCycles]
  rfl

/-- Actual naturality on cycle representatives, retaining the same map. -/
theorem originalCartierTotalCycleClass_map {R : Type} [CommRing R]
    {A B : CochainComplex (ModuleCat R) ℤ} (f : A ⟶ B) (k : ℤ)
    (x : A.X k) (hx : A.d k (k+1) x = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    homologyMap f k (originalCartierTotalCycleClass A k x hx) =
      originalCartierTotalCycleClass B k (f.f k x)
        (by rw [← ModuleCat.comp_apply,← f.comm,ModuleCat.comp_apply,hx,map_zero]) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let u := (shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) k).map f
  change ShortComplex.homologyMap u ((A.sc k).homologyπ _) = (B.sc k).homologyπ _
  rw [← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective (B.sc k).iCycles).1 inferInstance
  rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i]
  simp only [ModuleCat.comp_apply,← ModuleCat.comp_apply,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

private theorem cartierTotalCycleClass_add_boundary {R : Type} [CommRing R]
    (A : CochainComplex (ModuleCat R) ℤ) (k : ℤ)
    (x : A.X k) (hx : A.d k (k+1) x = 0) (b : A.X (k-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalCycleClass A k (x + A.d (k-1) k b)
      (by rw [map_add, hx, ← ModuleCat.comp_apply, A.d_comp_d]; simp) =
    originalCartierTotalCycleClass A k x hx := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (ModuleCat.mono_iff_injective (A.sc k).moduleCatHomologyIso.hom).1 inferInstance
  simp only [originalCartierTotalCycleClass,← ModuleCat.comp_apply,
    ShortComplex.π_moduleCatCyclesIso_hom,ModuleCat.comp_apply,
    ← ModuleCat.comp_apply,Iso.inv_hom_id,ModuleCat.id_apply]
  apply (Submodule.Quotient.eq _).2
  refine ⟨b,?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sub,Submodule.coe_add]
  change A.d (k-1) k b = x + A.d (k-1) k b - x
  abel

section DirectFinite
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
variable {V W : Type} [AddCommGroup V] [Module (𝓞 K) V]
  [AddCommGroup W] [Module (𝓞 K) W] {d : V →ₗ[(𝓞 K)] W}
  (M : FiniteProjectiveModel (𝓞 K) d) (c : ℤ)
local notation "B" => (BC).obj (serreTranslatedFiniteModel M c)

private def cartierFiniteH0Data :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((B).sc c).LeftHomologyData := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (((serreTranslatedFiniteModel M c).sc' (c-1) c (c+1)).map F).LeftHomologyData
  exact (HomologicalComplex.extend.leftHomologyData (twoTermCochain M.d)
    (ComplexShape.embeddingUpIntGE c) (i := 0) (j := 0) (k := 1)
    (by simp) (by rfl) (by simp) (by rfl) (by simp)
    (twoTermCochainH0Data M.d)).map F

private def cartierFiniteH1Data :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((B).sc (c+1)).LeftHomologyData := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (((serreTranslatedFiniteModel M c).sc' c (c+1) (c+2)).map F).LeftHomologyData
  exact (HomologicalComplex.extend.leftHomologyData (twoTermCochain M.d)
    (ComplexShape.embeddingUpIntGE c) (i := 0) (j := 1) (k := 2)
    (by simp) (by rfl) (by simp) (by rfl) (by simp; omega)
    (twoTermCochainH1Data M.d)).map F

/-- Mapped original kernel data, in the untranslated sign convention. -/
def originalCartierDirectFiniteH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology c ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH0 M.d :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierFiniteH0Data σ M c).homologyIso.toLinearEquiv
/-- Mapped original FULL cokernel, before any torsion is removed. -/
def originalCartierDirectFiniteH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology (c+1) ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH1 M.d :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierFiniteH1Data σ M c).homologyIso.toLinearEquiv

private def cartierDoubleH0ToDirect :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 ((M.d.baseChange K).baseChange ℂ) ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH0 M.d :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)).symm.trans
    (((originalFiniteH0BaseChange (F := K) M.d).symm.baseChange K ℂ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ _))
private def cartierDoubleH1ToDirect :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 ((M.d.baseChange K).baseChange ℂ) ≃ₗ[ℂ] ℂ ⊗[R] TwoTermH1 M.d :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalFiniteH1BaseChange (F := ℂ) (M.d.baseChange K)).trans
    (((originalFiniteH1BaseChange (F := K) M.d).baseChange K ℂ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ _))

/-- Canonical finite H0 class with the existing double-extension input. -/
def originalCartierFiniteH0Class
    (x : TwoTermH0 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology c :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierDirectFiniteH0 σ M c).symm (cartierDoubleH0ToDirect σ M x)
/-- Canonical finite H1 class with the existing double-extension input. -/
def originalCartierFiniteH1Class
    (x : TwoTermH1 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology (c+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierDirectFiniteH1 σ M c).symm (cartierDoubleH1ToDirect σ M x)

/-- Literal degree-zero representative of the preceding homology class. -/
def originalCartierFiniteH0Cycle
    (x : TwoTermH0 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).X c :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierFiniteH0Data σ M c).i (cartierDoubleH0ToDirect σ M x)
/-- Literal degree-one representative; H1 remains the full cokernel. -/
def originalCartierFiniteH1Cycle (x : ℂ ⊗[K] (K ⊗[R] M.P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).X (c+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierFiniteH1Data σ M c).i
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ M.P1 x)

theorem originalCartierFiniteH0Cycle_closed
    (x : TwoTermH0 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).d c (c+1) (originalCartierFiniteH0Cycle σ M c x) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact congrArg (fun f => f (cartierDoubleH0ToDirect σ M x))
    (cartierFiniteH0Data σ M c).wi

theorem originalCartierFiniteH1Cycle_closed (x : ℂ ⊗[K] (K ⊗[R] M.P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).d (c+1) (c+2) (originalCartierFiniteH1Cycle σ M c x) = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact congrArg (fun f => f
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R K ℂ ℂ M.P1 x))
      (cartierFiniteH1Data σ M c).wi

theorem originalCartierFiniteH0Class_cycle
    (x : TwoTermH0 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalCycleClass B c (originalCartierFiniteH0Cycle σ M c x)
      (originalCartierFiniteH0Cycle_closed σ M c x) =
      originalCartierFiniteH0Class σ M c x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [cartierTotalCycleClass_data]
  change (cartierFiniteH0Data σ M c).homologyIso.inv
    (((F).map (𝟙 _)) (cartierDoubleH0ToDirect σ M x)) = _
  rw [(F).map_id]
  rfl

theorem originalCartierFiniteH1Class_cycle (x : ℂ ⊗[K] (K ⊗[R] M.P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTotalCycleClass B (c+1) (originalCartierFiniteH1Cycle σ M c x)
      (originalCartierFiniteH1Cycle_closed σ M c x) =
      originalCartierFiniteH1Class σ M c (Submodule.Quotient.mk x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [cartierTotalCycleClass_data]
  apply congrArg (cartierFiniteH1Data σ M c).homologyIso.inv
  induction x using TensorProduct.induction_on with
  | zero => simp [cartierDoubleH1ToDirect]
  | add x y hx hy => simpa only [map_add,Submodule.Quotient.mk_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    induction x using TensorProduct.induction_on with
    | zero => simp [cartierDoubleH1ToDirect]
    | add x y hx hy => simpa only [TensorProduct.tmul_add,map_add,Submodule.Quotient.mk_add] using congrArg₂ (·+·) hx hy
    | tmul a x =>
      simp only [cartierFiniteH1Data,ShortComplex.LeftHomologyData.map_π,
        HomologicalComplex.extend.leftHomologyData_π,twoTermCochainH1Data,
        cartierDoubleH1ToDirect,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
        originalFiniteH1BaseChange_mk_tmul,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        ModuleCat.ExtendScalars.map_tmul,LinearMap.baseChange_tmul]
      rfl
end DirectFinite

section OriginalHR
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ) (c : ℤ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "BC" => (ModuleCat.extendScalars (algebraMap (𝓞 K) ℂ)).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "B" => (BC).obj (serreTranslatedFiniteModel M c)

/-- Direct finite-model homology to the ORIGINAL point H0. -/
def originalCartierFinitePointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology c ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierDirectFiniteH0 σ M c).trans
    (((actualCanonicalModelH0 C M).baseChange (𝓞 K) ℂ _ _).trans
      (arithmeticPointH0 C σ L hL))
/-- Direct finite-model homology to the ORIGINAL full point H1. -/
def originalCartierFinitePointH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (B).homology (c+1) ≃ₗ[ℂ]
    HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierDirectFiniteH1 σ M c).trans
    (((actualCanonicalModelH1 C hL M).baseChange (𝓞 K) ℂ _ _).trans
      (arithmeticPointH1 C σ L hL))

theorem originalCartierFinitePointH0_class
    (x : TwoTermH0 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierFinitePointH0 C L hL M σ c (originalCartierFiniteH0Class σ M c x) =
      originalRRFiniteModelPointH0 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierFinitePointH0,originalCartierFiniteH0Class,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem originalCartierFinitePointH1_class
    (x : TwoTermH1 ((M.d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierFinitePointH1 C L hL M σ c (originalCartierFiniteH1Class σ M c x) =
      originalRRFiniteModelPointH1 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierFinitePointH1,originalCartierFiniteH1Class,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl
end OriginalHR
end ArithCoh.Faltings.RiemannRochConstruction
