import RequestProject.Deligne.ArithmeticCartierGenericNorm

/-! Deligne6.1/7.4: SAME original arithmetic section modules under generic
base change. These are the actual module/multiplication arrows needed before
the norm-square descent, not an assumed determinant compatibility. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open ArithCoh.Mumford.OriginalS6Divisor ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct
namespace ArithCoh.Deligne
section SectionCancellation
variable {R S F B P : Type*} [CommRing R] [CommRing S] [CommRing F] [CommRing B]
  [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
  [Algebra R B] [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Canonical tensor cancellation on the actual underlying section modules. -/
private def sectionFieldCancellation :
    (F ⊗[S] ((S ⊗[R] B) ⊗[B] P)) ≃ₗ[F] ((F ⊗[R] B) ⊗[B] P) :=
  (LinearEquiv.baseChange S F _ _
    (algebraModuleBaseChange (R := R) (S := S) (B := B) (P := P))).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S F F P).trans
      (algebraModuleBaseChange (R := R) (S := F) (B := B) (P := P)).symm)

private theorem sectionFieldCancellation_tmul (x : F) (r : S) (b : B) (p : P) :
    sectionFieldCancellation (x ⊗ₜ[S] ((r ⊗ₜ[R] b) ⊗ₜ[B] p)) =
      ((r • x) ⊗ₜ[R] (1 : B)) ⊗ₜ[B] (b • p) := by
  simp only [sectionFieldCancellation,LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,algebraModuleBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    algebraModuleBaseChange_symm_tmul]

private theorem sectionFieldCancellation_unit_coefficient (x : F) (b : B) (p : P) :
    (x ⊗ₜ[R] b) ⊗ₜ[B] p = (x ⊗ₜ[R] (1 : B)) ⊗ₜ[B] (b • p) := by
  apply (algebraModuleBaseChange (R := R) (S := F) (B := B) (P := P)).injective
  simp only [algebraModuleBaseChange_tmul,one_smul]

private theorem sectionFieldCancellation_smul_pure
    (x y : F) (r s : S) (b c : B) (p : P) :
    sectionFieldCancellation (P := P)
      ((x*y) ⊗ₜ[S] ((r ⊗ₜ[R] b) • ((s ⊗ₜ[R] c) ⊗ₜ[B] p))) =
    (Algebra.TensorProduct.cancelBaseChange R S F F B).toLinearEquiv
      (x ⊗ₜ[S] (r ⊗ₜ[R] b)) •
      sectionFieldCancellation (y ⊗ₜ[S] ((s ⊗ₜ[R] c) ⊗ₜ[B] p)) := by
  have hc : (Algebra.TensorProduct.cancelBaseChange R S F F B).toLinearEquiv
      (x ⊗ₜ[S] (r ⊗ₜ[R] b)) = (r • x) ⊗ₜ[R] b := rfl
  have hf : (r*s) • (x*y) = (r • x)*(s • y) := by
    simp only [Algebra.smul_def,map_mul]
    ring
  simp only [hc,TensorProduct.smul_tmul',smul_eq_mul,
    Algebra.TensorProduct.tmul_mul_tmul,sectionFieldCancellation_tmul,mul_one]
  conv_rhs => rw [sectionFieldCancellation_unit_coefficient,smul_smul]
  rw [hf]

private theorem sectionFieldCancellation_smul
    (x y : F) (a : S ⊗[R] B) (n : (S ⊗[R] B) ⊗[B] P) :
    sectionFieldCancellation (P := P) ((x*y) ⊗ₜ[S] (a • n)) =
    (Algebra.TensorProduct.cancelBaseChange R S F F B).toLinearEquiv
      (x ⊗ₜ[S] a) • sectionFieldCancellation (y ⊗ₜ[S] n) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [zero_smul,TensorProduct.tmul_zero,LinearEquiv.map_zero]
  | add a a' ha ha' =>
    simp only [add_smul,TensorProduct.tmul_add,LinearEquiv.map_add,ha,ha']
  | tmul r b =>
    induction n using TensorProduct.induction_on with
    | zero => simp only [smul_zero,TensorProduct.tmul_zero,LinearEquiv.map_zero]
    | add n n' hn hn' =>
      simp only [smul_add,TensorProduct.tmul_add,LinearEquiv.map_add,hn,hn']
    | tmul a p =>
      induction a using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul,smul_zero,TensorProduct.tmul_zero,LinearEquiv.map_zero]
      | add a a' ha ha' =>
        simp only [TensorProduct.add_tmul,smul_add,TensorProduct.tmul_add,LinearEquiv.map_add,ha,ha']
      | tmul s c => exact sectionFieldCancellation_smul_pure x y r s b c p

variable {Q T : Type*}
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
private theorem sectionFieldCancellation_multiplication_pure
    (μ : P ⊗[B] Q ≃ₗ[B] T) (x y : F) (r s : S) (b c : B) (p : P) (q : Q) :
    sectionFieldCancellation (P := T)
      ((x*y) ⊗ₜ[S] extendedInsertion (S ⊗[R] B) μ
        (((r ⊗ₜ[R] b) ⊗ₜ[B] p) ⊗ₜ[S ⊗[R] B] ((s ⊗ₜ[R] c) ⊗ₜ[B] q))) =
    extendedInsertion (F ⊗[R] B) μ
      (sectionFieldCancellation (x ⊗ₜ[S] ((r ⊗ₜ[R] b) ⊗ₜ[B] p)) ⊗ₜ[F ⊗[R] B]
        sectionFieldCancellation (y ⊗ₜ[S] ((s ⊗ₜ[R] c) ⊗ₜ[B] q))) := by
  have hm : μ ((b • p) ⊗ₜ[B] (c • q)) = (b*c) • μ (p ⊗ₜ[B] q) := by
    rw [TensorProduct.smul_tmul_smul,LinearEquiv.map_smul]
  have hf : (r*s) • (x*y) = (r • x)*(s • y) := by
    simp only [Algebra.smul_def,map_mul]
    ring
  simp only [extendedInsertion_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    sectionFieldCancellation_tmul,mul_one]
  rw [hf,hm]

private theorem sectionFieldCancellation_multiplication
    (μ : P ⊗[B] Q ≃ₗ[B] T) (x y : F)
    (n : (S ⊗[R] B) ⊗[B] P) (m : (S ⊗[R] B) ⊗[B] Q) :
    sectionFieldCancellation (P := T)
      ((x*y) ⊗ₜ[S] extendedInsertion (S ⊗[R] B) μ (n ⊗ₜ[S ⊗[R] B] m)) =
    extendedInsertion (F ⊗[R] B) μ
      (sectionFieldCancellation (x ⊗ₜ[S] n) ⊗ₜ[F ⊗[R] B]
        sectionFieldCancellation (y ⊗ₜ[S] m)) := by
  induction n using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul,LinearEquiv.map_zero,TensorProduct.tmul_zero]
  | add n n' hn hn' =>
    simp only [TensorProduct.add_tmul,LinearEquiv.map_add,TensorProduct.tmul_add,hn,hn']
  | tmul a p =>
    induction a using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,LinearEquiv.map_zero,TensorProduct.tmul_zero]
    | add a a' ha ha' =>
      simp only [TensorProduct.add_tmul,LinearEquiv.map_add,TensorProduct.tmul_add,ha,ha']
    | tmul r b =>
      induction m using TensorProduct.induction_on with
      | zero => simp only [LinearEquiv.map_zero,TensorProduct.tmul_zero]
      | add m m' hm hm' =>
        simp only [LinearEquiv.map_add,TensorProduct.tmul_add,hm,hm']
      | tmul a q =>
        induction a using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.zero_tmul,LinearEquiv.map_zero,TensorProduct.tmul_zero]
        | add a a' ha ha' =>
          simp only [TensorProduct.add_tmul,LinearEquiv.map_add,TensorProduct.tmul_add,ha,ha']
        | tmul s c => exact sectionFieldCancellation_multiplication_pure μ x y r s b c p q

variable {H : Type*} [AddCommGroup H] [Module R H]
private def h0GenericSections (e : H ≃ₗ[R] P) :
    (F ⊗[R] H) ≃ₗ[F] ((F ⊗[R] B) ⊗[B] P) :=
  (LinearEquiv.baseChange R F _ _ e).trans
    (algebraModuleBaseChange (R := R) (S := F) (B := B) (P := P)).symm

private theorem h0GenericSections_tmul (e : H ≃ₗ[R] P) (x : F) (h : H) :
    h0GenericSections e (x ⊗ₜ[R] h) = (x ⊗ₜ[R] (1 : B)) ⊗ₜ[B] e h := by
  simp only [h0GenericSections,LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,
    algebraModuleBaseChange_symm_tmul]
end SectionCancellation

private theorem sectionComparison_ext
    {R S F H N P : Type*} [CommRing R] [CommRing S] [CommRing F]
    [Algebra R S] [Algebra S F]
    [AddCommGroup H] [Module R H] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module F P]
    (e : S ⊗[R] H ≃ₗ[S] N) (φ ψ : F ⊗[S] N ≃ₗ[F] P)
    (hgen : ∀ x r h, φ (x ⊗ₜ[S] e (r ⊗ₜ[R] h)) = ψ (x ⊗ₜ[S] e (r ⊗ₜ[R] h))) :
    φ = ψ := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x n =>
    obtain ⟨w,rfl⟩ := e.surjective n
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero,TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add,TensorProduct.tmul_add,ha,hb]
    | tmul r h => exact hgen x r h

section FrameTransport
variable {S F A B P Q : Type*} [CommRing S] [CommRing F] [Algebra S F]
  [CommRing A] [Algebra S A] [CommRing B] [Algebra F B]
  [AddCommGroup P] [Module A P] [Module S P] [IsScalarTower S A P]
  [AddCommGroup Q] [Module F Q]
  (φ : F ⊗[S] A ≃ₐ[F] B) (Φ : F ⊗[S] P ≃ₗ[F] Q)

private def extendedFrameLinear (e : P ≃ₗ[A] A) : Q ≃ₗ[F] B :=
  Φ.symm.trans ((LinearEquiv.baseChange S F _ _ (e.restrictScalars S)).trans φ.toLinearEquiv)

private theorem extendedFrameLinear_tmul (e : P ≃ₗ[A] A) (x : F) (p : P) :
    extendedFrameLinear φ Φ e (Φ (x ⊗ₜ[S] p)) = φ (x ⊗ₜ[S] e p) := by
  simp only [extendedFrameLinear,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.baseChange_tmul,LinearEquiv.restrictScalars_apply]
  rfl

variable [Module B Q]

private theorem extendedFrameLinear_smul
    (hscale : ∀ x y a p, Φ ((x*y) ⊗ₜ[S] (a • p)) = φ (x ⊗ₜ[S] a) • Φ (y ⊗ₜ[S] p))
    (e : P ≃ₗ[A] A) (b : B) (q : Q) :
    extendedFrameLinear φ Φ e (b • q) = b • extendedFrameLinear φ Φ e q := by
  obtain ⟨a,rfl⟩ := φ.surjective b
  obtain ⟨z,rfl⟩ := Φ.surjective q
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero,zero_smul]
  | add a a' ha ha' => simp only [map_add,add_smul,ha,ha']
  | tmul x a =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,smul_zero]
    | add z z' hz hz' => simp only [map_add,smul_add,hz,hz']
    | tmul y p =>
      calc
        _ = extendedFrameLinear φ Φ e (Φ ((x*y) ⊗ₜ[S] (a • p))) :=
          congrArg (extendedFrameLinear φ Φ e) (hscale x y a p).symm
        _ = φ ((x*y) ⊗ₜ[S] e (a • p)) := extendedFrameLinear_tmul φ Φ e _ _
        _ = φ ((x*y) ⊗ₜ[S] (a * e p)) := by rw [map_smul,smul_eq_mul]
        _ = φ ((x ⊗ₜ[S] a) * (y ⊗ₜ[S] e p)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul]
        _ = φ (x ⊗ₜ[S] a) * φ (y ⊗ₜ[S] e p) := map_mul φ _ _
        _ = φ (x ⊗ₜ[S] a) * extendedFrameLinear φ Φ e (Φ (y ⊗ₜ[S] p)) := by
          rw [extendedFrameLinear_tmul]
        _ = _ := (smul_eq_mul _ _).symm

private def extendedFrame
    (hscale : ∀ x y a p, Φ ((x*y) ⊗ₜ[S] (a • p)) = φ (x ⊗ₜ[S] a) • Φ (y ⊗ₜ[S] p))
    (e : P ≃ₗ[A] A) : Q ≃ₗ[B] B where
  __ := (extendedFrameLinear φ Φ e).toAddEquiv
  map_smul' b q := extendedFrameLinear_smul φ Φ hscale e b q

private theorem extendedFrame_tmul
    (hscale : ∀ x y a p, Φ ((x*y) ⊗ₜ[S] (a • p)) = φ (x ⊗ₜ[S] a) • Φ (y ⊗ₜ[S] p))
    (e : P ≃ₗ[A] A) (x : F) (p : P) :
    extendedFrame φ Φ hscale e (Φ (x ⊗ₜ[S] p)) = φ (x ⊗ₜ[S] e p) :=
  extendedFrameLinear_tmul φ Φ e x p
end FrameTransport

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
private local instance : v.asIdeal.IsPrime := v.isPrime
private local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E
private local instance : Algebra (arithmeticCartierLocalBase v) K := originalHeightOneNumberFieldAlgebra v
private local instance : IsScalarTower (𝓞 K) (arithmeticCartierLocalBase v) K :=
  originalHeightOneNumberFieldAlgebra_tower v
attribute [local instance] RestrictScalars.moduleOrig Algebra.TensorProduct.rightAlgebra

-- EXACT canonical scalar-parent constructors from accepted local/generic
-- producers. No transported action: the same tensor Ring/SelfModule/SMul
-- choices are selected before comparing the actual geometric arrows.
private local instance bcLocalAlgebraRing (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommRing (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.instCommRing
private local instance bcLocalAlgebraCommSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommSemiring (arithmeticCartierLocalAlgebra C E v) := (bcLocalAlgebraRing C E v).toCommSemiring
private local instance bcLocalAlgebraSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Semiring (arithmeticCartierLocalAlgebra C E v) := (bcLocalAlgebraRing C E v).toSemiring
private local instance bcLocalAlgebraSelfModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) := Semiring.toModule
private local instance bcLocalAlgebraSelfDistrib (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    DistribMulAction (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (bcLocalAlgebraSelfModule C E v).toDistribMulAction
private local instance bcLocalAlgebraSelfSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    SMul (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (bcLocalAlgebraSelfDistrib C E v).toMulAction.toSMul
private local instance bcLocalAlgebraRight (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra Γ(E.D, ⊤) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.rightAlgebra
private local instance bcLocalAlgebraLeft (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.leftAlgebra

private local instance bcLocalAlgebraSelfTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsScalarTower (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalAlgebra C E v) where
  smul_assoc s b c := Algebra.smul_mul_assoc s b c

private local instance bcLocalSectionsModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance bcLocalSectionsBaseModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance bcLocalSectionsSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
private local instance bcLocalSectionsBaseSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance bcLocalSectionsTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : IsScalarTower (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.isScalarTower_left (R := Γ(E.D, ⊤))
    (R'₂ := arithmeticCartierLocalBase v) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance bcGenericAlgebraRing : CommRing (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.instCommRing
private local instance bcGenericAlgebraSemiring : Semiring (arithmeticCartierGenericAlgebra C E) :=
  (bcGenericAlgebraRing C E).toSemiring
private local instance bcGenericAlgebraCommSemiring : CommSemiring (arithmeticCartierGenericAlgebra C E) :=
  (bcGenericAlgebraRing C E).toCommSemiring
private local instance bcGenericAlgebraRight : Algebra Γ(E.D, ⊤) (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.rightAlgebra
private local instance bcGenericAlgebraLeft : Algebra K (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.leftAlgebra
private local instance bcGenericAlgebraSelf : Module (arithmeticCartierGenericAlgebra C E)
    (arithmeticCartierGenericAlgebra C E) := Semiring.toModule
private local instance bcGenericAlgebraSelfTower : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericAlgebra C E) where
  smul_assoc r a b := Algebra.smul_mul_assoc r a b
private local instance bcGenericSectionsModule (N : C.X.Modules) :
    Module (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.leftModule
private local instance bcGenericSectionsBaseModule (N : C.X.Modules) :
    Module K (arithmeticCartierGenericSections C E N) := TensorProduct.leftModule
private local instance bcGenericSectionsTower (N : C.X.Modules) : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.isScalarTower_left

/-- Actual original local algebra after generic scalar extension, with its
canonical algebra map; no comparison of determinant lines is supplied. -/
def arithmeticCartierGenericAlgebraCancellation :
    (K ⊗[arithmeticCartierLocalBase v] arithmeticCartierLocalAlgebra C E v) ≃ₐ[K]
      arithmeticCartierGenericAlgebra C E :=
  Algebra.TensorProduct.cancelBaseChange (𝓞 K) (arithmeticCartierLocalBase v) K K Γ(E.D, ⊤)

/-- Actual original local coefficient sections after generic scalar extension. -/
def arithmeticCartierGenericSectionCancellation (N : C.X.Modules) :=
  sectionFieldCancellation (R := 𝓞 K) (S := arithmeticCartierLocalBase v) (F := K)
    (B := Γ(E.D, ⊤))
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

/-- Exact original coefficient formula under the canonical algebra cancellation. -/
theorem arithmeticCartierGenericAlgebraCancellation_tmul (x : K)
    (r : arithmeticCartierLocalBase v) (b : Γ(E.D, ⊤)) :
    arithmeticCartierGenericAlgebraCancellation C E v (x ⊗ₜ[arithmeticCartierLocalBase v] (r ⊗ₜ[𝓞 K] b)) =
      (originalHeightOneToNumberField v r * x) ⊗ₜ[𝓞 K] b :=
  Algebra.TensorProduct.cancelBaseChange_tmul _ _ _ _ _ x r b

/-- Exact field change on literal ORIGINAL coefficient sections. -/
theorem arithmeticCartierGenericSectionCancellation_tmul (N : C.X.Modules)
    (x : K) (r : arithmeticCartierLocalBase v) (b : Γ(E.D, ⊤))
    (p : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)) :
    arithmeticCartierGenericSectionCancellation C E v N
      (x ⊗ₜ[arithmeticCartierLocalBase v] ((r ⊗ₜ[𝓞 K] b) ⊗ₜ[Γ(E.D, ⊤)] p)) =
    ((originalHeightOneToNumberField v r * x) ⊗ₜ[𝓞 K] (1 : Γ(E.D, ⊤))) ⊗ₜ[Γ(E.D, ⊤)] (b • p) := by
  exact sectionFieldCancellation_tmul
    (R := 𝓞 K) (S := arithmeticCartierLocalBase v) (F := K) (B := Γ(E.D, ⊤))
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
    x r b p

/-- Generic original H0 sections and literal generic coefficient sections,
through SAME H0LinearEquiv and canonical algebra/module tensor cancellation. -/
def arithmeticCartierH0ToGenericSections (N : C.X.Modules) :=
  h0GenericSections (R := 𝓞 K) (F := K) (B := Γ(E.D, ⊤))
    (H := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
    (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) ((Scheme.Modules.pullback E.ι).obj N))

/-- No scalar is introduced on ANY original supported H0 vector. -/
theorem arithmeticCartierH0ToGenericSections_tmul (N : C.X.Modules) (x : K)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierH0ToGenericSections C E N (x ⊗ₜ[𝓞 K] w) =
      (x ⊗ₜ[𝓞 K] (1 : Γ(E.D, ⊤))) ⊗ₜ[Γ(E.D, ⊤)]
        H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) ((Scheme.Modules.pullback E.ι).obj N) w := by
  exact h0GenericSections_tmul
    (R := 𝓞 K) (F := K) (B := Γ(E.D, ⊤))
    (H := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
    (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) ((Scheme.Modules.pullback E.ι).obj N)) x w

/-- The WHOLE canonical generic section map is EXACTLY the SAME native H0
route. No base-change square or normalizing scalar is supplied as input. -/
theorem arithmeticCartierGenericSectionCancellation_nativeH0_square (N : C.X.Modules) :
    arithmeticCartierGenericSectionCancellation C E v N =
      (arithmeticCartierGenericKToH0 C E v N).trans (arithmeticCartierH0ToGenericSections C E N) := by
  apply sectionComparison_ext
    (R := 𝓞 K) (S := arithmeticCartierLocalBase v) (F := K)
    (H := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (N := arithmeticCartierLocalSections C E v N)
    (P := arithmeticCartierGenericSections C E N)
    (arithmeticCartierH0ToLocalSections C E v N)
  intro x r w
  rw [LinearEquiv.trans_apply,arithmeticCartierGenericKToH0_tmul,
    arithmeticCartierH0ToGenericSections_tmul,
    arithmeticCartierH0ToLocalSections_tmul,
    arithmeticCartierGenericSectionCancellation_tmul]
  rw [one_smul]

/-- WHOLE original geometric multiplication commutes with the produced
local-to-generic section maps, on EVERY local coefficient section. -/
theorem arithmeticCartierGenericSectionCancellation_multiplication
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (x y : K) (n : arithmeticCartierLocalSections C E v L)
    (m : arithmeticCartierLocalSections C E v M) :
    arithmeticCartierGenericSectionCancellation C E v (sheafTensor L M)
      ((x*y) ⊗ₜ[arithmeticCartierLocalBase v]
        arithmeticCartierLocalizedTensor C E v L M hL hM
          (n ⊗ₜ[arithmeticCartierLocalAlgebra C E v] m)) =
    arithmeticCartierGenericTensor C E L M hL hM
      (arithmeticCartierGenericSectionCancellation C E v L (x ⊗ₜ[arithmeticCartierLocalBase v] n)
        ⊗ₜ[arithmeticCartierGenericAlgebra C E]
      arithmeticCartierGenericSectionCancellation C E v M (y ⊗ₜ[arithmeticCartierLocalBase v] m)) := by
  exact sectionFieldCancellation_multiplication
    (R := 𝓞 K) (S := arithmeticCartierLocalBase v) (F := K) (B := Γ(E.D, ⊤))
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤))
    (Q := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤))
    (T := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj (sheafTensor L M), ⊤))
    (arithmeticCartierTensorSections C.toProjectiveFlatRelativeCurve E L M hL hM) x y n m

/-- The produced field section comparison preserves the ACTUAL coefficient
algebra action, through the SAME canonical algebra cancellation. -/
theorem arithmeticCartierGenericSectionCancellation_smul (N : C.X.Modules)
    (x y : K) (a : arithmeticCartierLocalAlgebra C E v)
    (n : arithmeticCartierLocalSections C E v N) :
    arithmeticCartierGenericSectionCancellation C E v N
      ((x*y) ⊗ₜ[arithmeticCartierLocalBase v] (a • n)) =
    (arithmeticCartierGenericAlgebraCancellation C E v).toLinearEquiv
      (x ⊗ₜ[arithmeticCartierLocalBase v] a) •
      arithmeticCartierGenericSectionCancellation C E v N (y ⊗ₜ[arithmeticCartierLocalBase v] n) := by
  exact sectionFieldCancellation_smul
    (R := 𝓞 K) (S := arithmeticCartierLocalBase v) (F := K) (B := Γ(E.D, ⊤))
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
    x y a n

/-- Genuine generic coefficient frame obtained from ANY actual local frame.
Its B_generic-linearity is derived from the PRODUCED coefficient-action square. -/
def arithmeticCartierGenericFrameTransport (N : C.X.Modules)
    (e : arithmeticCartierLocalSections C E v N ≃ₗ[arithmeticCartierLocalAlgebra C E v]
      arithmeticCartierLocalAlgebra C E v) :=
  extendedFrame (arithmeticCartierGenericAlgebraCancellation C E v)
    (arithmeticCartierGenericSectionCancellation C E v N)
    (arithmeticCartierGenericSectionCancellation_smul C E v N) e

/-- Exact coordinate square for EVERY local section under that genuine frame. -/
theorem arithmeticCartierGenericFrameTransport_tmul (N : C.X.Modules)
    (e : arithmeticCartierLocalSections C E v N ≃ₗ[arithmeticCartierLocalAlgebra C E v]
      arithmeticCartierLocalAlgebra C E v) (x : K) (n : arithmeticCartierLocalSections C E v N) :
    arithmeticCartierGenericFrameTransport C E v N e
      (arithmeticCartierGenericSectionCancellation C E v N (x ⊗ₜ[arithmeticCartierLocalBase v] n)) =
    arithmeticCartierGenericAlgebraCancellation C E v (x ⊗ₜ[arithmeticCartierLocalBase v] e n) := by
  exact extendedFrame_tmul (arithmeticCartierGenericAlgebraCancellation C E v)
    (arithmeticCartierGenericSectionCancellation C E v N)
    (arithmeticCartierGenericSectionCancellation_smul C E v N) e x n

/-- Original line geometry produces the local frame,then its genuine generic
frame; neither an original nor a generic frame is an input. -/
def arithmeticCartierGenericFrameFromLocal (N : C.X.Modules) (hN : LocallyRankOne N) :=
  arithmeticCartierGenericFrameTransport C E v N (arithmeticCartierLocalFrame C E v N hN)

/-- Actual geometry-produced generic frame on every original local section. -/
theorem arithmeticCartierGenericFrameFromLocal_tmul (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : K) (n : arithmeticCartierLocalSections C E v N) :
    arithmeticCartierGenericFrameFromLocal C E v N hN
      (arithmeticCartierGenericSectionCancellation C E v N (x ⊗ₜ[arithmeticCartierLocalBase v] n)) =
    arithmeticCartierGenericAlgebraCancellation C E v
      (x ⊗ₜ[arithmeticCartierLocalBase v] arithmeticCartierLocalFrame C E v N hN n) :=
  arithmeticCartierGenericFrameTransport_tmul C E v N (arithmeticCartierLocalFrame C E v N hN) x n

/-- The ORIGINAL local finite basis gives a genuine basis of the SAME
canonical generic algebra under its produced algebra cancellation. -/
def arithmeticCartierGenericBasisFromLocal :
    Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      K (arithmeticCartierGenericAlgebra C E) :=
  ((arithmeticCartierLocalBasis C E v).baseChange K).map
    (arithmeticCartierGenericAlgebraCancellation C E v).toLinearEquiv

/-- Exact rank compatibility is PRODUCED,not assumed or read from a model. -/
theorem arithmeticCartierGenericRank_eq_local :
    Module.finrank K (arithmeticCartierGenericAlgebra C E) =
      Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) := by
  rw [Module.finrank_eq_card_basis (arithmeticCartierGenericBasisFromLocal C E v),Fintype.card_fin]

/-- The genuine coefficient frame derives the original generic section rank. -/
theorem arithmeticCartierGenericSections_rank (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.finrank K (arithmeticCartierGenericSections C E N) =
      Module.finrank K (arithmeticCartierGenericAlgebra C E) :=
  (arithmeticCartierGenericFrameFromLocal C E v N hN).restrictScalars K |>.finrank_eq

end ArithCoh.Deligne
