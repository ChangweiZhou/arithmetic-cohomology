import FaltingsRROriginalCartierFiniteTrace
import FaltingsRROriginalCartierConePairing
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Finsupp.Defs

/-! SOURCE ONLY / UNCOMPILED. Scalar extension of the actual finite lifts
into the literal Data29 coefficient-extended common Laurent totals. Only
maps from the existing finite source modules are extended. No tensor-product
isomorphism for an infinite total and no new geometric resolution is used.
The trace equality is proved on pure tensors by its original finite sums. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField Finset
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open ArithCoh.CechSys ArithCoh.Laurent ArithCoh.Projective
open scoped Classical TensorProduct BigOperators
local macro "cartierCoefficientData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section Coefficients
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
private def cartierCoefficientLaurent :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    AddMonoidAlgebra R (Fin (n+1) → ℤ) →+*
      AddMonoidAlgebra S (Fin (n+1) → ℤ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  AddMonoidAlgebra.mapRangeRingHom (Fin (n+1) → ℤ) (algebraMap R S)
private def cartierCoefficientCochain :
    (constSys (Fin (n+1)) R).Cochain →ₗ[R]
      (constSys (Fin (n+1)) S).Cochain where
  toFun x I := cartierCoefficientLaurent (x I)
  map_add' x y := by ext I a; exact map_add (algebraMap R S) _ _
  map_smul' r x := by ext I a; exact map_mul (algebraMap R S) _ _
private def cartierCoefficientAmb :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Amb R n →ₗ[R] Amb S n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  LinearMap.pi fun j => LinearMap.pi fun l =>
    cartierCoefficientCochain.comp ((ev R n j l).restrictScalars R)

private theorem cartierCoefficientCochain_d (x : (constSys (Fin (n+1)) R).Cochain) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierCoefficientCochain ((constSys (Fin (n+1)) R).d x) =
      (constSys (Fin (n+1)) S).d (cartierCoefficientCochain x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext I a
  simp only [cartierCoefficientCochain,cartierCoefficientLaurent,
    System.d_apply,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_zsmul,
    constSys,LinearMap.id_apply,Finset.sum_apply,Finsupp.smul_apply]
  rfl

private theorem cartierCoefficientCochain_mul
    (p : L (Fin (n+1)) R) (x : (constSys (Fin (n+1)) R).Cochain) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierCoefficientCochain (mulCochain p x) =
      mulCochain (cartierCoefficientLaurent (toLaurentAlg p))
        (cartierCoefficientCochain x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext I
  exact map_mul cartierCoefficientLaurent _ _

private def cartierCoefficientPolyData (P : PolyData R n) : PolyData S n where
  rank := P.rank
  deg := P.deg
  mat j b a := cartierCoefficientLaurent (toLaurentAlg (P.mat j b a))
  mat_poly j b a α hα := by
    apply P.mat_poly j b a α
    rw [Finsupp.mem_support_iff] at hα ⊢
    intro h0
    exact hα (by change algebraMap R S ((P.mat j b a) α) = 0; rw [h0,map_zero])
  mat_mul j b a hb ha := by
    have h := congrArg (cartierCoefficientLaurent (R := R) (S := S))
      (P.mat_mul j b a hb ha)
    simpa only [map_sum,map_mul,map_zero] using h

private theorem cartierCoefficientTerm_mem
    (P : PolyData R n) (k : ℤ) (x : totTerm P (allSlots P) k) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierCoefficientAmb x.val ∈
      totTerm (cartierCoefficientPolyData (S := S) P) (allSlots _) k := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro j l
  constructor
  · intro hl
    refine ⟨?_, ?_⟩
    · intro I α hα
      apply ((x.property j l).1 hl).1 I α
      rw [Finsupp.mem_support_iff] at hα ⊢
      intro h0
      exact hα (by change algebraMap R S (x.val j l I α) = 0; rw [h0,map_zero])
    · intro I hI
      change cartierCoefficientLaurent (x.val j l I) = 0
      rw [((x.property j l).1 hl).2 I hI,map_zero]
  · intro hl
    change cartierCoefficientCochain (x.val j l) = 0
    rw [(x.property j l).2 hl,map_zero]

private def cartierCoefficientTerm (P : PolyData R n) (k : ℤ) :
    totTerm P (allSlots P) k →ₗ[R]
      totTerm (cartierCoefficientPolyData (S := S) P) (allSlots _) k where
  toFun x := ⟨cartierCoefficientAmb x.val,cartierCoefficientTerm_mem P k x⟩
  map_add' x y := Subtype.ext (map_add cartierCoefficientAmb _ _)
  map_smul' r x := Subtype.ext (map_smul cartierCoefficientAmb _ _)

private theorem cartierCoefficientAmb_D (P : PolyData R n)
    (v : ℤ → ℤˣ) (h : ℤˣ) (x : Amb R n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierCoefficientAmb (totD P (allSlots P) v h x) =
      totD (cartierCoefficientPolyData (S := S) P) (allSlots _) v h
        (cartierCoefficientAmb x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext j l
  change cartierCoefficientCochain (totD P (allSlots P) v h x j l) = _
  rw [totD_apply,totD_apply]
  split_ifs with hl
  · simp only [map_add,map_zsmul,map_sum,cartierCoefficientCochain_d,
      cartierCoefficientCochain_mul,cartierCoefficientPolyData,cartierCoefficientAmb,
      LinearMap.pi_apply,LinearMap.comp_apply,ev_apply]
  · exact map_zero _

private theorem cartierCoefficientPairing (P : PolyData R n) (k : ℤ)
    (y x : Amb R n) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing (cartierCoefficientPolyData (S := S) P) k
      (cartierCoefficientAmb y) (cartierCoefficientAmb x) =
        algebraMap R S (localTotPairing P k y x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [localTotPairing,totPairing_apply,cartierCoefficientPolyData,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  change laurentPairing _ (cartierCoefficientCochain (x j l))
    (cartierCoefficientCochain (y (-j) l)) = algebraMap R S (laurentPairing _ _ _)
  unfold laurentPairing laurentTrace
  change (cartierCoefficientLaurent (toLaurentAlg (x j l (pre n _))) *
    cartierCoefficientLaurent (toLaurentAlg (y (-j) l (suf n _)))) (topExp n) = _
  rw [← map_mul]
  rfl

private def cartierExtendFinite {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] [SMulCommClass R S W] (f : V →ₗ[R] W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    S ⊗[R] V →ₗ[S] W :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  AlgebraTensorModule.lift
    { toFun := fun a => a • f
      map_add' := by intro a b; ext v; simp only [LinearMap.add_apply,
        LinearMap.smul_apply,add_smul]
      map_smul' := by intro a b; ext v; simp only [LinearMap.smul_apply,smul_smul] }

@[simp] private theorem cartierExtendFinite_tmul
    {V W : Type} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] [SMulCommClass R S W] (f : V →ₗ[R] W) (a : S) (v : V) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cartierExtendFinite f (a ⊗ₜ[R] v) = a • f v :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl
end Coefficients

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hI" => E.cartier
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "M" => commonCechFiniteModel C₀ I hI
local notation "S" => arithmeticSerreTarget C I hI
local notation "N" => arithmeticSerreTargetFiniteModel C I hI
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "f" => (Scheme.Modules.pushforward C.embedding).map u
local notation "c" => (C.codimension : ℤ)
local notation "Q" => commonTwistPolyData R C.dimension F G f C.dimension_pos
local notation "Qσ" => (cartierCoefficientData% originalPointCommonPolyData) C E σ
local instance : (F).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
local instance : (G).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- Actual coefficient map on the original common primal total. -/
def originalCartierCommonPrimalCoefficients (k : ℤ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totT R C.dimension Q (allSlots Q) (allSlots_ok Q)).X k →ₗ[R]
      (totT ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).X k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierCoefficientTerm Q k

/-- Actual coefficient map on the original common transposed total. -/
def originalCartierCommonDualCoefficients (k : ℤ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (totG R C.dimension Q (allSlots Q) (allSlots_ok Q)).X k →ₗ[R]
      (totG ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).X k :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierCoefficientTerm (Q).dual k

/-- Pure coefficient extension of the original finite ideal source lift. -/
def originalCartierFinitePrimalTermComplex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[R] (M).P1)) →ₗ[ℂ]
      (totT ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).X 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierExtendFinite (S := ℂ) (cartierExtendFinite (S := K)
    ((originalCartierCommonPrimalCoefficients C E σ 1).comp
      (originalCartierFinitePrimalTerm C E)))

/-- Pure coefficient extension of the original finite SI target lift. -/
def originalCartierFiniteDualTermComplex :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[R] (N).P0)) →ₗ[ℂ]
      (totG ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)).X c :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cartierExtendFinite (S := ℂ) (cartierExtendFinite (S := K)
    ((originalCartierCommonDualCoefficients C E σ c).comp
      (originalCartierFiniteDualTerm C E)))

/-- Both scalar extensions preserve the literal all-column finite residue
sum, with no abstract duality or scalar-normalization input. -/
theorem originalCartierFiniteTrace_complex_evaluation
    (y : ℂ ⊗[K] (K ⊗[R] (N).P0)) (x : ℂ ⊗[K] (K ⊗[R] (M).P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing Qσ c
      (originalCartierFiniteDualTermComplex C E σ y).val
      (originalCartierFinitePrimalTermComplex C E σ x).val =
    originalComplexDualTerm σ (M).P1
      ((originalComplexConeHom (K := K) (originalCartierFiniteTrace C E)).f0 y) x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero,Submodule.coe_zero,LinearMap.zero_apply]
  | add y y' hy hy' => simp only [map_add,Submodule.coe_add,LinearMap.add_apply,hy,hy']
  | tmul z y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero,Submodule.coe_zero,LinearMap.zero_apply]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add,map_add,Submodule.coe_add,
        LinearMap.add_apply,hy,hy']
    | tmul a y =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero,Submodule.coe_zero]
      | add x x' hx hx' => simp only [map_add,Submodule.coe_add,hx,hx']
      | tmul w x =>
        induction x using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.tmul_zero,map_zero,Submodule.coe_zero]
        | add x x' hx hx' => simp only [TensorProduct.tmul_add,map_add,
            Submodule.coe_add,hx,hx']
        | tmul b x =>
          simp only [originalCartierFiniteDualTermComplex,originalCartierFinitePrimalTermComplex,
            cartierExtendFinite_tmul,LinearMap.comp_apply,Submodule.coe_smul,
            map_smul,LinearMap.smul_apply,originalComplexConeHom,
            originalConeScalarExtensionHom,LinearMap.baseChange_tmul,
            originalComplexDualTerm_evaluation]
          rw [← originalCartierFiniteTrace_evaluation C E y x]
          have h := cartierCoefficientPairing (S := ℂ) Q c
            (originalCartierFiniteDualTerm C E y).val
            (originalCartierFinitePrimalTerm C E x).val
          change _ = _ at h
          rw [h]
          simp only [smul_eq_mul,map_mul,Algebra.smul_def]
          ring

/-- The original S6 PA1 value is the SAME common all-column pairing of
these actual scalar-extended finite-model representatives. -/
theorem originalCartierCommonTrace_pointPairing1
    (y : TwoTermH0 (complexDifferential (K := K) (N).d))
    (x : ℂ ⊗[K] (K ⊗[R] (M).P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing1 C I hI σ
      (originalRRFiniteModelPointH0 C₀ S (arithmeticSerreTarget_locallyRankOne C I hI) N σ y)
      (originalRRFiniteModelPointH1 C₀ I hI M σ (Submodule.Quotient.mk x)) =
    localTotPairing Qσ c
      (originalCartierFiniteDualTermComplex C E σ y.val).val
      (originalCartierFinitePrimalTermComplex C E σ x).val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalCartierFiniteTrace_pointPairing1,originalCartierFiniteTrace_complex_evaluation]
end ArithCoh.Faltings.RiemannRochConstruction
