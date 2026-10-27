import FaltingsRROriginalCartierSingletonOriginalHom
import FaltingsRROriginalCartierStalkHomConeCoordinates
import FaltingsRROriginalCartierSingletonStalkComplex
import RequestProject.SerreLambda.S3BSerreDualTotalComparison

/-! SOURCE ONLY / UNCOMPILED.
The unit companion of the original raw common stalk term.  The two scalar
extensions, original source basis, omegaPN frame, and s3bDualColumnSign are
unchanged. The arithmetic singleton map is independently the original
Laurent/sheaf-total isomorphism followed by the actual singleton and germ.
No cycle or trace normalization is an input.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical TensorProduct BigOperators
local macro "unitStalkData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "unitStalkCoeff%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => C.dimension
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "GX" => arithmeticSerrePushforward C₀ O hO
local instance : (GX).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
attribute [local instance] coordinateAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
variable (k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
local notation "i" => (unitStalkData% originalPointChart) C E σ k
local notation "T" => (unitStalkData% originalPointAffineRing) C
local notation "PR" => s3bPolyData R N GX C.dimension_pos
local notation "GPR" => s3bDualTotalCech R N GX C.dimension_pos
local notation "rankP" m => (unitStalkData% originalRank) C m
local notation "cL" => (unitStalkCoeff% cartierCoefficientLaurent) (R := R) (S := ℂ) (n := N)

/-- Literal unit Hom pairing on the retained normalized section basis. -/
private theorem cartierUnitHom_coordinate_basis (m : ℕ)
    (s : Γ(s3bAffineDualTerm R N GX m,standardOpen R N i))
    (a : Fin (rankP m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (omegaCoefficientFrame R N (standardOpen R N i) i le_rfl).hom
      (s3bAffineHomRowTermEquiv R N GX (standardOpen R N i) i le_rfl m s
        ((unitStalkData% originalPointAffineSourceBasis) C E σ k m a)) =
    twistCoord (s3bAffineDualDegree R N GX m) i le_rfl
      ((twistSumπ R N (fun _ : Fin (rankP m) =>
        s3bAffineDualDegree R N GX m) a).app _ s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change twistCoord (-((N:ℤ)+1)) i le_rfl
    (twistSumSectionHomEquiv
      (fun _ : Fin (rankP m) => -((unitStalkData% originalDegree) C m : ℤ))
      (-((N:ℤ)+1)) i le_rfl s
      ((unitStalkData% originalPointAffineSourceBasis) C E σ k m a)) = _
  rw [twistCoord_twistSumSectionHomEquiv]
  simp only [unitStalkData% originalPointAffineSourceBasis,Module.Basis.map_apply]
  simp only [← twistSumSectionEquiv_apply,LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply,Pi.single_apply]
  simp

/-- The original unit q=0 Laurent/sheaf Hom coefficient square on EVERY
arithmetic cochain. The target is the original affine polynomial ring;
no point evaluation or residue is used. -/
theorem originalCartierUnitDualSingletonCoefficient_original (m : ℕ)
    (x : (GPR).X (m:ℤ)) (a : Fin (rankP m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitDualSingletonCoefficient C E σ k m
      ((unitStalkCoeff% cartierCoefficientTerm) (S := ℂ) (PR).dual (m:ℤ) x) a =
    (unitStalkData% originalPointAffineScalar) C E σ k
      ((omegaCoefficientFrame R N (standardOpen R N i) i le_rfl).hom
        (s3bAffineHomRowTermEquiv R N GX (standardOpen R N i) i le_rfl m
          (show Γ(s3bAffineDualTerm R N GX m,standardOpen R N i) from by
            simpa only [stdInter,Finset.inf_singleton] using
              (s3bDualColumnActual R N GX C.dimension_pos m 0 (m:ℤ) (by simp) x).val {i})
          ((unitStalkData% originalPointAffineSourceBasis) C E σ k m a))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc := congrArg (fun q => (q a).val {i})
    (s3bDualColumnActual_laurent R N GX C.dimension_pos m 0 (m:ℤ) (by simp) x)
  change ΛC (s3bAffineDualDegree R N GX m)
      (fun I => (twistSumπ R N _ a).app _
        ((s3bDualColumnActual R N GX C.dimension_pos m 0 (m:ℤ) (by simp) x).val I)) {i} =
      x.val (m:ℤ) a {i} at hc
  rw [ΛC_pos _ _ (Finset.singleton_nonempty i)] at hc
  change originalCartierSingletonLaurentDehom C E σ k
    ⟨cL (toLaurentAlg (x.val (m:ℤ) a {i})),_⟩ = _
  rw [← hc,originalCartierSingletonLaurentDehom_section,
    cartierUnitHom_coordinate_basis]
  rfl

end ArithCoh.Faltings.RRPointOriginalApplication

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "PA" => s3bAffineSectionResolution (𝓞 K) C.dimension GO
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "DU" => s3bDualSheafComplex (𝓞 K) C.dimension GO
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "HP" => (P).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl
local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra

local notation "G" => Ev ⋙ FT ⋙ FS
local notation "α₀" => standardChartScalar (𝓞 K) C.dimension i₀
local notation "ρ₀" => ((θ).comp ι₀).comp α₀
local notation "FR" => ModuleCat.extendScalars ρ₀
local notation "PR" => s3bPolyData (𝓞 K) C.dimension GO C.dimension_pos
local notation "PUσ" => (correction36% originalPointPolyData) C w.embedding
local notation "GPR" => s3bDualTotalCech (𝓞 K) C.dimension GO C.dimension_pos
local notation "GPσ" => totG ℂ C.dimension PUσ (allSlots PUσ) (allSlots_ok PUσ)
local notation "rankP" n => (correction36% originalRank) C n
local notation "s" n => (s3bDualColumnSign C.dimension n : ℤ)

/-- The SAME original unit basis after exactly the two fixed extensions. -/
def originalCartierUnitStalkSourceBasis (m : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Module.Basis (Fin (rankP m)) B ((P).complex.X m) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((correction36% originalPointAffineBaseChangedBasis) C E w.embedding j₀ m).baseChange B

/-- Original unit singleton coefficient with the prescribed dual-column
sign, as a functional on the actual twice-extended source module. -/
def originalCartierUnitRawStalkFunctional (m : ℕ) (x : (GPσ).X (m:ℤ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (P).complex.X m ⟶ ModuleCat.of B B :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom ((originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).constr B
    (fun a => s m • θ (originalCartierUnitDualSingletonCoefficient C E w.embedding j₀ m x a)))

theorem originalCartierUnitRawStalkFunctional_basis (m : ℕ)
    (x : (GPσ).X (m:ℤ)) (a : Fin (rankP m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitRawStalkFunctional C hregular hdim w p hp j m x
      (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m a) =
    s m • θ (originalCartierUnitDualSingletonCoefficient C E w.embedding j₀ m x a) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).constr_basis _ _ a

/-- Independently the actual original total isomorphism, singleton and germ,
and the canonical unit Hom coordinates. No raw coefficient defines this map. -/
def originalCartierUnitArithmeticStalkTerm (m : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (FR).obj ((GPR).X (m:ℤ)) ⟶ (HP).X m :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (FR).map ((s3bSerreDualTotalIso (𝓞 K) C.dimension GO C.dimension_pos).hom.f (m:ℤ)) ≫
    (originalCartierSingletonStalkComplex C E w.embedding j₀
      (s3bSerreDualExtended (𝓞 K) C.dimension GO)).f (m:ℤ) ≫
    (G).map ((DU).extendXIso ComplexShape.embeddingUpNat (i := m) rfl).hom ≫
      (originalCartierUnitStalkHomIso C hregular hdim w p hp j).hom.f m

/-- Equality on 1 tensor EVERY original arithmetic cochain. In particular
this is the input needed for the actual raw complex comparison, not only
an equality on the κ class or on cohomology. -/
theorem originalCartierUnitRawStalkFunctional_original (m : ℕ)
    (x : (GPR).X (m:ℤ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierUnitArithmeticStalkTerm C hregular hdim w p hp j m
      ((1:B) ⊗ₜ[𝓞 K,ρ₀] x) =
    originalCartierUnitRawStalkFunctional C hregular hdim w p hp j m
      ((unitStalkCoeff% cartierCoefficientTerm) (S := ℂ) (PR).dual (m:ℤ) x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply (originalCartierUnitStalkSourceBasis C hregular hdim w p hp j m).ext
  intro a
  rw [originalCartierUnitRawStalkFunctional_basis]
  have hc := s3bSerreDualTotalIso_normalization (𝓞 K) C.dimension GO
    C.dimension_pos m 0 (Nat.zero_lt_succ _) (m:ℤ) (by simp) x
  simp only [Nat.cast_zero,sub_zero,add_zero] at hc
  simp only [originalCartierUnitArithmeticStalkTerm,ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul,originalCartierSingletonStalkComplex_one_tmul]
  simp only [G,Functor.comp_map,ModuleCat.ExtendScalars.map_tmul]
  rw [originalCartierTotalSingleton_apply]
  change originalCartierUnitStalkHomTerm C hregular hdim w p hp j m
    ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀]
      ((s3bDualSheafCechEquiv (𝓞 K) C.dimension GO m 0 (m:ℤ) rfl)
        ((serreCechComponentProjection (𝓞 K) C.dimension
          (s3bSerreDualExtended (𝓞 K) C.dimension GO)
          (m:ℤ) ⟨0,Nat.zero_lt_succ _⟩).hom
          ((s3bSerreDualTotalIso (𝓞 K) C.dimension GO C.dimension_pos).hom.f
            (m:ℤ) x))).val {i₀})))
      ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀]
        ((correction36% originalPointAffineSourceBasis) C E w.embedding j₀ m a))) = _
  rw [hc]
  simp only [Submodule.coe_smul,Pi.smul_apply,map_zsmul,
    TensorProduct.tmul_zsmul,TensorProduct.zsmul_tmul]
  rw [originalCartierUnitStalkHomTerm_tmul]
  simp only [one_mul]
  rw [originalCartierUnitDualSingletonCoefficient_original]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
