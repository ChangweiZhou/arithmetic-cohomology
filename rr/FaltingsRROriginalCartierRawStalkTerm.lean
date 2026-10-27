import FaltingsRROriginalCartierStalkHomCoordinates
import FaltingsRROriginalCartierSingletonStalkComplex
import FaltingsRROriginalCartierSingletonDehom
import RequestProject.SerreLambda.CommonTwistDualTotalComparison

/-! SOURCE ONLY / UNCOMPILED. The actual common q=0 stalk functional on
raw original Laurent cochains. The basis is the SAME twice-basechanged
arithmetic common resolution basis. The arithmetic comparison below reads
all source coefficients before taking a cycle class or selecting a residue. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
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
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra

local macro "rawStalkCoefficient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "G" => Ev ⋙ FT ⋙ FS
local notation "α₀" => standardChartScalar (𝓞 K) C.dimension i₀
local notation "ρ₀" => ((θ).comp ι₀).comp α₀
local notation "FR" => ModuleCat.extendScalars ρ₀
local notation "QR" => commonTwistPolyData (𝓞 K) C.dimension GI GO ιI C.dimension_pos
local notation "Qσ" => (correction36% originalPointCommonPolyData) C E w.embedding
local notation "GQR" => commonTwistDualTotalCech (𝓞 K) C.dimension GI GO ιI C.dimension_pos
local notation "GQσ" => totG ℂ C.dimension Qσ (allSlots Qσ) (allSlots_ok Qσ)
local notation "rankQ" n => (correction36% originalCommonRank) C E n
local notation "s" n => (s3bDualColumnSign C.dimension n : ℤ)

/-- SAME original Q basis, with exactly the two actual scalar extensions. -/
def originalCartierCommonStalkSourceBasis (m : ℕ) :
    Module.Basis (Fin (rankQ m)) B ((Q).complex.X m) :=
  ((correction36% originalPointAffineCommonBaseChangedBasis) C E w.embedding j₀ m).baseChange B

/-- Raw singleton coefficient, including the original dual-column sign.
This is a functional on the actual localized Q term, not on a substitute
free module. The constructor records its value on the original basis. -/
def originalCartierCommonRawStalkFunctional (m : ℕ) (x : (GQσ).X (m : ℤ)) :
    (Q).complex.X m ⟶ ModuleCat.of B B :=
  ModuleCat.ofHom ((originalCartierCommonStalkSourceBasis C hregular hdim w p hp j m).constr B
    (fun a => s m • θ (originalCartierCommonDualSingletonCoefficient C E w.embedding j₀ m x a)))

theorem originalCartierCommonRawStalkFunctional_basis (m : ℕ)
    (x : (GQσ).X (m : ℤ)) (a : Fin (rankQ m)) :
    originalCartierCommonRawStalkFunctional C hregular hdim w p hp j m x
      (originalCartierCommonStalkSourceBasis C hregular hdim w p hp j m a) =
    s m • θ (originalCartierCommonDualSingletonCoefficient C E w.embedding j₀ m x a) :=
  (originalCartierCommonStalkSourceBasis C hregular hdim w p hp j m).constr_basis _ _ a

/-- Independently defined actual original Laurent/sheaf-total comparison,
singleton/germ, and Hom pairing. No raw coefficient is used to define it. -/
def originalCartierCommonArithmeticStalkTerm (m : ℕ) :
    (FR).obj ((GQR).X (m : ℤ)) ⟶ (HQ).X m :=
  (FR).map ((commonTwistDualTotalIso (𝓞 K) C.dimension GI GO ιI C.dimension_pos).hom.f (m : ℤ)) ≫
    (originalCartierSingletonStalkComplex C E w.embedding j₀
      (commonTwistDualTotalExtended (𝓞 K) C.dimension GI GO ιI)).f (m : ℤ) ≫
    (G).map ((DQ).extendXIso ComplexShape.embeddingUpNat (i := m) rfl).hom ≫
      (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom.f m

/-- The raw functional is the ACTUAL original q=0 map on every arithmetic
cochain. This is before any cycle or homology quotient. It retains the
omegaPN frame in the Hom coordinates and the precise s(m) factor. -/
theorem originalCartierCommonRawStalkFunctional_original (m : ℕ)
    (x : (GQR).X (m : ℤ)) :
    originalCartierCommonArithmeticStalkTerm C hregular hdim w p hp j m
      ((1 : B) ⊗ₜ[𝓞 K,ρ₀] x) =
    originalCartierCommonRawStalkFunctional C hregular hdim w p hp j m
      ((rawStalkCoefficient% cartierCoefficientTerm) (S := ℂ) (QR).dual (m : ℤ) x) := by
  apply ModuleCat.hom_ext
  apply (originalCartierCommonStalkSourceBasis C hregular hdim w p hp j m).ext
  intro a
  rw [originalCartierCommonRawStalkFunctional_basis]
  have hc := commonTwistDualTotalIso_normalization (𝓞 K) C.dimension GI GO ιI
    C.dimension_pos m 0 (Nat.zero_lt_succ _) (m : ℤ) (by simp) x
  have hs := congrArg (fun z => z.val {i₀}) hc
  simp only [Nat.cast_zero, sub_zero, add_zero] at hs
  simp only [originalCartierCommonArithmeticStalkTerm, ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul, originalCartierSingletonStalkComplex_one_tmul]
  -- The original extension coordinate and the singleton are exactly the
  -- two factors in the accepted q=0 normalization above.
  simp only [G, Functor.comp_map, ModuleCat.ExtendScalars.map_tmul]
  rw [originalCartierTotalSingleton_apply]
  change originalCartierCommonStalkHomTerm C hregular hdim w p hp j m
    ((1 : B) ⊗ₜ[T] ((1 : T) ⊗ₜ[R₀]
      ((commonTwistDualTotalSheafCechEquiv (𝓞 K) C.dimension GI GO ιI m 0
        (m : ℤ) rfl)
        ((serreCechComponentProjection (𝓞 K) C.dimension
          (commonTwistDualTotalExtended (𝓞 K) C.dimension GI GO ιI)
          (m : ℤ) ⟨0,Nat.zero_lt_succ _⟩).hom
          ((commonTwistDualTotalIso (𝓞 K) C.dimension GI GO ιI C.dimension_pos).hom.f
            (m : ℤ) x))).val {i₀})))
      ((1 : B) ⊗ₜ[T] ((1 : T) ⊗ₜ[R₀]
        ((correction36% originalPointAffineCommonBasis) C E w.embedding j₀ m a))) = _
  rw [hc]
  simp only [Submodule.coe_smul, Pi.smul_apply, map_zsmul,
    TensorProduct.tmul_zsmul, TensorProduct.zsmul_tmul]
  rw [originalCartierCommonStalkHomTerm_tmul]
  simp only [one_mul]
  rw [originalCartierCommonDualSingletonCoefficient_original]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
