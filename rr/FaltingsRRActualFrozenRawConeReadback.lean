import FaltingsRRActualFrozenConeCorrection
import FaltingsRRActualFrozenConeExt

/-! SOURCE ONLY / UNCOMPILED. Data-only readback of the SAME original
localized cone functional. Data36 merely appends geometric section receivers
to Data34: its old P/Q, κ, H, scalar-extension and top functional are unchanged.
The only degree transport below is C.codimension_add_one. No trace, sign
comparison, class normalizer or replacement resolution occurs. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex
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


local macro "rawCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "raw34%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData34
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rawExt%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeExt
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "RC" => actualRRFrozenCorrectionConeResolution C hregular hdim w p hp j
local notation "KP" => (rawCorrection% frozenCorrectionPointResolution) C hregular hdim w p hp j
local notation "topN" => (rawCorrection% frozenCorrectionTop) C hregular hdim w p hp j
local notation "topConeN" =>
  (rawCorrection% frozenCorrectionConeKappa) C hregular hdim w p hp j C.dimension ≫ topN

/-- Only equality elimination on the index of the existing extMk. -/
private theorem frozenRawExtMk_degree {D : Type} [CommRing D]
    {M N : ModuleCat D} (P : ProjectiveResolution M) {a b : ℕ} (hab : a=b)
    (g : P.complex.X b ⟶ N)
    (hg : P.complex.d (b+1) b ≫ g = 0)
    (hg' : P.complex.d (a+1) a ≫
      (eqToHom (congrArg P.complex.X hab) ≫ g) = 0) :
    P.extMk (eqToHom (congrArg P.complex.X hab) ≫ g) (a+1) rfl hg' =
      (rawExt% originalLocalExtDegree) hab.symm (P.extMk g (b+1) rfl hg) := by
  subst b
  simp only [eqToHom_refl,Category.id_comp,rawExt% originalLocalExtDegree]

/-- The c+1 component is just the actual N component with its original
index equality. Natural transformation of the degree cast moves it through
B⊗κ followed by the literal equation scalar-extension map. -/
private theorem frozenCorrectionRawTop_degree :
    actualRRFrozenCorrectionRawTop C hregular hdim w p hp j =
      eqToHom (congrArg (RC).complex.X C.codimension_add_one) ≫ topConeN := by
  let u : (RC).complex ⟶ (KP).complex :=
    ((FS).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (((correction36% originalPointAffineConeKappaHom) C E w.embedding j₀).hom) ≫
      (rawCorrection% frozenCorrectionEquationScalar) C hregular hdim w p hp j
  change u.f (C.codimension+1) ≫
      (eqToHom (congrArg (KP).complex.X C.codimension_add_one) ≫ topN) =
    eqToHom (congrArg (RC).complex.X C.codimension_add_one) ≫ (u.f C.dimension ≫ topN)
  rw [← Category.assoc]
  have h := HomologicalComplex.XIsoOfEq_hom_naturality u C.codimension_add_one
  change u.f (C.codimension+1) ≫
      eqToHom (congrArg (KP).complex.X C.codimension_add_one) =
    eqToHom (congrArg (RC).complex.X C.codimension_add_one) ≫ u.f C.dimension at h
  rw [h,Category.assoc]

/-- Closedness and data equality at N are the original stalk top cochain
statements, specialized through exactly the frozen point-index equality. -/
private theorem frozenCorrectionTopN_closed :
    (RC).complex.d (C.dimension+1) C.dimension ≫ topConeN = 0 := by
  simpa only [actualRRFrozenCorrectionConeResolution,
    rawCorrection% frozenCorrectionConeKappa,
    rawCorrection% frozenCorrectionEquationScalar,
    rawCorrection% frozenCorrectionTop,
    raw34% originalPointStalkConeTopHom,
    raw34% originalPointStalkConeEquationHom,
    raw34% originalPointStalkConeKappaHom,
    raw34% originalPointStalkEquationComparison,
    raw34% originalPointStalkTopHom,
    raw34% originalPointStalkConeResolution,
    actualRRFrozenPointChartStalkMap,
    raw34% originalPointAmbientStalk,raw34% originalAmbientPoint,
    raw34% originalPoint,correction36% originalPointAmbientStalk,
    correction36% originalAmbientPoint,correction36% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply,HomologicalComplex.comp_f,Category.assoc] using
    (raw34% originalPointStalkConeTopHom_closed) C E w.embedding j₀

private theorem frozenCorrectionTopN_extMk :
    (RC).extMk topConeN (C.dimension+1) rfl
      (frozenCorrectionTopN_closed C hregular hdim w p hp j) =
    actualRRFrozenOriginalRawConeClassN C hregular hdim w p hp j := by
  dsimp only [actualRRFrozenOriginalRawConeClassN,
    actualRRFrozenOriginalCartierStalkModule,
    actualRRFrozenCorrectionConeResolution,
    rawCorrection% frozenCorrectionConeKappa,
    rawCorrection% frozenCorrectionEquationScalar,
    rawCorrection% frozenCorrectionTop,
    raw34% originalPointStalkConeTopHom,
    raw34% originalPointStalkConeEquationHom,
    raw34% originalPointStalkConeKappaHom,
    raw34% originalPointStalkEquationComparison,
    raw34% originalPointStalkTopHom,
    raw34% originalPointStalkConeResolution,
    HomologicalComplex.comp_f]
  simp only [actualRRFrozenPointChartStalkMap,
    raw34% originalPointAmbientStalk,raw34% originalAmbientPoint,
    raw34% originalPoint,correction36% originalPointAmbientStalk,
    correction36% originalAmbientPoint,correction36% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply,Category.assoc]
  rfl

/-- Exact terminal data identity. The original two-summand raw cone class
is unchanged by naming its c+1 component in the correction source. -/
theorem actualRRFrozenCorrectionRawTop_eq_originalClass :
    (RC).extMk (actualRRFrozenCorrectionRawTop C hregular hdim w p hp j)
      (C.codimension+2) (by omega)
      ((rawCorrection% frozenCorrectionRawTop_closed) C hregular hdim w p hp j k hk) =
    actualRRFrozenOriginalRawConeClass C hregular hdim w p hp j := by
  have hg' : (RC).complex.d ((C.codimension+1)+1) (C.codimension+1) ≫
      (eqToHom (congrArg (RC).complex.X C.codimension_add_one) ≫ topConeN) = 0 := by
    rw [← frozenCorrectionRawTop_degree C hregular hdim w p hp j]
    exact (rawCorrection% frozenCorrectionRawTop_closed) C hregular hdim w p hp j k hk
  calc
    _ = (RC).extMk (eqToHom (congrArg (RC).complex.X C.codimension_add_one) ≫ topConeN)
        ((C.codimension+1)+1) rfl hg' := by
      congr 1
      exact frozenCorrectionRawTop_degree C hregular hdim w p hp j
    _ = (rawExt% originalLocalExtDegree) C.codimension_add_one.symm
        ((RC).extMk topConeN (C.dimension+1) rfl
          (frozenCorrectionTopN_closed C hregular hdim w p hp j)) :=
      frozenRawExtMk_degree RC C.codimension_add_one topConeN
        (frozenCorrectionTopN_closed C hregular hdim w p hp j) hg'
    _ = _ := by rw [frozenCorrectionTopN_extMk]; rfl

end ArithCoh.Faltings.RiemannRochConstruction
