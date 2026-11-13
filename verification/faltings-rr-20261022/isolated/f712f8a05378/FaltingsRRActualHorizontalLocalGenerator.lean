import FaltingsRRActualHorizontalOriginalGenerator
import FaltingsRRActualHorizontalSupportQuotient
import FaltingsRRActualLocalSupportKernel

/-! Source-only final affine transport of the ORIGINAL arithmetic generator.
No supplied principal equation, quotient comparison, or replacement point.
Both original producer caches are accepted. This consumer is uncompiled until
the central owner runs its frozen check. No prior source was modified. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualAffine%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalAffineIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualQuotient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSupportQuotient
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Opaque proof receiver only: the existing original ΓSpec kernel equivalence
and existing ideal-image lemmas, with no arithmetic frame normalization opened. -/
private theorem actualRRHorizontalAffine_specKernelTop_receiver
    {R₀ B₀ : CommRingCat.{0}} (μ : R₀ ⟶ B₀) (z : R₀)
    (hNative : RingHom.ker μ.hom = Ideal.span {z}) :
    (Spec.map μ).ker.ideal ⟨⊤, isAffineOpen_top (Spec R₀)⟩ =
      Ideal.span {(Scheme.ΓSpecIso R₀).inv z} := by
  have hk : RingHom.ker (Spec.map μ).appTop.hom =
      (RingHom.ker μ.hom).comap (Scheme.ΓSpecIso R₀).hom.hom := by
    ext x
    constructor
    · intro hx
      exact (originalSpecKernelSectionsAddEquiv μ ⟨x, hx⟩).property
    · intro hx
      let v : RingHom.ker μ.hom := ⟨(Scheme.ΓSpecIso R₀).hom x, hx⟩
      have hv : (Scheme.ΓSpecIso R₀).inv ((Scheme.ΓSpecIso R₀).hom x) ∈
          RingHom.ker (Spec.map μ).appTop.hom :=
        ((originalSpecKernelSectionsAddEquiv μ).symm v).property
      exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso R₀) x) ▸ hv
  rw [Scheme.Hom.ker_apply]
  change RingHom.ker (Spec.map μ).appTop.hom = _
  let eR : Γ(Spec R₀, ⊤) ≃+* R₀ := (Scheme.ΓSpecIso R₀).commRingCatIsoToRingEquiv
  have heR : (eR : Γ(Spec R₀, ⊤) →+* R₀) = (Scheme.ΓSpecIso R₀).hom.hom :=
    Iso.commRingCatIsoToRingEquiv_toRingHom (Scheme.ΓSpecIso R₀)
  rw [hk, ← heR, Ideal.comap_coe eR (RingHom.ker μ.hom),
    ← Ideal.map_symm eR, hNative, Ideal.map_span, Set.image_singleton]
  rfl

/-- Typed receiver for the existing ideal restriction equality.  Keeping the
scheme and ideal opaque avoids normalizing the arithmetic tensor presentation. -/
private theorem actualRRHorizontalAffine_restrictSpan_receiver
    {X : Scheme.{0}} (I : X.IdealSheafData) (W V : X.affineOpens)
    (h : W.1 ≤ V.1) (z : Γ(X, V.1)) (hz : I.ideal V = Ideal.span {z}) :
    I.ideal W = Ideal.span {(X.presheaf.map (homOfLE h).op) z} := by
  rw [← I.map_ideal h, hz, Ideal.map_span, Set.image_singleton]
  rfl

/-- Typed receiver for the already-proved open Cartesian kernel equality.
This transports only the given original generator; it constructs no new frame. -/
private theorem actualRRHorizontalAffine_openPullbackSpan_receiver
    {X Y U V : Scheme.{0}}
    (f : X ⟶ Y) (f' : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
    [IsOpenImmersion iV] [QuasiCompact f]
    (H : IsPullback f' iU iV f) (W : V.affineOpens)
    (z : Γ(V, W.1)) (hz : f'.ker.ideal W = Ideal.span {z}) :
    f.ker.ideal ⟨iV ''ᵁ W.1, W.2.image_of_isOpenImmersion iV⟩ =
      Ideal.span {(iV.appIso W.1).inv z} := by
  have hk := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV H W
  have hmap := congrArg (Ideal.map (iV.appIso W.1).inv.hom) hk
  rw [Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (iV.appIso W.1).inv).2] at hmap
  rw [← hmap, hz, Ideal.map_span, Set.image_singleton]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)
  (e : (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "j" => (i ∣_ U)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "Q" => (V).toScheme.presheaf.obj (Opposite.op ⊤)
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local instance : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance localGeneratorSourceAlgebra : Algebra (𝓞 K) S :=
  (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance localGeneratorQuotientAlgebra : Algebra S Q := (j).appTop.hom.toAlgebra
local instance localGeneratorBaseQuotientAlgebra : Algebra (𝓞 K) Q :=
  ((j).appTop.hom.comp (algebraMap (𝓞 K) S)).toAlgebra
local instance localGeneratorTower : IsScalarTower (𝓞 K) S Q :=
  IsScalarTower.of_algebraMap_eq' rfl
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "ε" => (Algebra.TensorProduct.map (.id ℂ ℂ)
  (IsScalarTower.toAlgHom (𝓞 K) S Q)).toRingHom
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "t" => ((actualGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion (u) :=
  (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ

include hdim hp hU in
/-- The previously proved source-action identity transports the same actual
kernel span to the accepted chart convention. -/
private theorem actualRRHorizontalAffine_chartActionKernel_span :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    RingHom.ker ε = Ideal.span {s (t)} := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  let P (α : Algebra (𝓞 K) S) : Prop :=
    letI : Algebra (𝓞 K) S := α
    letI : Algebra S Q := (j).appTop.hom.toAlgebra
    letI : Algebra (𝓞 K) Q :=
      ((j).appTop.hom.comp (algebraMap (𝓞 K) S)).toAlgebra
    letI : IsScalarTower (𝓞 K) S Q := IsScalarTower.of_algebraMap_eq' rfl
    RingHom.ker ((Algebra.TensorProduct.map (.id ℂ ℂ)
      (IsScalarTower.toAlgHom (𝓞 K) S Q)).toRingHom) =
      Ideal.span {(Algebra.TensorProduct.includeRight.toRingHom :
        S →+* ℂ ⊗[𝓞 K] S)
        (((actualGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e) ()).val}
  have hNative : P ((actualAffine% actualRRHorizontalAffine_sourceAlgebra)
      (C := C) (U := U)) := by
    exact (actualGenerator% actualRRHorizontalAffine_originalTensorKernel_span)
      C p U e hdim hp hU σ
  exact Eq.mp (congrArg P
    ((actualTensorChart% actualRRHorizontalAffine_topSectionAlgebra) C U).symm) hNative

include hdim hp hU in
/-- The actual ΓSpecIso transports the original tensor kernel and its literal
generator to top sections of its spectrum. -/
private theorem actualRRHorizontalAffine_specKernelTop_span :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    (Spec.map (CommRingCat.ofHom ε)).ker.ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S)))⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))} := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  exact actualRRHorizontalAffine_specKernelTop_receiver (CommRingCat.ofHom ε) (s (t))
    (actualRRHorizontalAffine_chartActionKernel_span C p U e hdim hp hU σ)

include hdim hp hU in
/-- Existing ideal restriction transports the same equation to any affine
subopen of this SAME original tensor chart. -/
private theorem actualRRHorizontalAffine_specKernel_span :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    ∀ W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens,
      (Spec.map (CommRingCat.ofHom ε)).ker.ideal W =
      Ideal.span {((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
        (homOfLE (le_top : W.1 ≤ ⊤)).op)
          ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t)))} := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  intro W
  exact actualRRHorizontalAffine_restrictSpan_receiver
    (Spec.map (CommRingCat.ofHom ε)).ker W ⟨⊤, isAffineOpen_top _⟩
    (le_top : W.1 ≤ ⊤)
    ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t)))
    (actualRRHorizontalAffine_specKernelTop_span C p U e hdim hp hU σ)

variable (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
local notation "E" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp

/-- The original support has precisely the transported original arithmetic
equation on the image affine open. This uses the same quotient square. -/
private theorem actualRRHorizontalAffine_originalSupport_span :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    ∀ W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens,
      (arithmeticComplexSupportInclusion C σ (E)).ker.ideal
          ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩ =
        Ideal.span {((u).appIso W.1).inv
          (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
            (homOfLE (le_top : W.1 ≤ ⊤)).op)
            ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))} := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  intro W
  exact actualRRHorizontalAffine_openPullbackSpan_receiver
    (arithmeticComplexSupportInclusion C σ (E)) (Spec.map (CommRingCat.ofHom ε))
    ((actualQuotient% actualRRHorizontalAffine_originalSupportChart)
      C p U hU σ hregular hdim hp) (u)
    ((actualQuotient% actualRRHorizontalAffine_originalSupportCartesian)
      C p U hU σ hregular hdim hp) W
    (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
      (homOfLE (le_top : W.1 ≤ ⊤)).op)
      ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))
    (actualRRHorizontalAffine_specKernel_span C p U e hdim hp hU σ W)

attribute [local instance] coordinateAlgebra

/-- On an affine open isolating one of the SAME original split points, the
point ideal has the SAME transported arithmetic generator. -/
private theorem actualRRHorizontalAffine_originalPoint_span :
    letI : IsAffine U.toScheme := hU
    letI : IsAffine (V).toScheme := hU.preimage i
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : IsIntegral (E).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Field (primeHorizontalGenericField C (E)) := primeHorizontalGenericField_field C (E)
    letI : FiniteDimensional K (primeHorizontalGenericField C (E)) :=
      primeHorizontalGenericField_finite C (E)
    letI : Algebra.IsSeparable K (primeHorizontalGenericField C (E)) :=
      primeHorizontalGenericField_separable C (E)
    ∀ W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens,
      ∀ a : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        (∀ b, b ≠ a → (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (u) ''ᵁ W.1) →
        (primeHorizontalOriginalPoint C (E) σ a).val.ker.ideal
            ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩ =
          Ideal.span {((u).appIso W.1).inv
            (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
              (homOfLE (le_top : W.1 ≤ ⊤)).op)
              ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))} := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (V).toScheme := hU.preimage i
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : IsIntegral (E).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C (E)) := primeHorizontalGenericField_field C (E)
  letI : FiniteDimensional K (primeHorizontalGenericField C (E)) :=
    primeHorizontalGenericField_finite C (E)
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C (E)) :=
    primeHorizontalGenericField_separable C (E)
  intro W a hAway
  exact (primeHorizontalActualSupport_ideal_eq_point C (E) σ
    ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩ a hAway).symm.trans
    (actualRRHorizontalAffine_originalSupport_span C p U e hdim hp hU σ hregular W)

#print axioms actualRRHorizontalAffine_restrictSpan_receiver
#print axioms actualRRHorizontalAffine_openPullbackSpan_receiver
#print axioms actualRRHorizontalAffine_specKernelTop_receiver
#print axioms actualRRHorizontalAffine_chartActionKernel_span
#print axioms actualRRHorizontalAffine_specKernelTop_span
#print axioms actualRRHorizontalAffine_specKernel_span
#print axioms actualRRHorizontalAffine_originalSupport_span
#print axioms actualRRHorizontalAffine_originalPoint_span
end ArithCoh.Faltings.RiemannRochConstruction
