import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdealPullback
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalModuleFrame
import RequestProject.Archimedean.ThetaFamily.OriginalPointIdealFrameTransport

/-!
# The original point-ideal frame on the actual slice of the fixed frame open

The product frame open `W`, its original section `τ`, and its frame proof
remain explicit. The next existence theorem must obtain them together from
`tensorDiagonal_exists_moduleFrame`, retaining that theorem's uniform disk.

On `Uₐ = diagonalSliceSpec a ⁻¹ᵁ W`, the existing framed pullback of
`τ` is transported to the original point ideal restricted from the complex
fibre. The original adjunction-normalized inclusion computes its literal
coefficient. All coherence is proved at abstract scheme and module parameters.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

/-- One literal transported-frame origin, shared by the actual definition and frame proof. -/
private def pointIdealTransportedFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (F : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj F ≅ G) (W : Z.Opens)
    (τ : Γ(F, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(G.restrict (f ⁻¹ᵁ W).ι, ⊤) :=
  (pointIdealLocalTransport f F G e W).hom.app ⊤
    (originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := F.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso F W τ hτ))

private theorem pointIdealTransportedFrame_isFrame {T Z : Scheme.{0}} (f : T ⟶ Z)
    (F : Z.Modules) (G : T.Modules)
    (e : (Scheme.Modules.pullback f).obj F ≅ G) (W : Z.Opens)
    (τ : Γ(F, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn (X := (f ⁻¹ᵁ W).toScheme)
      (M := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤)
      (pointIdealTransportedFrame f F G e W τ hτ) ⊤ :=
  Scheme.Modules.IsFrameOn.map_iso (X := (f ⁻¹ᵁ W).toScheme)
    (M := (Scheme.Modules.pullback (f ∣_ W)).obj (F.restrict W.ι))
    (N := G.restrict (f ⁻¹ᵁ W).ι) (U := ⊤) (V := ⊤)
    (s := originalFramedPullbackSection (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme)
      (M := F.restrict W.ι) (f ∣_ W) (sectionFrameRestrictionUnitIso F W τ hτ))
    (originalFramedPullbackSection_isFrame
      (X := W.toScheme) (Y := (f ⁻¹ᵁ W).toScheme) (M := F.restrict W.ι)
      (f ∣_ W) (sectionFrameRestrictionUnitIso F W τ hτ))
    (pointIdealLocalTransport f F G e W)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "Y" => affineScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
attribute [local instance] sliceSectionAlgebra

/-- The actual point of the actual slice is the original product point.
This identity, rather than a point-map premise, transfers the uniform disk. -/
theorem evaluationSpec_diagonalSliceSpec (z a : ℂ) :
    evaluationSpec C σ hSmooth p z ≫ diagonalSliceSpec C σ hSmooth p a =
      productPoint C σ hSmooth p (z, a) := by
  have he : (evaluation C σ hSmooth p z).comp (diagonalSlice C σ hSmooth p a) =
      evaluationTensor C σ hSmooth p (z, a) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro r s
    change evaluation C σ hSmooth p z
        (r * algebraMap ℂ (SectionRing C σ hSmooth p) (evaluation C σ hSmooth p a s)) =
      evaluation C σ hSmooth p z r * evaluation C σ hSmooth p a s
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [evaluationSpec, diagonalSliceSpec, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((evaluation C σ hSmooth p z).comp
        (diagonalSlice C σ hSmooth p a)).toRingHom) = _
  rw [he]
  rfl

/-- The fixed parameter zero is the original point `p`, with no replacement
of the fixed factor in the eventual divisor line. -/
theorem originalChartPoint_zero : originalChartPoint C σ hSmooth p 0 = p := by
  have hc : (d).chart.symm 0 = (d).center := by
    rw [← (d).map_center]
    exact (d).chart.left_inv (d).mem_source
  change ComplexFibreAffinePoint.toComplexRationalPoint C σ (d).affineOpen
    ((d).chart.symm 0) = p
  rw [hc]
  exact (d).anchor

/-- The fixed diagonal frame open is pulled back along the actual slice. -/
def pointIdealFrameOpen (a : ℂ) (W : (X).Opens) : (Y).Opens :=
  diagonalSliceSpec C σ hSmooth p a ⁻¹ᵁ W

/-- Membership in the sliced frame open is literal product-point membership;
the fixed product disk can therefore be retained by the existence consumer. -/
theorem evaluationSpec_mem_pointIdealFrameOpen (z a : ℂ) (W : (X).Opens) :
    evaluationSpec C σ hSmooth p z default ∈ pointIdealFrameOpen C σ hSmooth p a W ↔
      productPoint C σ hSmooth p (z, a) default ∈ W := by
  change diagonalSliceSpec C σ hSmooth p a (evaluationSpec C σ hSmooth p z default) ∈ W ↔ _
  rw [← evaluationSpec_diagonalSliceSpec C σ hSmooth p z a, Scheme.Hom.comp_apply]

/-- The total map from the inner scheme to the original product scheme. -/
def pointIdealFrameMap (a : ℂ) (W : (X).Opens) :
    (pointIdealFrameOpen C σ hSmooth p a W).toScheme ⟶ X :=
  (pointIdealFrameOpen C σ hSmooth p a W).ι ≫ diagonalSliceSpec C σ hSmooth p a

theorem pointIdealFrameMap_preimage (a : ℂ) (W : (X).Opens) :
    pointIdealFrameMap C σ hSmooth p a W ⁻¹ᵁ W = ⊤ := by
  change (pointIdealFrameOpen C σ hSmooth p a W).ι ⁻¹ᵁ
    pointIdealFrameOpen C σ hSmooth p a W = ⊤
  exact (pointIdealFrameOpen C σ hSmooth p a W).ι_preimage_self

/-- The target is the original point ideal on `complexFibre C σ`, restricted
first along `fromSpec`, then to the actual pulled frame open. -/
abbrev pointIdealFrameModule (a : ℂ) (W : (X).Opens) :=
  (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
    (d).isAffineOpen.fromSpec).restrict (pointIdealFrameOpen C σ hSmooth p a W).ι

/-- The original global ideal inclusion with both actual restriction units. -/
def pointIdealFrameInclusion (a : ℂ) (W : (X).Opens) :
    pointIdealFrameModule C σ hSmooth p a W ⟶
      SheafOfModules.unit (pointIdealFrameOpen C σ hSmooth p a W).toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor (pointIdealFrameOpen C σ hSmooth p a W).ι).map
      ((Scheme.Modules.restrictFunctor (d).isAffineOpen.fromSpec).map
          (originalChartPoint C σ hSmooth p a).val.ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso (d).isAffineOpen.fromSpec).hom) ≫
    (Scheme.Modules.restrictUnitIso (pointIdealFrameOpen C σ hSmooth p a W).ι).hom


/-- The local restricted pullback is transported into the original restricted
point ideal through the accepted inclusion-preserving comparison. -/
def pointIdealFrameTransportIso (a : ℂ) (ha : a ∈ (d).chart.target) (W : (X).Opens) :
    (Scheme.Modules.pullback (diagonalSliceSpec C σ hSmooth p a ∣_ W)).obj
      ((I).restrict W.ι) ≅ pointIdealFrameModule C σ hSmooth p a W :=
  pointIdealLocalTransport (T := Y) (Z := X)
    (diagonalSliceSpec C σ hSmooth p a) I
    (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
      (d).isAffineOpen.fromSpec)
    (diagonalSliceOriginalPointIdealIso C σ hSmooth p a ha) W

/-- The actual original-point frame is the existing framed pullback transported
through the exact local comparison. Its frame proof remains explicit. -/
def pointIdealSliceFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Γ(pointIdealFrameModule C σ hSmooth p a W, ⊤) :=
  pointIdealTransportedFrame (T := Y) (Z := X)
    (diagonalSliceSpec C σ hSmooth p a) I
    (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
      (d).isAffineOpen.fromSpec)
    (diagonalSliceOriginalPointIdealIso C σ hSmooth p a ha) W τ hτ

theorem pointIdealSliceFrame_isFrame (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    Scheme.Modules.IsFrameOn
      («X» := (pointIdealFrameOpen C σ hSmooth p a W).toScheme)
      (M := pointIdealFrameModule C σ hSmooth p a W) (U := ⊤)
      (pointIdealSliceFrame C σ hSmooth p a ha W τ hτ) ⊤ :=
  pointIdealTransportedFrame_isFrame (T := Y) (Z := X)
    (diagonalSliceSpec C σ hSmooth p a) I
    (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
      (d).isAffineOpen.fromSpec)
    (diagonalSliceOriginalPointIdealIso C σ hSmooth p a ha) W τ hτ

/-- Literal normalization of the original inclusion, on the actual sliced open. -/
theorem pointIdealFrameTransportIso_inclusion
    (a : ℂ) (ha : a ∈ (d).chart.target) (W : (X).Opens) :
    (pointIdealFrameTransportIso C σ hSmooth p a ha W).hom ≫
      pointIdealFrameInclusion C σ hSmooth p a W =
    originalPulledInclusion (diagonalSliceSpec C σ hSmooth p a ∣_ W)
      ((Scheme.Modules.restrictFunctor W.ι).map
          (tensorDiagonal C σ hSmooth p).ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso W.ι).hom) := by
  exact pointIdealLocalTransport_inclusion (T := Y) (Z := X)
    (diagonalSliceSpec C σ hSmooth p a) I
    (((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
      (d).isAffineOpen.fromSpec)
    (diagonalSliceOriginalPointIdealIso C σ hSmooth p a ha)
    (tensorDiagonal C σ hSmooth p).ker.toModulesι
    ((Scheme.Modules.restrictFunctor (d).isAffineOpen.fromSpec).map
        (originalChartPoint C σ hSmooth p a).val.ker.toModulesι ≫
      (Scheme.Modules.restrictUnitIso (d).isAffineOpen.fromSpec).hom)
    (diagonalSliceOriginalPointIdealIso_inclusion C σ hSmooth p a ha) W

/-- The literal original point-ideal inclusion coefficient on the actual inner scheme. -/
theorem pointIdealSliceFrame_inclusion (a : ℂ) (ha : a ∈ (d).chart.target)
    (W : (X).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W) :
    (pointIdealFrameInclusion C σ hSmooth p a W).app ⊤
      (pointIdealSliceFrame C σ hSmooth p a ha W τ hτ) =
    (pointIdealFrameMap C σ hSmooth p a W).appLE W ⊤
      (pointIdealFrameMap_preimage C σ hSmooth p a W).ge
      ((tensorDiagonal C σ hSmooth p).ker.toModulesι.app W τ) := by
  have he := congrArg (fun k => k.app ⊤
      (originalFramedPullbackSection (diagonalSliceSpec C σ hSmooth p a ∣_ W)
        (sectionFrameRestrictionUnitIso I W τ hτ)))
    (pointIdealFrameTransportIso_inclusion C σ hSmooth p a ha W)
  exact he.trans (pointIdealPulledFrame_coefficient (T := Y) (Z := X)
    (diagonalSliceSpec C σ hSmooth p a) I W τ hτ
    (tensorDiagonal C σ hSmooth p).ker.toModulesι
    (pointIdealFrameMap_preimage C σ hSmooth p a W))

/-- On the constructed coordinate-frame open, the coefficient is exactly the
pullback of the original restricted tensor coordinate difference. -/
theorem pointIdealSliceFrame_coordinate_inclusion (a : ℂ) (ha : a ∈ (d).chart.target)
    (b : Γ(X, ⊤)) (v : Γ(X, (X).basicOpen b))
    (τ : Γ(I, (X).basicOpen v)) (hτ : Scheme.Modules.IsFrameOn τ ((X).basicOpen v))
    (hι : (tensorDiagonal C σ hSmooth p).ker.toModulesι.app ((X).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v) :
    (pointIdealFrameInclusion C σ hSmooth p a ((X).basicOpen v)).app ⊤
      (pointIdealSliceFrame C σ hSmooth p a ha ((X).basicOpen v) τ hτ) =
    (pointIdealFrameMap C σ hSmooth p a ((X).basicOpen v)).appLE ((X).basicOpen v) ⊤
      (pointIdealFrameMap_preimage C σ hSmooth p a ((X).basicOpen v)).ge
      (coordinateFrameSection C σ hSmooth p b v) := by
  rw [pointIdealSliceFrame_inclusion, hι]

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
