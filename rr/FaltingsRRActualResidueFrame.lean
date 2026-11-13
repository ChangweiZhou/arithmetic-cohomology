import FaltingsRRActualResidueLCIChart
import RequestProject.SerreLambda.ArithmeticSerreTarget
import RequestProject.SerreLambda.LineInverseNaturality

/-! Actual original frames for the residue/Jacobian norm producer.
The final consumer is actualRRHorizontalConstant_canonical_restriction and then
the approved line-bundle actualFaltingsRiemannRoch. These are coordinates on the
genuine omegaAdj tensor the genuine inverse Cartier ideal. No residue-duality
or Jacobian conclusion is supplied or claimed here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

private def tensorOriginalCoordinates {X : Scheme.{0}} {F G : X.Modules}
    {I : Type} (U : I → X.Opens) (A : ∀ k, ModuleTrivialOn F (U k))
    (B : ∀ k, ModuleTrivialOn G (U k)) (hU : (⨆ k, U k) = ⊤) (k : I) :
    ModuleTrivialOn (sheafTensor F G) (U k) where
  e := tensorLineCoordinate U A B hU k
  res W W' hW h s := by
    change chartSections _ k (h.trans hW)
      ((tensorLineFrameIso U A B hU).hom.app W'
        ((sheafTensor F G).presheaf.map (homOfLE h).op s)) = _
    calc
      _ = chartSections _ k (h.trans hW)
          (chartRes h ((tensorLineFrameIso U A B hU).hom.app W s)) :=
        congrArg (chartSections _ k (h.trans hW))
          (PresheafOfModules.naturality_apply
            (tensorLineFrameIso U A B hU).hom.val (homOfLE h).op s)
      _ = _ := chartSections_res _ k hW h _

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

abbrev actualResidueFrameIndex := C.regularImmersion.ι × Fin (C.dimension + 1) × C.X

def actualResidueFrameOpen (k : actualResidueFrameIndex C) : C.X.Opens :=
  (conormalCover C k.1 ⊓
    (C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)) ⊓
    lineInverseCover (immersionIdealSheaf E.ι) E.cartier k.2.2

theorem actualResidueFrameOpen_covers : (⨆ k, actualResidueFrameOpen C E k) = ⊤ := by
  apply top_unique
  intro x hx
  have hn : x ∈ ⨆ j, conormalCover C j := by rw [C.regularImmersion.cover]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hn
  have hp : C.embedding x ∈ ⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i := by
    rw [ArithCoh.Projective.standardOpen_covers]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp
  exact Opens.mem_iSup.mpr ⟨(j,i,x), ⟨⟨hj,hi⟩,(E.cartier x).choose_spec.1⟩⟩

def actualResidueNormalCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (arithmeticNormalDeterminant C) (actualResidueFrameOpen C E k) :=
  (lineCoordinatesOfRestrictionIso
    (chartRestrictIso (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k.1)).mono
      (inf_le_left.trans inf_le_left)

def actualResidueAmbientCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (arithmeticAmbientCanonical C) (actualResidueFrameOpen C E k) :=
  (lineCoordinatesOfRestrictionIso (pullbackLocalFrame C.embedding
    (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (ArithCoh.Projective.PNTwist_restrict (𝓞 K) C.dimension (-((C.dimension : ℤ)+1)) k.2.1))).mono
      (inf_le_left.trans inf_le_right)

def actualResidueOmegaCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (omegaAdj C) (actualResidueFrameOpen C E k) :=
  tensorOriginalCoordinates (actualResidueFrameOpen C E) (actualResidueNormalCoordinates C E)
    (actualResidueAmbientCoordinates C E) (actualResidueFrameOpen_covers C E) k

def actualResidueInverseCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (actualResidueFrameOpen C E k) where
  e W hW := chartSections (inverseLineFrameCocycle
    (lineInverseCover (immersionIdealSheaf E.ι) E.cartier)
    (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier)) k.2.2
      (hW.trans inf_le_right)
  res W W' hW h s := chartSections_res _ _ _ h s

/-- The original Cartier section whose inverse coordinate is being used. -/
def actualResidueCartierGenerator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    Γ(immersionIdealSheaf E.ι, W) :=
  ((lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k.2.2).e
    W (hW.trans inf_le_right)).symm 1

/-- The inverse generator has pairing exactly one with the SAME original
Cartier section. This fixes t⁻¹ before defining the residue/Jacobian map. -/
theorem actualResidueCartierGenerator_inverse_pairing (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (lineInverseSectionPairing (immersionIdealSheaf E.ι) E.cartier).app W
      (actualResidueCartierGenerator C E k W hW)
      (((actualResidueInverseCoordinates C E k).e W hW).symm 1) = 1 := by
  rw [lineInverseSectionPairing_coordinates (immersionIdealSheaf E.ι) E.cartier
    k.2.2 W (hW.trans inf_le_right)]
  change _ * (actualResidueInverseCoordinates C E k).e W hW
    (((actualResidueInverseCoordinates C E k).e W hW).symm 1) = 1
  simp only [actualResidueCartierGenerator, LinearEquiv.apply_symm_apply, mul_one]

/-- The genuine omegaAdj(E) line, fixed by the original Cartier ideal inverse. -/
def actualHorizontalResidueLine : C.X.Modules :=
  arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier

/-- A produced frame on the actual line, before inserting the Jacobian. -/
def actualHorizontalResidueCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (actualHorizontalResidueLine C E) (actualResidueFrameOpen C E k) :=
  tensorOriginalCoordinates (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E) k

/-- The coordinate frame is a genuine sheaf isomorphism on the original open. -/
def actualHorizontalResidueFrame (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueLine C E).restrict (actualResidueFrameOpen C E k).ι ≅
      SheafOfModules.unit (actualResidueFrameOpen C E k).toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor (actualResidueFrameOpen C E k).ι).mapIso
    (tensorLineFrameIso (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
      (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E)) ≪≫
    chartRestrictIso _ k

/-- The actual omegaAdj(E)|E sheaf, obtained by the original divisor pullback. -/
def actualHorizontalResidueRestriction : E.D.Modules :=
  (Scheme.Modules.pullback E.ι).obj (actualHorizontalResidueLine C E)

/-- Its actual restriction frame is pulled back from the original normalized
frame; the divisor's structure map, rather than an abstract substitute, is used. -/
def actualHorizontalResidueRestrictionFrame (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueRestriction C E).restrict
      (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).ι ≅
    SheafOfModules.unit (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).toScheme.ringCatSheaf :=
  pullbackLocalFrame E.ι (actualHorizontalResidueLine C E) _
    (actualHorizontalResidueFrame C E k)

theorem actualHorizontalResidueRestrictionFrame_covers :
    (⨆ k, E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) = ⊤ := by
  apply top_unique
  intro z hz
  have h : E.ι z ∈ ⨆ k, actualResidueFrameOpen C E k := by
    rw [actualResidueFrameOpen_covers]; trivial
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨k, hk⟩

/-- Its normalization is exactly the original normal, ambient and inverse
Cartier coordinates, on genuine tensor-sheaf sections. -/
theorem actualHorizontalResidueCoordinates_tmul (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k)
    (n : Γ(arithmeticNormalDeterminant C, W)) (a : Γ(arithmeticAmbientCanonical C, W))
    (t : Γ(lineInverse (immersionIdealSheaf E.ι) E.cartier, W)) :
    (actualHorizontalResidueCoordinates C E k).e W hW
      (sheafTensorSection _ _ W
        (sheafTensorSection _ _ W (n ⊗ₜ[Γ(C.X,W)] a) ⊗ₜ[Γ(C.X,W)] t)) =
      (actualResidueNormalCoordinates C E k).e W hW n *
      (actualResidueAmbientCoordinates C E k).e W hW a *
      (actualResidueInverseCoordinates C E k).e W hW t := by
  change tensorLineCoordinate _ _ _ _ k W hW _ = _
  rw [tensorLineCoordinate_tmul]
  change tensorLineCoordinate _ _ _ _ k W hW _ * _ = _
  rw [tensorLineCoordinate_tmul]

end ArithCoh.Faltings.RiemannRochConstruction
