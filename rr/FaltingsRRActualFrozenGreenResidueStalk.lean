import FaltingsRRActualCanonicalGreenResidueVector
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! SOURCE ONLY / UNCOMPILED. Literal ambient stalk lift of the SAME frozen
Green parameter. W is not asserted to come from an ambient affine open.
The sole choice below uses the surjectivity of the original closed-immersion
stalk map. Its image is fixed to the actual tG germ; it is not chosen by trace,
residue, derivative, determinant, or norm. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))

/-- SAME actual frozen equation germ on the original curve stalk. -/
def actualRRFrozenGreenEquationGerm : (Xσ).presheaf.stalk xj :=
  (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩)
    ((Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1)

/-- Genuine ambient lift through the actual closed-immersion stalk map.
This choice has a prescribed image, not a prescribed residue or trace. -/
def actualRRFrozenGreenAmbientStalkLift : (Pσ).presheaf.stalk (iσ xj) :=
  Classical.choose ((iσ).stalkMap_surjective xj
    (actualRRFrozenGreenEquationGerm
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW))

/-- Exact augmentation equation for this lift. No ambient presentation for
W and no comparison scalar is a hypothesis. -/
theorem actualRRFrozenGreenAmbientStalkLift_image :
    (iσ).stalkMap xj
      (actualRRFrozenGreenAmbientStalkLift
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW) =
      actualRRFrozenGreenEquationGerm
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW :=
  Classical.choose_spec ((iσ).stalkMap_surjective xj
    (actualRRFrozenGreenEquationGerm
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW))

/-- Evaluating the chosen lift is literally evaluating tG, by composition
of the ORIGINAL stalk maps. In particular no independent point functional
has been introduced. -/
theorem actualRRFrozenGreenAmbientStalkLift_pointValue :
    Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)
      (actualRRFrozenGreenAmbientStalkLift
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW) =
    Scheme.stalkClosedPointTo (q[j]).val
      (actualRRFrozenGreenEquationGerm
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW) := by
  rw [Scheme.stalkClosedPointTo_comp]
  change Scheme.stalkClosedPointTo (q[j]).val
    ((iσ).stalkMap xj (actualRRFrozenGreenAmbientStalkLift
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW)) = _
  rw [actualRRFrozenGreenAmbientStalkLift_image]

/-- The actual frozen parameter remains regular in the actual curve stalk;
this is the existing affine regular-equation theorem followed by localization. -/
theorem actualRRFrozenGreenEquationGerm_regular (hW : IsAffineOpen W) :
    actualRRFrozenGreenEquationGerm C hregular hdim hSmooth w P A hConnected
      p hp j W hWG hqW ∈ nonZeroDivisors ((Xσ).presheaf.stalk xj) := by
  let x : W := ⟨xj,hqW ⟨_,rfl⟩⟩
  letI := (Xσ).presheaf.algebra_section_stalk x
  letI := hW.isLocalization_stalk x
  exact (IsLocalization.nonZeroDivisors_le_comap
    (hW.primeIdealOf x).asIdeal.primeCompl ((Xσ).presheaf.stalk xj))
      (actualRRCanonicalFrozenGreenEquation_regular
        C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)

/-- The original rational-point stalk functional has precisely the curve
maximal ideal as kernel. Locality supplies this before any residue theory. -/
theorem actualRRFrozenGreenPointStalk_kernel :
    RingHom.ker (Scheme.stalkClosedPointTo (q[j]).val).hom =
      IsLocalRing.maximalIdeal ((Xσ).presheaf.stalk xj) := by
  ext z
  rw [RingHom.mem_ker,IsLocalRing.mem_maximalIdeal,
    ← isUnit_map_iff (Scheme.stalkClosedPointTo (q[j]).val).hom z]
  simp only [isUnit_iff_ne_zero,not_not]

include hSmooth hConnected in
/-- The actual point ideal on W is the prime used by its stalk localization.
This keeps the existing Green point ideal and the geometric point fixed. -/
theorem actualRRFrozenGreenPoint_chartPrime (hW : IsAffineOpen W) :
    (hW.primeIdealOf ⟨xj,hqW ⟨_,rfl⟩⟩).asIdeal = (q[j]).val.ker.ideal ⟨W,hW⟩ := by
  let x : W := ⟨xj,hqW ⟨_,rfl⟩⟩
  letI := (Xσ).presheaf.algebra_section_stalk x
  letI := hW.isLocalization_stalk x
  rw [← IsLocalization.AtPrime.comap_maximalIdeal
    ((Xσ).presheaf.stalk xj) (hW.primeIdealOf x).asIdeal]
  rw [← actualRRFrozenGreenPointStalk_kernel
    C hregular hdim hSmooth w P A hConnected p hp j]
  rw [RingHom.comap_ker,Scheme.Hom.ker_apply]
  have hh := Scheme.germ_stalkClosedPointTo (q[j]).val W (hqW ⟨_,rfl⟩)
  let e := (Spec (CommRingCat.of ℂ)).presheaf.mapIso
      (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (q[j]).val
        (hqW ⟨_,rfl⟩)).symm).op ≪≫ Scheme.ΓSpecIso (CommRingCat.of ℂ)
  change RingHom.ker
    (((Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩) ≫
      Scheme.stalkClosedPointTo (q[j]).val).hom) = _
  rw [hh]
  exact RingHom.ker_comp_of_injective ((q[j]).val.app W).hom
    e.commRingCatIsoToRingEquiv.injective

/-- SAME tG germ generates the entire supported point maximal ideal.
There is no assertion that the whole finite E has one point before taking
this actual stalk. -/
theorem actualRRFrozenGreenEquationGerm_maximalIdeal (hW : IsAffineOpen W) :
    IsLocalRing.maximalIdeal ((Xσ).presheaf.stalk xj) =
      Ideal.span {actualRRFrozenGreenEquationGerm
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW} := by
  let x : W := ⟨xj,hqW ⟨_,rfl⟩⟩
  letI := (Xσ).presheaf.algebra_section_stalk x
  letI := hW.isLocalization_stalk x
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
    (hW.primeIdealOf x).asIdeal ((Xσ).presheaf.stalk xj),
    actualRRFrozenGreenPoint_chartPrime C hregular hdim hSmooth w P A hConnected
      p hp j W hWG hqW hW,
    actualRRCanonicalFrozenGreenEquation_ideal
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG,
    Ideal.map_span,Set.image_singleton]
  rfl

/-- The lifted ambient equation cuts the original curve stalk down to the
SAME rational-point maximal ideal. This is an actual ideal preimage identity. -/
theorem actualRRFrozenGreenAmbientStalkLift_pointIdeal (hW : IsAffineOpen W) :
    (IsLocalRing.maximalIdeal ((Xσ).presheaf.stalk xj)).comap ((iσ).stalkMap xj).hom =
      RingHom.ker ((iσ).stalkMap xj).hom ⊔
        Ideal.span {actualRRFrozenGreenAmbientStalkLift
          C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW} := by
  rw [actualRRFrozenGreenEquationGerm_maximalIdeal
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW,
    ← actualRRFrozenGreenAmbientStalkLift_image
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW,
    ← Set.image_singleton,← Ideal.map_span,
    Ideal.comap_map_of_surjective _ ((iσ).stalkMap_surjective xj)]
  exact sup_comm _ _

/-- The actual ambient lift appended to the original immersion kernel
cuts out the ambient rational point maximal ideal, with its actual image fixed. -/
theorem actualRRFrozenGreenAmbientStalkLift_maximalIdeal (hW : IsAffineOpen W) :
    RingHom.ker ((iσ).stalkMap xj).hom ⊔
        Ideal.span {actualRRFrozenGreenAmbientStalkLift
          C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW} =
      IsLocalRing.maximalIdeal ((Pσ).presheaf.stalk (iσ xj)) := by
  rw [← actualRRFrozenGreenAmbientStalkLift_pointIdeal
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW]
  ext z
  change ((iσ).stalkMap xj) z ∈ IsLocalRing.maximalIdeal ((Xσ).presheaf.stalk xj) ↔
    z ∈ IsLocalRing.maximalIdeal ((Pσ).presheaf.stalk (iσ xj))
  simp only [IsLocalRing.mem_maximalIdeal,isUnit_map_iff]

end ArithCoh.Faltings.RiemannRochConstruction

/- The next NONTRIVIAL attachment is intentionally not asserted here:
localize the original immersion equation family at this same ambient point,
append actualRRFrozenGreenAmbientStalkLift, identify its Cartier row with the
original ideal-frame row, and apply the retained signed appended Ext boundary.
The resulting quotient class must still be matched to the original dual
cone and TOTAL point class. Stalk surjectivity alone is not that equality. -/
