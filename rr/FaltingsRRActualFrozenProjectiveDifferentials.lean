import FaltingsRRActualFrozenPacketStalkScalars
import FaltingsRRActualFrozenComplexWedge
import FaltingsRROriginalProjectiveSignedWedgeTransition

/-! SOURCE ONLY / UNCOMPILED. Actual original projective overlap and its
signed differential transition at the SAME ambient stalk. Both chart labels
and the original twist transition function remain literal. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean
open scoped Classical TensorProduct

local macro "packetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "packetOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (p : (packetLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (packetLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (packetLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((packetLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (packetOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj
local notation "Poly" => MvPolynomial (Fin C.dimension) ℂ

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a)
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (((packetOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j)).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "U" => complexProjectiveAmbientChartOpen C₀ w.embedding i
local notation "hU" => complexProjectiveAmbientChart_isAffine C₀ w.embedding i
local notation "ePoly" => complexProjectiveAmbientPolynomialAlgEquiv C₀ w.embedding i


open ArithCoh.Projective ArithCoh.Geom Opposite
local macro "crossPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "i₀" => (crossPoint% originalPointChart) C E w.embedding j₀
local notation "P₀" => space (𝓞 K) C.dimension
local notation "πP" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "V₀" => standardOpen (𝓞 K) C.dimension i ⊓
  standardOpen (𝓞 K) C.dimension i₀
local notation "εB" => Scheme.stalkClosedPointTo ((qj).val ≫ iσ)
local instance : Algebra B ℂ := (εB).hom.toAlgebra
local instance : Algebra ℂ B := actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j
local notation "ΩB" => KaehlerDifferential ℂ B
local notation "VB" => ModuleCat.of ℂ (ℂ ⊗[B] ΩB)
local notation "dc" => actualRRFrozenComplexAmbientDifferential C hregular hdim w p hp j
local notation "ρi" => actualRRFrozenPacketAmbientPolynomialScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "ρ₀" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j

include hRange hqW in
/-- Both ORIGINAL projective opens contain the SAME arithmetic image. -/
theorem actualRRFrozenProjectiveOverlap_mem : yj ∈ πP ⁻¹ᵁ V₀ := by
  constructor
  · exact actualRRFrozenPacketAmbientChart_mem C hregular hdim w p hp j i a r W hRange hqW
  · have h0 := (crossPoint% originalPointAmbient_mem_chart) C E w.embedding j₀
    simpa only [crossPoint% originalAmbientPoint,crossPoint% originalPoint,
      ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
      Scheme.Hom.comp_apply] using h0

local notation "hov" => actualRRFrozenProjectiveOverlap_mem
  C hregular hdim w p hp j i a r W hRange hqW

/-- The actual overlap restriction, original ambient projection, then germ.
This ring map retains the original projective transition function. -/
def actualRRFrozenProjectiveOverlapScalar : Γ(P₀,V₀) →+* B :=
  ((Pσ).presheaf.germ (πP ⁻¹ᵁ V₀) yj hov).hom.comp ((πP).app V₀).hom
local notation "χ" => actualRRFrozenProjectiveOverlapScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "θ" => (εB).hom.comp χ

/-- Naturality of the actual projection and germ on the common open. -/
private theorem overlapScalar_restrict
    (l : Fin (C.dimension+1)) (hl : V₀ ≤ standardOpen (𝓞 K) C.dimension l)
    (s : Γ(P₀,standardOpen (𝓞 K) C.dimension l)) :
    χ (resO hl s) =
      (Pσ).presheaf.germ (πP ⁻¹ᵁ standardOpen (𝓞 K) C.dimension l) yj
        (hl hov) ((πP).app _ s) := by
  have hn := ConcreteCategory.congr_hom
    ((πP).c.naturality (homOfLE hl).op) s
  change (πP).app V₀ ((P₀).presheaf.map (homOfLE hl).op s) =
    (Pσ).presheaf.map ((TopologicalSpace.Opens.map (πP).base).map (homOfLE hl)).op
      ((πP).app _ s) at hn
  change (Pσ).presheaf.germ _ yj hov ((πP).app V₀ (resO hl s)) = _
  rw [hn,(Pσ).presheaf.germ_res_apply]

private theorem overlapScalar_packet_coordinate (v : Fin C.dimension) :
    χ (resO (inf_le_left : V₀ ≤ standardOpen (𝓞 K) C.dimension i)
      (coordinateSection (𝓞 K) C.dimension i (i.succAbove v))) = ρi (MvPolynomial.X v) := by
  rw [overlapScalar_restrict,actualRRFrozenPacketAmbientPolynomialScalar_X]

private theorem overlapScalar_point_coordinate (v : Fin C.dimension) :
    χ (resO (inf_le_right : V₀ ≤ standardOpen (𝓞 K) C.dimension i₀)
      (coordinateSection (𝓞 K) C.dimension i₀ ((i₀).succAbove v))) = ρ₀ (MvPolynomial.X v) := by
  rw [overlapScalar_restrict]
  have hx := complexProjectiveAmbientPolynomialAlgEquiv_X C₀ w.embedding i₀ v
  simp only [actualRRFrozenPointChartStalkMap,crossPoint% originalPointStalkScalar,
    RingHom.comp_apply,← hx,crossPoint% originalPointAmbientStalk,
    crossPoint% originalAmbientPoint,crossPoint% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply]

/-- The original point linear equation differs from its original coordinate
by a complex constant, whose derivative is zero for the SAME complex action. -/
theorem actualRRFrozenPointLinearFamilyN_D (v : Fin C.dimension) :
    dc (actualRRFrozenPointLinearFamilyN C hregular hdim w p hp j v) =
      dc (ρ₀ (MvPolynomial.X v)) := by
  have hv : actualRRFrozenPointLinearFamilyN C hregular hdim w p hp j v =
      ρ₀ (MvPolynomial.X v) -
        algebraMap ℂ B ((crossPoint% originalPointCoordinates) C E w.embedding j₀ v) := by
    simp only [actualRRFrozenPointLinearFamilyN,actualRRFrozenPointChartStalkMap,
      crossPoint% originalPointStalkLinearEquations,
      crossPoint% originalPointAffineEquations_apply,
      crossPoint% originalPointAmbientStalk,crossPoint% originalAmbientPoint,
      crossPoint% originalPoint,
      ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
      actualRRFrozenAmbientComplexAlgebra,RingHom.algebraMap_toAlgebra,
      RingHom.comp_apply,map_sub,Scheme.Hom.comp_apply]
  rw [hv]
  simp only [actualRRFrozenComplexAmbientDifferential,map_sub,
    Derivation.map_algebraMap,sub_zero]

/-- The actual original negative-twist transition evaluated at the SAME
point. It is not replaced by an arbitrary nonzero scalar. -/
def actualRRFrozenProjectiveTransitionScalar : ℂ :=
  θ ((coordinatePowerCocycle (𝓞 K) C.dimension
    (-((C.dimension+1 : ℕ) : ℤ))).transition i i₀)

/-- Actual signed coordinate wedge transition. The matrix action comes
from the original universal derivative identity over Z, then the literal
map to Ω(B/ℂ). Thus no equality of chart labels is required. -/
theorem actualRRFrozenProjectivePointWedge_transition :
    (-1:ℂ)^(i₀).val • exteriorPower.ιMulti ℂ C.dimension
      (fun v => dc (actualRRFrozenPointLinearFamilyN C hregular hdim w p hp j v)) =
    actualRRFrozenProjectiveTransitionScalar C hregular hdim w p hp j i a r W hRange hqW •
      ((-1:ℂ)^i.val • exteriorPower.ιMulti ℂ C.dimension
        (fun v => dc (ρi (MvPolynomial.X v)))) := by
  let Rv := Γ(P₀,V₀)
  let bi := projectiveCoordinateSheafBasis (𝓞 K) C.dimension i
    (inf_le_left : V₀ ≤ standardOpen (𝓞 K) C.dimension i)
  let bj := projectiveCoordinateSheafBasis (𝓞 K) C.dimension i₀
    (inf_le_right : V₀ ≤ standardOpen (𝓞 K) C.dimension i₀)
  let d : ModuleCat.of Rv Γ((structureMap (𝓞 K) C.dimension).kaehler,V₀) ⟶
      (ModuleCat.restrictScalars θ).obj VB :=
    ModuleCat.ofHom (bi.constr Rv (fun v => dc (ρi (MvPolynomial.X v))))
  have hiD (v : Fin C.dimension) : d (bi v) = dc (ρi (MvPolynomial.X v)) :=
    bi.constr_basis Rv _ v
  have hjD (v : Fin C.dimension) : d (bj v) = dc (ρ₀ (MvPolynomial.X v)) := by
    by_cases he : i₀ = i
    · have hb : bj v = bi v := by simp only [bi,bj,he]
      rw [hb,hiD]
      apply congrArg dc
      rw [← overlapScalar_packet_coordinate,← overlapScalar_point_coordinate]
      simp only [he]
    let Jm := projectiveOrderedDifferentialMatrix (𝓞 K) C.dimension i i₀ he
      (inf_le_left : V₀ ≤ standardOpen (𝓞 K) C.dimension i)
      (inf_le_right : V₀ ≤ standardOpen (𝓞 K) C.dimension i₀)
    have hb := projectiveCoordinateSheafDifferentialMatrix_action
      (𝓞 K) C.dimension i i₀ he inf_le_left inf_le_right v
    have hd : d (bj v) = ∑ u, θ (Jm v u) • dc (ρi (MvPolynomial.X u)) := by
      simpa only [bi,bj,projectiveCoordinateSheafBasis_apply,map_sum,map_smul,
        ModuleCat.restrictScalars.smul_def,hiD] using congrArg d hb
    letI : Algebra Rv B := (χ).toAlgebra
    letI : SMulCommClass ℂ Rv B := SMulCommClass.of_commMonoid ℂ Rv B
    have hk := projectiveOrderedDifferentialMatrix_action (𝓞 K) C.dimension
      (k := ℤ) i i₀ he inf_le_left inf_le_right v
    have hm := congrArg (fun z => (1:ℂ) ⊗ₜ[B]
      KaehlerDifferential.map ℤ ℂ Rv B z) hk
    have hm' : dc (ρ₀ (MvPolynomial.X v)) =
        ∑ u, θ (Jm v u) • dc (ρi (MvPolynomial.X u)) := by
      simpa only [KaehlerDifferential.map_D,map_sum,map_smul,
        TensorProduct.tmul_sum,TensorProduct.tmul_smul,
        ← overlapScalar_packet_coordinate,← overlapScalar_point_coordinate,
        actualRRFrozenComplexAmbientDifferential,RingHom.algebraMap_toAlgebra,
        Algebra.smul_def,RingHom.comp_apply,one_mul] using hm
    exact hd.trans hm'.symm
  have hs := originalProjectiveSignedWedge_transition_map (𝓞 K) C.dimension
    i i₀ inf_le_left inf_le_right θ VB d
  simpa only [bi,bj,hiD,hjD,actualRRFrozenPointLinearFamilyN_D,
    actualRRFrozenProjectiveTransitionScalar,resO_refl] using hs

end ArithCoh.Faltings.RiemannRochConstruction
