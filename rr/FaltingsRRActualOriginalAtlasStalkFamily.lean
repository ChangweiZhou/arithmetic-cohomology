import FaltingsRRActualFrozenGreenResidueStalk
import RequestProject.RelativeCanonical.RegularSequenceBridge
import RequestProject.RelativeCanonical.ConormalBasis
import FaltingsRRActualMeetingQuotientDonorPrefix
import Mathlib.RingTheory.Regular.Flat

/-! SOURCE ONLY / UNCOMPILED.
The ORIGINAL arithmetic regular-immersion atlas, at the arithmetic image of
exactly the ordered complex point used by the frozen Green parameter. The
family is the original ordered list mapped by ambientProjection.stalkMap ∘
germ, with only its recorded length cast. No new equations, conormal basis,
Cartier lift, residue normalization, or comparison scalar are chosen here.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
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

/-- Choose only a chart of the supplied original atlas that contains the SAME
arithmetic image. Its equations and their order remain the recorded ones. -/
def actualRRFrozenOriginalAtlasChart :
    {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a} := by
  have hex : ∃ a : C.regularImmersion.ι, πσ yj ∈ C.regularImmersion.U a := by
    have hx : complexFibreι C₀ w.embedding xj ∈
        ⨆ a, C.embedding ⁻¹ᵁ C.regularImmersion.U a := by
      rw [C.regularImmersion.cover]
      trivial
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have hpoint : πσ yj = C.embedding (complexFibreι C₀ w.embedding xj) := by
      exact congrArg (fun f : Xσ ⟶ P₀ => f xj)
        (complexFibreProjectiveEmbedding_projection C₀ w.embedding)
    exact ⟨a, by rw [hpoint]; exact ha⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

local notation "ac" => actualRRFrozenOriginalAtlasChart C hregular hdim w p hp j
local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1

/-- The literal arithmetic ambient germ, followed by the original ambient
base-change stalk map. This fixes the ring map used for every equation. -/
def actualRRFrozenOriginalAtlasStalkMap : Γ(P₀, U) →+* B :=
  ((πσ).stalkMap yj).hom.comp
    ((P₀).presheaf.germ U (πσ yj) ac.2).hom

local notation "φ" => actualRRFrozenOriginalAtlasStalkMap C hregular hdim w p hp j

/-- The original list in its recorded order; the only reindexing is the
atlas's own equality `equations.length = codimension`. -/
def actualRRFrozenOriginalAtlasEquations : Fin C.codimension → Γ(P₀, U) :=
  fun k => (rs).get (Fin.cast (C.regularImmersion.length ac.1).symm k)

local notation "f₀" => actualRRFrozenOriginalAtlasEquations C hregular hdim w p hp j

/-- No permutation or change of generators occurs in the finite-family view. -/
theorem actualRRFrozenOriginalAtlasEquations_list : List.ofFn f₀ = rs := by
  exact (List.ofFn_congr (C.regularImmersion.length ac.1) (rs).get).symm.trans
    (List.ofFn_get rs)

/-- The actual old regular equations in the SAME complex ambient stalk as
`actualRRFrozenGreenAmbientStalkLift`. -/
def actualRRFrozenOriginalStalkEquations : Fin C.codimension → B :=
  fun k => φ (f₀ k)

local notation "f" => actualRRFrozenOriginalStalkEquations C hregular hdim w p hp j

/-- Coordinate readback through the prescribed original stalk map. -/
theorem actualRRFrozenOriginalStalkEquations_apply (k : Fin C.codimension) :
    f k = (πσ).stalkMap yj
      ((P₀).presheaf.germ U (πσ yj) ac.2
        ((rs).get (Fin.cast (C.regularImmersion.length ac.1).symm k))) := rfl

private theorem originalAmbientProjection_flat : Flat πσ := by
  have hK : (algebraMap (𝓞 K) K).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors (𝓞 K)))
  have hσ : w.embedding.Flat :=
    RingHom.Flat.of_isField (Field.toIsField K) w.embedding
  letI : Flat (complexArithmeticBaseMap K w.embedding) := by
    rw [complexArithmeticBaseMap_eq_spec]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (hK.comp hσ)
  change Flat (pullback.fst _ (complexArithmeticBaseMap K w.embedding))
  infer_instance

/-- Flatness is proved for the literal composite map, not assumed for an
alternative coefficient algebra. -/
theorem actualRRFrozenOriginalAtlasStalkMap_flat : (φ).Flat := by
  letI := (P₀).presheaf.algebra_section_stalk ⟨πσ yj, ac.2⟩
  letI := (hU).isLocalization_stalk ⟨πσ yj, ac.2⟩
  have hg : ((P₀).presheaf.germ U (πσ yj) ac.2).hom.Flat := by
    change (algebraMap Γ(P₀, U) ((P₀).presheaf.stalk (πσ yj))).Flat
    apply RingHom.flat_algebraMap_iff.mpr
    exact IsLocalization.flat _ ((hU).primeIdealOf ⟨πσ yj, ac.2⟩).asIdeal.primeCompl
  letI : Flat πσ := originalAmbientProjection_flat C w
  exact hg.comp (Flat.stalkMap πσ yj)

/-- Existing flat base change of the original weakly regular list, applied
to the original germ/stalk composite. -/
theorem actualRRFrozenOriginalStalkEquations_weaklyRegular :
    RingTheory.Sequence.IsWeaklyRegular B (List.ofFn f) := by
  letI : Algebra Γ(P₀, U) B := (φ).toAlgebra
  letI : Module.Flat Γ(P₀, U) B :=
    actualRRFrozenOriginalAtlasStalkMap_flat C hregular hdim w p hp j
  have h := (C.regularImmersion.regular ac.1).of_flat (S := B)
  have hf : List.ofFn f = (rs).map φ := by
    change List.ofFn (fun k => φ (f₀ k)) = _
    rw [List.ofFn_comp', actualRRFrozenOriginalAtlasEquations_list]
  rw [hf]
  exact h

/-- The SAME existing coordinate regularity bridge, with no new geometric
regularity premise and no replacement sequence. -/
theorem actualRRFrozenOriginalStalkEquations_regular :
    RegularEquationFamily C.codimension f :=
  regularEquationFamily_of_isWeaklyRegular f
    (actualRRFrozenOriginalStalkEquations_weaklyRegular C hregular hdim w p hp j)

/-- The old family generates precisely the kernel of the original complex
embedding stalk map. This is the actual cartesian embedding's section-kernel
base change, followed by the existing closed-immersion stalk-kernel readback. -/
theorem actualRRFrozenOriginalStalkEquations_ideal :
    familyIdeal f = RingHom.ker ((iσ).stalkMap xj).hom := by
  letI : IsClosedImmersion C.embedding := C.closed
  letI : IsClosedImmersion iσ := complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
  letI : IsAffineHom πσ := by
    change IsAffineHom (pullback.fst _ (complexArithmeticBaseMap K w.embedding))
    infer_instance
  let V : (Pσ).Opens := πσ ⁻¹ᵁ U
  have hV : IsAffineOpen V := (hU).preimage πσ
  have hxV : yj ∈ V := ac.2
  have hsec : RingHom.ker ((iσ).app V).hom =
      (RingHom.ker (C.embedding.app U).hom).map ((πσ).app U).hom :=
    closedPullback_app_kernel_on_affineOpen
      (complexFibreProjectiveEmbedding_isPullback C₀ w.embedding) U hU
  have hnat : ((Pσ).presheaf.germ V yj hxV).hom.comp ((πσ).app U).hom = φ := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply πσ U yj ac.2 a).symm
  have hraw : familyIdeal f₀ = Ideal.ofList rs := by
    rw [← ofList_ofFn_ideal, actualRRFrozenOriginalAtlasEquations_list]
  have hmap : familyIdeal f = (familyIdeal f₀).map φ := by
    change Ideal.span (Set.range (fun k => φ (f₀ k))) =
      (Ideal.span (Set.range f₀)).map φ
    rw [Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨f₀ k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
  calc
    familyIdeal f = (Ideal.ofList rs).map φ := by rw [hmap, hraw]
    _ = (RingHom.ker (C.embedding.app U).hom).map φ := by
      rw [C.regularImmersion.generates ac.1]
    _ = ((RingHom.ker (C.embedding.app U).hom).map ((πσ).app U).hom).map
        ((Pσ).presheaf.germ V yj hxV).hom := by rw [Ideal.map_map, hnat]
    _ = (RingHom.ker ((iσ).app V).hom).map
        ((Pσ).presheaf.germ V yj hxV).hom := by rw [hsec]
    _ = RingHom.ker ((iσ).stalkMap xj).hom :=
      (closedImmersion_stalkMap_kernel_on_affineOpen iσ V hV xj hxV).symm

end ArithCoh.Faltings.RiemannRochConstruction
