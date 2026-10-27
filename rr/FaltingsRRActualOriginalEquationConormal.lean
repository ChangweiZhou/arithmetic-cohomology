import FaltingsRRActualOriginalAtlasStalkFamilyAt
import RequestProject.Archimedean.ComplexFibreConormalBasisTransition
import Mathlib.RingTheory.Ideal.Cotangent
import RequestProject.RelativeCanonical.RegularSequenceBridge
import RequestProject.RelativeCanonical.ConormalBasis
import FaltingsRRActualMeetingQuotientDonorPrefix
import Mathlib.RingTheory.Regular.Flat

/-! SOURCE ONLY / UNCOMPILED.
The SAME ORIGINAL atlas chart k retained by the genuine residue packet, at the arithmetic image of
exactly the ordered complex point used by the frozen Green parameter. The
family is the original ordered list mapped by ambientProjection.stalkMap ∘
germ, with only its recorded length cast. The supplied membership is the original packet chart membership, not a scalar
or residue premise. No new equations, conormal basis,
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

/-- The recorded list basis, with only the recorded length cast, is literally
the class of the corresponding original regular equation. -/
theorem actualRRFrozenOriginalConormalBasis_apply (v : Fin C.codimension) :
    C.regularImmersion.conormalBasis k v =
      (I₀).toCotangent ⟨f₀ v, by
        rw [← C.regularImmersion.generates k]
        exact Ideal.subset_span (List.mem_toFinset.mpr (List.get_mem _ _))⟩ := by
  dsimp only [RegularImmersionAtlas.conormalBasis,listConormalBasis,
    regularConormalBasis,actualRRFrozenOriginalAtlasEquationsAt]
  simp only [Module.Basis.reindex_apply,Module.Basis.coe_mk,
    familyClass,familyEquation,Equiv.finCongr_symm,finCongr_apply]

/-- The original ideal maps into the ACTUAL closed-embedding stalk kernel.
This follows from the two already fixed ordered equation families. -/
theorem actualRRFrozenOriginalIdeal_stalk_le : I₀ ≤ (J).comap φ := by
  have hI : I₀ = familyIdeal f₀ := by
    rw [← C.regularImmersion.generates k, familyIdeal,
      ← actualRRFrozenOriginalAtlasEquationsAt_list C hregular hdim w p hp j k hk,
      Ideal.ofList_ofFn]
  rw [hI]
  apply Ideal.span_le.mpr
  rintro _ ⟨v,rfl⟩
  change φ (f₀ v) ∈ J
  rw [← actualRRFrozenOriginalStalkEquationsAt_ideal C hregular hdim w p hp j k hk]
  exact Ideal.subset_span ⟨v,rfl⟩

/-- Canonical conormal map of the actual original ideal into the actual
stalk ideal. The action is induced by φ, not by an Ab-valued stalk iso. -/
def actualRRFrozenOriginalConormalMap :
    letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
    (I₀).Cotangent →ₗ[Γ(P₀,U)] (J).Cotangent := by
  letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
  exact Ideal.mapCotangent I₀ J (IsScalarTower.toAlgHom Γ(P₀,U) Γ(P₀,U) B)
    (actualRRFrozenOriginalIdeal_stalk_le C hregular hdim w p hp j k hk)

/-- Exact original equation-generator readback, before ANY differential or
normal determinant is taken. -/
theorem actualRRFrozenOriginalConormalMap_basis (v : Fin C.codimension) :
    letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
    actualRRFrozenOriginalConormalMap C hregular hdim w p hp j k hk
      (C.regularImmersion.conormalBasis k v) =
        (J).toCotangent ⟨f v, by
          rw [← actualRRFrozenOriginalStalkEquationsAt_ideal
            C hregular hdim w p hp j k hk]
          exact Ideal.subset_span ⟨v,rfl⟩⟩ := by
  letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
  rw [actualRRFrozenOriginalConormalBasis_apply,
    actualRRFrozenOriginalConormalMap,Ideal.mapCotangent_toCotangent]
  rfl

/- This module intentionally stops before claiming the original nested
conormal receiver equals this map. That equality must follow through the
literal original idealSectionsIso / idealExtensionIso and pullback-unit
maps. The basis class on the two sides is now specified without a new choice. -/
end ArithCoh.Faltings.RiemannRochConstruction
