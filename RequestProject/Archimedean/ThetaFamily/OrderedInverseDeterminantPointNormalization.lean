import RequestProject.Archimedean.ThetaFamily.OrderedQuotientChosenPointCoordinates
import RequestProject.RelativeCanonical.RankPointSectionEvaluation

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The actual inverse-determinant chart at an actual ordered parameter point

UNCOMPILED SOURCE-ONLY CANDIDATE. The RankPointSectionEvaluation dependency
and its repaired auxiliaries are explicitly pending. This is the bounded
normalization for the original chartModule, not a supplied fibre comparison.
No positive-rank, distinct-point, cohomology, or base-change premise is added.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (r : ℕ) (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)

local notation "U" => orderedQuotientFrameOpen C σ hSmooth r E hE
local notation "A" => orderedQuotientRankFrame C σ hSmooth r E hE
local notation "L" => orderedQuotientInverseDeterminant C σ hSmooth r E hE
local notation "g" => normalDeterminantCocycle U A

/-- The fibre remains Gamma of the actual original inverse-determinant pullback. -/
abbrev orderedInverseDeterminantGeometricPointFibre : ModuleCat ℂ :=
  GeometricComplexPointFibre L b

/-- The literal cocycle chart, transported by the original point pullback. -/
def orderedInverseDeterminantPointCoordinates
    (i : (orderedParameters C σ r).left)
    (bU : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hbU : bU ≫ (U i).ι = b) :
    orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates L b (U i) bU hbU (chartRestrictIso g i)

/-- The genuine cocycle coordinate applied to the original adjunction unit
is the original scalar map, before restriction to the top of Spec C. -/
theorem orderedInverseDeterminantPoint_unit_coordinate
    (i : (orderedParameters C σ r).left)
    (bU : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hbU : bU ≫ (U i).ι = b)
    (W : (orderedParameters C σ r).left.Opens) (hWi : W ≤ U i)
    (s : Γ(L, W)) :
    (pointPullbackFrameIso L b (U i) bU hbU (chartRestrictIso g i)).hom.app
        (b ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L).app W s) =
      b.app W (chartSections g i hWi s) := by
  subst b
  calc
    _ = bU.app ((U i).ι ⁻¹ᵁ W)
        ((chartRestrictIso g i).hom.app ((U i).ι ⁻¹ᵁ W)
          ((L).presheaf.map (homOfLE ((U i).ι.image_preimage_le W)).op s)) := by
      simpa only [pointPullbackFrameIso, Scheme.Modules.pullbackCongr,
        Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
        eqToIso.hom, eqToHom_refl, Category.id_comp] using
        localCoordinateMorphismPullback_unit_section bU (U i).ι L
          (chartRestrictIso g i).hom W s
    _ = (bU ≫ (U i).ι).app W (chartSections g i hWi s) := by
      change bU.app ((U i).ι ⁻¹ᵁ W)
        (((U i).ι.appIso ((U i).ι ⁻¹ᵁ W)).hom
          (chartSections g i ((U i).ι_image_le ((U i).ι ⁻¹ᵁ W))
            (chartRes ((U i).ι.image_preimage_le W) s))) = _
      rw [chartSections_res]
      simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
      rfl

/-- Every original overlap section has the expected coordinate under the
same original whole-chart point coordinate. The scalar map is literal appLE. -/
theorem orderedInverseDeterminantPointCoordinates_section_appLE
    (i : (orderedParameters C σ r).left)
    (bU : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hbU : bU ≫ (U i).ι = b)
    (W : (orderedParameters C σ r).left.Opens) (hWi : W ≤ U i)
    (hbW : Set.range b ⊆ (W : Set (orderedParameters C σ r).left))
    (s : Γ(L, W)) :
    orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i bU hbU
        (geometricComplexPointSection L b W hbW s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (b.appLE W ⊤ (fun x _ => hbW ⟨x, rfl⟩) (chartSections g i hWi s)) := by
  let q := (pointPullbackFrameIso L b (U i) bU hbU (chartRestrictIso g i)).hom
  let η := (Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L
  let htop : ⊤ ≤ b ⁻¹ᵁ W := fun x _ => hbW ⟨x, rfl⟩
  have hq := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf q).naturality (homOfLE htop).op)
    (η.app W s)
  change geometricComplexUnitFibreIso.hom
    (q.app ⊤ (((Scheme.Modules.pullback b).obj L).presheaf.map
      (homOfLE htop).op (η.app W s))) = _
  rw [show q.app ⊤ (((Scheme.Modules.pullback b).obj L).presheaf.map
    (homOfLE htop).op (η.app W s)) = _ from hq]
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (q.app (b ⁻¹ᵁ W) (η.app W s))) = _
  rw [show q.app (b ⁻¹ᵁ W) (η.app W s) =
    b.app W (chartSections g i hWi s) from
      orderedInverseDeterminantPoint_unit_coordinate C σ hSmooth r E hE b
        i bU hbU W hWi s]
  rw [geometricComplexUnitFibreIso_hom_apply]
  rfl

/-- The normalized chart coordinate uses exactly the scalar evaluation
occurring in the pending original rank-frame matrix evaluation theorem. -/
theorem orderedInverseDeterminantPointCoordinates_section
    (i : (orderedParameters C σ r).left)
    (bU : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hbU : bU ≫ (U i).ι = b)
    (W : (orderedParameters C σ r).left.Opens) (hWi : W ≤ U i)
    (bW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hbW : bW ≫ W.ι = b)
    (hb : Set.range b ⊆ (W : Set (orderedParameters C σ r).left))
    (s : Γ(L, W)) :
    orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i bU hbU
        (geometricComplexPointSection L b W hb s) =
      (W.topIso.inv ≫ bW.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom (chartSections g i hWi s) := by
  rw [orderedInverseDeterminantPointCoordinates_section_appLE C σ hSmooth r E hE b
    i bU hbU W hWi hb s]
  rw [pointAppLE_eq_overlapEvaluation b W bW hbW hb]
  have hΓ : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
    (Iso.inv_eq_inv (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ))
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm).2 rfl
  rw [hΓ]
  rfl

/-- Whole-chart coordinates of the original inverse-determinant fibre
change by evaluation of the reversed, original quotient transition. -/
theorem orderedInverseDeterminantPointCoordinates_transition
    (i j : (orderedParameters C σ r).left)
    (bUi : Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme) (hbi : bUi ≫ (U i).ι = b)
    (bUj : Spec (CommRingCat.of ℂ) ⟶ (U j).toScheme) (hbj : bUj ≫ (U j).ι = b)
    (W : (orderedParameters C σ r).left.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (bW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hbW : bW ≫ W.ι = b)
    (v : orderedInverseDeterminantGeometricPointFibre C σ hSmooth r E hE b) :
    orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i bUi hbi v =
      (W.topIso.inv ≫ bW.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
          (frameTransitionMatrix U A j i W hj hi).det *
      orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b j bUj hbj v := by
  have hbRange : Set.range b ⊆ (W : Set (orderedParameters C σ r).left) := by
    rintro x ⟨y, rfl⟩
    rw [← hbW]
    exact (bW y).property
  let ci := orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i bUi hbi
  let cj := orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b j bUj hbj
  let s : Γ(L, W) := (chartSections g j hj).symm 1
  let v₀ := geometricComplexPointSection L b W hbRange s
  let ev := (W.topIso.inv ≫ bW.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have hjv : cj v₀ = 1 := by
    change orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b j bUj hbj
      (geometricComplexPointSection L b W hbRange s) = _
    rw [orderedInverseDeterminantPointCoordinates_section C σ hSmooth r E hE b
      j bUj hbj W hj bW hbW hbRange s]
    simp only [s, LinearEquiv.apply_symm_apply, map_one]
  have hiv : ci v₀ = ev (frameTransitionMatrix U A j i W hj hi).det := by
    change orderedInverseDeterminantPointCoordinates C σ hSmooth r E hE b i bUi hbi
      (geometricComplexPointSection L b W hbRange s) = _
    rw [orderedInverseDeterminantPointCoordinates_section C σ hSmooth r E hE b
      i bUi hbi W hi bW hbW hbRange s]
    rw [orderedQuotientInverseDeterminant_coordinates C σ hSmooth r E hE i j W hi hj s]
    simp only [s, LinearEquiv.apply_symm_apply, mul_one]
    rfl
  have hv : v = cj v • v₀ := by
    apply cj.injective
    rw [map_smul, hjv, smul_eq_mul, mul_one]
  change ci v = ev (frameTransitionMatrix U A j i W hj hi).det * cj v
  calc
    ci v = ci (cj v • v₀) := congrArg ci hv
    _ = ev (frameTransitionMatrix U A j i W hj hi).det * cj v := by
      rw [map_smul, hiv, smul_eq_mul, mul_comm]

end ArithCoh.Archimedean.ThetaFamily
