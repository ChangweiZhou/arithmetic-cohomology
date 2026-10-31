import FaltingsArakelovAdmissibleOmegaResidue
import FaltingsRRActualCartierCotangentCoordinate
import RequestProject.RelativeCanonical.GeometricComplexPointSectionScalar
import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-! # M4 (G05) follow-up: the frame–chart compatibility is proved

`arakelovOmegaFrameChartCompatible_holds` proves the named Prop
`ArakelovOmegaFrameChartCompatible` (rr/FaltingsArakelovAdmissibleOmegaResidue.lean).

Route (the 4-step obstacle note):
1. `arakelovPointCoordinates_section`: the point coordinate, in a frame `A`, of the point value of a
   section `s` is the point evaluation of the frame coefficient `A.e W (s|W)`
   (`geometricComplexPointSection_smul`, `_restrict`, `actualPointCoordinates_generator`).
2. `arakelovFrameCoefficient_eq_D`: for the cotangent frames, that coefficient is the coefficient
   of `D(coord_c)` (`coordinateDifferentialBasis_apply`).
3. `arakelovFrameCoord_eq_deriv`: on a principal open `W` of the chosen chart at `x`, evaluated at
   the chart point, it is `d/dw` of `coord_c` evaluated along the principal chart
   (`actualPrincipalCotangentCoordinate_D`), which is holomorphic
   (`complexFibrePrincipalChartEvaluationAlgHom_analytic`); for `c = q` that function is
   `z_q ∘ z_x⁻¹ + const` (`complexFibreGlobalChartAt_regularCoordinate`).
4. Factor through the frame at `x`: `a_c(q) · (dz_q/dz_x)(q) = (dz_c/dz_x)(q)`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Faltings.RootCoordinateRefinement
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Step 1: point coordinates of point values of sections -/

section Generic
variable {X : Scheme.{0}} (F : X.Modules)

/-- Point coordinate of a point value = point evaluation of the frame coefficient. -/
theorem arakelovPointCoordinates_section (p : Spec (CommRingCat.of ℂ) ⟶ X) (U V W : X.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hrW : Set.range p ⊆ (W : Set X)) (A : ModuleTrivialOn F U) (s : Γ(F, V)) :
    actualPointCoordinates F p U pU hp A
        (geometricComplexPointSection F p V (fun _x hx => hWV (hrW hx)) s) =
      actualPointEvaluation p W hrW (A.e W hWU (F.presheaf.map (homOfLE hWV).op s)) := by
  set l := A.e W hWU (F.presheaf.map (homOfLE hWV).op s) with hl
  have h1 : F.presheaf.map (homOfLE hWV).op s = l • (A.e W hWU).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, hl, LinearEquiv.symm_apply_apply]
  have h2 : (A.e W hWU).symm 1 = F.presheaf.map (homOfLE hWU).op ((A.e U le_rfl).symm 1) := by
    rw [ModuleTrivialOn.symm_res A U W le_rfl hWU (1 : Γ(X, U))]
    simp only [ArithCoh.Geom.resO, map_one]
  have hrU : Set.range p ⊆ (U : Set X) := fun x hx => hWU (hrW hx)
  rw [← geometricComplexPointSection_restrict F p V W hWV hrW s, h1,
    geometricComplexPointSection_smul, map_smul, h2,
    geometricComplexPointSection_restrict F p U W hWU hrW,
    actualPointCoordinates_generator F p U pU hp hrU A, smul_eq_mul, mul_one]
  rfl

theorem arakelovSpecGamma_same : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
  have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.ΓSpecIso_inv, StructureSheaf.globalSectionsIso_hom]
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
  rw [Iso.inv_hom_id, hInv, Iso.hom_inv_id]

/-- `actualPointEvaluation` at an affine point is `sectionEvaluation`. -/
theorem arakelovActualPointEvaluation_eq (f : X ⟶ Spec (CommRingCat.of ℂ)) (W : X.Opens)
    (Q : AffineSchemePoint f W) (p : Spec (CommRingCat.of ℂ) ⟶ X) (hQ : Q.val ≫ W.ι = p)
    (hr : Set.range p ⊆ (W : Set X)) (l : Γ(X, W)) :
    actualPointEvaluation p W hr l = sectionEvaluation f Q l := by
  subst hQ
  have ht : W.ι.appLE W ⊤ (fun x _ => x.property) = W.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have hq : Q.val.appLE ⊤ ⊤ (fun _ _ => trivial) = Q.val.appTop := by
    simp [Scheme.Hom.appLE]
  have he : (Q.val ≫ W.ι).appLE W ⊤ (fun x _ => hr ⟨x, rfl⟩) = W.topIso.inv ≫ Q.val.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE Q.val W.ι W ⊤ ⊤ (fun x _ => x.property) (fun _ _ => trivial),
      ht, hq]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((Q.val ≫ W.ι).appLE W ⊤ (fun x _ => hr ⟨x, rfl⟩) l) = _
  rw [he]
  unfold sectionEvaluation
  rw [arakelovSpecGamma_same]
  rfl

end Generic

/-! ### The concrete cotangent frames -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovFrameChartPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovFrameChartSectionAlgebra
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "Ux" => cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth

/-- The point coordinate at `q` in the frame `dz_x` (for `q` in the frame domain of `x`). -/
def arakelovFrameCoordAt (x q : Pt) (hq : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x) :
    GeometricComplexPointFibre (complexFibreMap C₀ σ).kaehler q.val ≃ₗ[ℂ] ℂ :=
  actualPointCoordinates (complexFibreMap C₀ σ).kaehler q.val (cotangentFrameDom C₀ σ hSmooth x)
    (complexRationalPointLift C₀ σ (cotangentFrameDom C₀ σ hSmooth x) q hq).val
    (congrArg Subtype.val (complexRationalPointLift_inclusion C₀ σ
      (cotangentFrameDom C₀ σ hSmooth x) q hq))
    (cotangentFrame C₀ σ hSmooth x)

/-- The point value `dz_c(q)` in the Kähler fibre. -/
def arakelovFramePoint (c q : Pt) (h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    GeometricComplexPointFibre (complexFibreMap C₀ σ).kaehler q.val :=
  geometricComplexPointSection (complexFibreMap C₀ σ).kaehler q.val (cotangentFrameDom C₀ σ hSmooth c)
    (arakelovOmegaFrame_range C σ hSmooth c q h)
    (((cotangentFrame C₀ σ hSmooth c).e (cotangentFrameDom C₀ σ hSmooth c) le_rfl).symm 1)

theorem arakelovOmegaFrameCoefficient_eq (c q : Pt)
    (h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    arakelovOmegaFrameCoefficient C σ hSmooth c q h =
      arakelovFrameCoordAt C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q)
        (arakelovFramePoint C σ hSmooth c q h) := by
  unfold arakelovOmegaFrameCoefficient arakelovOmegaPointCoordinate arakelovOmegaFrameDifferential
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem arakelovFrameCoordAt_self (c q : Pt) (h : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    arakelovFrameCoordAt C σ hSmooth c q h (arakelovFramePoint C σ hSmooth c q h) = 1 :=
  actualPointCoordinates_generator _ _ _ _ _ (arakelovOmegaFrame_range C σ hSmooth c q h) _

/-- Coordinate change: `(dz_c/dz_x)(q) = (dz_c/dz_q)(q) · (dz_q/dz_x)(q)`. -/
theorem arakelovFrameCoordAt_change (x c q : Pt) (hx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x)
    (hc : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    arakelovFrameCoordAt C σ hSmooth x q hx (arakelovFramePoint C σ hSmooth c q hc) =
      arakelovFrameCoordAt C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q)
          (arakelovFramePoint C σ hSmooth c q hc) *
        arakelovFrameCoordAt C σ hSmooth x q hx
          (arakelovFramePoint C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q)) := by
  set g := arakelovFramePoint C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q)
  set v := arakelovFramePoint C σ hSmooth c q hc
  have hv : v = (arakelovFrameCoordAt C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q) v) • g := by
    apply (arakelovFrameCoordAt C σ hSmooth q q (cotangentFrameDom_mem C₀ σ hSmooth q)).injective
    rw [map_smul, arakelovFrameCoordAt_self, smul_eq_mul, mul_one]
  conv_lhs => rw [hv]
  rw [map_smul, smul_eq_mul]

/-- Step 2: the restricted frame generator of `c` is the section of `D(coord_c)`. -/
theorem arakelovFrameGenerator_eq_D (c : Pt) (W : (complexFibre C₀ σ).Opens) (hWa : IsAffineOpen W)
    (hWc : W ≤ cotangentFrameDom C₀ σ hSmooth c) :
    (complexFibreMap C₀ σ).kaehler.presheaf.map (homOfLE hWc).op
        (((cotangentFrame C₀ σ hSmooth c).e (cotangentFrameDom C₀ σ hSmooth c) le_rfl).symm 1) =
      coordinateDifferentialSectionsEquiv C₀ σ W hWa
        (KaehlerDifferential.D ℂ Γ(complexFibre C₀ σ, W)
          (affineSectionRestriction (hWc.trans (cotangentFrameDom_le C₀ σ hSmooth c))
            (complexFibreChosenChart C₀ σ hSmooth c).coordinate)) := by
  rw [ModuleTrivialOn.symm_res _ _ W le_rfl hWc (1 : Γ(complexFibre C₀ σ, _)),
    ← coordinateDifferentialBasis_apply C₀ σ hSmooth c W hWa hWc]
  simp only [ArithCoh.Geom.resO, map_one, coordinateDifferentialBasis, Module.Basis.map_apply,
    Module.Basis.singleton_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- The principal chart of the chosen chart at `x` on `W = D(a)`. -/
abbrev arakelovPrincipalChart (x : Pt) (a : ComplexFibreChartSectionRing C₀ σ hSmooth x)
    (r : ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) :
    OpenPartialHomeomorph (ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) ℂ :=
  complexFibrePrincipalChart C₀ σ hSmooth x ((complexFibre C₀ σ).basicOpen a)
    ((complexFibre C₀ σ).basicOpen_le a) a rfl r

/-- Points of `W ∩ source(z_x)` have chart values in the principal target. -/
theorem arakelovPrincipalChart_mem_target (x : Pt) (a : ComplexFibreChartSectionRing C₀ σ hSmooth x)
    (r : ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) (q : Pt)
    (hqW : q.val default ∈ (complexFibre C₀ σ).basicOpen a)
    (hqs : q ∈ (arakelovOmegaChart C σ hSmooth x).source) :
    arakelovOmegaChart C σ hSmooth x q ∈ (arakelovPrincipalChart C σ hSmooth x a r).target ∧
      ComplexFibreAffinePoint.toComplexRationalPoint C₀ σ ((complexFibre C₀ σ).basicOpen a)
        ((arakelovPrincipalChart C σ hSmooth x a r).symm (arakelovOmegaChart C σ hSmooth x q)) = q := by
  let Φ := arakelovOmegaChart C σ hSmooth x
  let e := (complexFibreChosenChart C₀ σ hSmooth x).chart
  let i := (complexFibre C₀ σ).basicOpen_le a
  let hi := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C₀ σ)
    (complexFibreChosenChart C₀ σ hSmooth x).isAffineOpen a i rfl
  haveI : Nonempty (ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) := ⟨r⟩
  have hzt : Φ q ∈ e.target := (Φ.map_source hqs).1
  let Q := complexRationalPointLift C₀ σ ((complexFibre C₀ σ).basicOpen a) q hqW
  have hQ : ComplexFibreAffinePoint.toComplexRationalPoint C₀ σ _ Q = q :=
    complexRationalPointLift_inclusion C₀ σ _ q hqW
  have heq : e.symm (Φ q) = mapOfLE (complexFibreMap C₀ σ) i Q := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C₀ σ
    rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE, hQ]
    exact Φ.left_inv hqs
  have hmem : Φ q ∈ (arakelovPrincipalChart C σ hSmooth x a r).target := by
    refine ⟨hzt, ?_⟩
    change e.symm (Φ q) ∈ (hi.toOpenPartialHomeomorph (mapOfLE (complexFibreMap C₀ σ) i)).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, heq]
    exact ⟨Q, rfl⟩
  refine ⟨hmem, ?_⟩
  have h := complexFibreGlobalChartAt_restrictChart_symm C₀ σ hSmooth x i hi r hmem
  exact h.symm.trans (Φ.left_inv hqs)

/-- Step 3: the coordinate of `dz_c(q)` in the frame `dz_x` is the derivative of `coord_c`
along the principal chart. -/
theorem arakelovFrameCoord_eq_deriv (x c : Pt) (a : ComplexFibreChartSectionRing C₀ σ hSmooth x)
    (hWx : (complexFibre C₀ σ).basicOpen a ≤ cotangentFrameDom C₀ σ hSmooth x)
    (hWc : (complexFibre C₀ σ).basicOpen a ≤ cotangentFrameDom C₀ σ hSmooth c)
    (r : ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) {z : ℂ}
    (hz : z ∈ (arakelovPrincipalChart C σ hSmooth x a r).target) (q : Pt)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C₀ σ _
      ((arakelovPrincipalChart C σ hSmooth x a r).symm z) = q)
    (hqx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x)
    (hqc : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c) :
    arakelovFrameCoordAt C σ hSmooth x q hqx (arakelovFramePoint C σ hSmooth c q hqc) =
      deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C₀ σ hSmooth x
        ((complexFibre C₀ σ).basicOpen a) ((complexFibre C₀ σ).basicOpen_le a) a rfl r w
          (affineSectionRestriction (hWc.trans (cotangentFrameDom_le C₀ σ hSmooth c))
            (complexFibreChosenChart C₀ σ hSmooth c).coordinate)) z := by
  set W := (complexFibre C₀ σ).basicOpen a
  have hWa : IsAffineOpen W := (complexFibreChosenChart C₀ σ hSmooth x).isAffineOpen.basicOpen a
  set Q := (arakelovPrincipalChart C σ hSmooth x a r).symm z
  have hQv : Q.val ≫ W.ι = q.val := congrArg Subtype.val hq
  have hqW : q.val default ∈ W := by
    rw [← hQv]
    exact (Q.val default).property
  have hrW : Set.range q.val ⊆ (W : Set (complexFibre C₀ σ)) := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t default]
    exact hqW
  unfold arakelovFrameCoordAt arakelovFramePoint
  rw [arakelovPointCoordinates_section (complexFibreMap C₀ σ).kaehler q.val _ _ W hWx hWc _ _ hrW,
    arakelovActualPointEvaluation_eq (complexFibreMap C₀ σ) W Q q.val hQv hrW,
    ← complexFibrePrincipalChartEvaluationAlgHom_apply, arakelovFrameGenerator_eq_D C σ hSmooth c W hWa hWc]
  exact actualPrincipalCotangentCoordinate_D C₀ σ hSmooth x W _ a rfl r hWx z hz _

/-- For `c = q₀`, `coord_{q₀}` along the principal chart is `z_{q₀} ∘ z_x⁻¹ + const`. -/
theorem arakelovPrincipalEval_coordinate (x q₀ : Pt) (a : ComplexFibreChartSectionRing C₀ σ hSmooth x)
    (hWq : (complexFibre C₀ σ).basicOpen a ≤ cotangentFrameDom C₀ σ hSmooth q₀)
    (r : ComplexFibreAffinePoint C₀ σ ((complexFibre C₀ σ).basicOpen a)) {w : ℂ}
    (hw : w ∈ (arakelovPrincipalChart C σ hSmooth x a r).target) :
    complexFibrePrincipalChartEvaluationAlgHom C₀ σ hSmooth x
        ((complexFibre C₀ σ).basicOpen a) ((complexFibre C₀ σ).basicOpen_le a) a rfl r w
          (affineSectionRestriction (hWq.trans (cotangentFrameDom_le C₀ σ hSmooth q₀))
            (complexFibreChosenChart C₀ σ hSmooth q₀).coordinate) =
      arakelovOmegaChart C σ hSmooth q₀ ((arakelovOmegaChart C σ hSmooth x).symm w) +
        sectionEvaluation (complexFibreMap C₀ σ) (complexFibreChosenChart C₀ σ hSmooth q₀).center
          (complexFibreChosenChart C₀ σ hSmooth q₀).coordinate := by
  let i := (complexFibre C₀ σ).basicOpen_le a
  let hi := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C₀ σ)
    (complexFibreChosenChart C₀ σ hSmooth x).isAffineOpen a i rfl
  let e' := hWq.trans (cotangentFrameDom_le C₀ σ hSmooth q₀)
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply,
    ← sectionEvaluation_mapOfLE (complexFibreMap C₀ σ) e']
  have h1 := complexFibreGlobalChartAt_regularCoordinate C₀ σ hSmooth q₀
    (mapOfLE (complexFibreMap C₀ σ) e' ((arakelovPrincipalChart C σ hSmooth x a r).symm w))
  have h2 : ComplexFibreAffinePoint.toComplexRationalPoint C₀ σ _
      ((arakelovPrincipalChart C σ hSmooth x a r).symm w) = (arakelovOmegaChart C σ hSmooth x).symm w :=
    (complexFibreGlobalChartAt_restrictChart_symm C₀ σ hSmooth x i hi r hw).symm
  rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE, h2] at h1
  change arakelovOmegaChart C σ hSmooth q₀ ((arakelovOmegaChart C σ hSmooth x).symm w) = _ at h1
  rw [h1]
  ring

/-- **The frame–chart compatibility (formerly a named Prop) is proved.** -/
theorem arakelovOmegaFrameChartCompatible_holds : ArakelovOmegaFrameChartCompatible C σ hSmooth := by
  intro c x hx
  let dch := complexFibreChosenChart C₀ σ hSmooth x
  have hxU : x.val default ∈ cotangentFrameDom C₀ σ hSmooth x := cotangentFrameDom_mem C₀ σ hSmooth x
  have hxA : x.val default ∈ dch.affineOpen := cotangentFrameDom_le C₀ σ hSmooth x hxU
  obtain ⟨a, haV, hxa⟩ := dch.isAffineOpen.exists_basicOpen_le
    (V := cotangentFrameDom C₀ σ hSmooth x ⊓ cotangentFrameDom C₀ σ hSmooth c)
    ⟨x.val default, ⟨hxU, hx⟩⟩ hxA
  have hWx : (complexFibre C₀ σ).basicOpen a ≤ cotangentFrameDom C₀ σ hSmooth x :=
    haV.trans inf_le_left
  have hWc : (complexFibre C₀ σ).basicOpen a ≤ cotangentFrameDom C₀ σ hSmooth c :=
    haV.trans inf_le_right
  let r := complexRationalPointLift C₀ σ ((complexFibre C₀ σ).basicOpen a) x hxa
  let Φ := arakelovOmegaChart C σ hSmooth x
  have hxs : x ∈ Φ.source := complexFibreLineFrameChart_mem_source C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C₀ σ x)
  let ψ := fun w => complexFibrePrincipalChartEvaluationAlgHom C₀ σ hSmooth x
    ((complexFibre C₀ σ).basicOpen a) ((complexFibre C₀ σ).basicOpen_le a) a rfl r w
      (affineSectionRestriction (hWc.trans (cotangentFrameDom_le C₀ σ hSmooth c))
        (complexFibreChosenChart C₀ σ hSmooth c).coordinate)
  have hψ : AnalyticOnNhd ℂ ψ (arakelovPrincipalChart C σ hSmooth x a r).target :=
    complexFibrePrincipalChartEvaluationAlgHom_analytic C₀ σ hSmooth x _ _ a rfl r _
  obtain ⟨hz0, hx0⟩ := arakelovPrincipalChart_mem_target C σ hSmooth x a r x hxa hxs
  refine ⟨deriv ψ, hψ.deriv _ hz0, ?_, ?_⟩
  · rw [← arakelovFrameCoord_eq_deriv C σ hSmooth x c a hWx hWc r hz0 x hx0 hxU hx]
    intro h0
    have h1 := arakelovFrameCoordAt_self C σ hSmooth c x hx
    rw [(arakelovFrameCoordAt C σ hSmooth x x hxU).map_eq_zero_iff.mp h0, map_zero] at h1
    exact zero_ne_one h1
  · filter_upwards [(complexRationalPoint_isOpen_preimage_open C₀ σ
      ((complexFibre C₀ σ).basicOpen a)).mem_nhds hxa, Φ.open_source.mem_nhds hxs] with q hqW hqs
    intro h
    obtain ⟨hzq, hq⟩ := arakelovPrincipalChart_mem_target C σ hSmooth x a r q hqW hqs
    have hqx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x := hWx hqW
    have hqq : q.val default ∈ cotangentFrameDom C₀ σ hSmooth q := cotangentFrameDom_mem C₀ σ hSmooth q
    have ht : arakelovFrameCoordAt C σ hSmooth x q hqx (arakelovFramePoint C σ hSmooth q q hqq) =
        deriv (fun w => arakelovOmegaChart C σ hSmooth q (Φ.symm w)) (Φ q) := by
      have hqA : q.val default ∈ dch.affineOpen := cotangentFrameDom_le C₀ σ hSmooth x hqx
      obtain ⟨a', ha'V, hqa'⟩ := dch.isAffineOpen.exists_basicOpen_le
        (V := cotangentFrameDom C₀ σ hSmooth x ⊓ cotangentFrameDom C₀ σ hSmooth q)
        ⟨q.val default, ⟨hqx, hqq⟩⟩ hqA
      have hW'x : (complexFibre C₀ σ).basicOpen a' ≤ cotangentFrameDom C₀ σ hSmooth x :=
        ha'V.trans inf_le_left
      have hW'q : (complexFibre C₀ σ).basicOpen a' ≤ cotangentFrameDom C₀ σ hSmooth q :=
        ha'V.trans inf_le_right
      let r' := complexRationalPointLift C₀ σ ((complexFibre C₀ σ).basicOpen a') q hqa'
      obtain ⟨hz', hq'⟩ := arakelovPrincipalChart_mem_target C σ hSmooth x a' r' q hqa' hqs
      rw [arakelovFrameCoord_eq_deriv C σ hSmooth x q a' hW'x hW'q r' hz' q hq' hqx hqq]
      have hev : (fun w => complexFibrePrincipalChartEvaluationAlgHom C₀ σ hSmooth x
          ((complexFibre C₀ σ).basicOpen a') ((complexFibre C₀ σ).basicOpen_le a') a' rfl r' w
            (affineSectionRestriction (hW'q.trans (cotangentFrameDom_le C₀ σ hSmooth q))
              (complexFibreChosenChart C₀ σ hSmooth q).coordinate)) =ᶠ[𝓝 (Φ q)]
          fun w => arakelovOmegaChart C σ hSmooth q (Φ.symm w) +
            sectionEvaluation (complexFibreMap C₀ σ) (complexFibreChosenChart C₀ σ hSmooth q).center
              (complexFibreChosenChart C₀ σ hSmooth q).coordinate := by
        filter_upwards [(arakelovPrincipalChart C σ hSmooth x a' r').open_target.mem_nhds hz']
          with w hw
        exact arakelovPrincipalEval_coordinate C σ hSmooth x q a' hW'q r' hw
      rw [hev.deriv_eq, deriv_add_const]
    rw [arakelovOmegaFrameCoefficient_eq, ← ht, ← arakelovFrameCoordAt_change C σ hSmooth x c q hqx h,
      arakelovFrameCoord_eq_deriv C σ hSmooth x c a hWx hWc r hzq q hq hqx h]

end ArithCoh.Faltings.RiemannRochConstruction
