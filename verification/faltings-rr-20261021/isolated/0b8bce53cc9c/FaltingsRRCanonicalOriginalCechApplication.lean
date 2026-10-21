import FaltingsRiemannRochBaseChange
import FaltingsRRCanonicalSupportedBoundary
import RequestProject.TwistGeneration.KernelSequences
import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness

local macro "arithmeticCechConnectingRepresentative" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechConnectingRepresentative)

namespace ArithCoh.Faltings.RiemannRochConstruction
/- SOURCE-ONLY SAME-OWNER APPEND. Uses the already defined arithmeticStandardOpens
and arithmeticStandardOpens_affine. No supplied section-surjectivity hypothesis.
Needed owners are already compiled: canonical dual row, KernelSequences,
H0SectionsCore, AffineQuasicoherentAcyclicCore, and original line-QC producer.
Append before FaltingsRRCanonicalYonedaAttachment.fragment.lean, not as a
standalone new generic exact-sequence library. -/

private theorem arithmeticCanonicalScalarSection_surjective
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (I : Finset (Fin (C₀.dimension + 1))) (hIne : I.Nonempty) :
    Function.Surjective
      (i.app ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I)) := by
  exact i.app_surjective
    ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I)
    (arithmeticStandardOpens_affine C₀.toProjectiveFlatRelativeCurve I hIne)

private theorem arithmeticCanonicalDualSection_surjective
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (I : Finset (Fin (C₀.dimension + 1))) (hIne : I.Nonempty) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)).app
        ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I)) := by
  let U := (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I
  let S := (canonicalDualInsertionRow C₀ i hI hO).map
    (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X)
  let hS := (canonicalDualInsertionRow_shortExact C₀ i hI hO).map_of_exact
    (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X)
  let L := arithmeticSerreTarget C₀ (SheafOfModules.unit C₀.X.ringCatSheaf) hO
  letI : L.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L
    (arithmeticSerreTarget_locallyRankOne C₀ _ hO)
  have hvan : Subsingleton ((modAb L).H' 1 U) :=
    affine_Hq_subsingleton_of_isQuasicoherent L
      (arithmeticStandardOpens_affine C₀.toProjectiveFlatRelativeCurve I hIne) 1 (by omega)
  intro w
  let z : S.X₃.H' 0 U := (ArithCoh.SheafCoh.H0AddEquiv S.X₃ U).symm w
  have hz : z.comp hS.extClass (zero_add 1) = 0 := by
    change (show (modAb L).H' 1 U from z.comp hS.extClass (zero_add 1)) = 0
    exact hvan.elim _ _
  obtain ⟨y, hy⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₃ _ hS z
    (zero_add 1) hz
  refine ⟨ArithCoh.SheafCoh.H0AddEquiv S.X₂ U y, ?_⟩
  have hh := congrArg (ArithCoh.SheafCoh.H0AddEquiv S.X₃ U) hy
  rw [ArithCoh.SheafCoh.H0AddEquiv_comp_mk₀] at hh
  exact hh.trans ((ArithCoh.SheafCoh.H0AddEquiv S.X₃ U).apply_symm_apply w)

private noncomputable def arithmeticCanonicalScalarLifts
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (I : ArithCoh.CechRes.Idx (Fin (C₀.dimension + 1)) 1) :
    Γ(C₀.X, (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I.1) := by
  let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
  have hIne : I.1.Nonempty := Finset.card_pos.mp (by have h := I.2; omega)
  exact (arithmeticCanonicalScalarSection_surjective C₀ i hI I.1 hIne
    (D.presheaf.map (homOfLE (show i ⁻¹ᵁ O.O I.1 ≤ i ⁻¹ᵁ O.O ∅ from
      fun _ hx => O.anti (Finset.empty_subset I.1) hx)).op a)).choose

private theorem arithmeticCanonicalScalarLifts_over
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (j : Fin (C₀.dimension + 1)) :
    let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
    i.app (O.O {j}) (arithmeticCanonicalScalarLifts C₀ i hI a ⟨{j}, by simp⟩) =
      D.presheaf.map (homOfLE (show i ⁻¹ᵁ O.O {j} ≤ i ⁻¹ᵁ O.O ∅ from
        fun _ hx => O.anti (Finset.empty_subset {j}) hx)).op a := by
  exact (arithmeticCanonicalScalarSection_surjective C₀ i hI {j} (by simp) _).choose_spec

private noncomputable def arithmeticCanonicalDualLifts
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (I : ArithCoh.CechRes.Idx (Fin (C₀.dimension + 1)) 1) :
    Γ(arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI,
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I.1) := by
  let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
  have hIne : I.1.Nonempty := Finset.card_pos.mp (by have h := I.2; omega)
  exact (arithmeticCanonicalDualSection_surjective C₀ i hI hO I.1 hIne
    (ArithCoh.Geom.moduleRes
      (ArithCoh.DRR.Divisor.restrictQuot i
        (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI))
      (O.anti (Finset.empty_subset I.1)) w)).choose

private theorem arithmeticCanonicalDualLifts_over
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (j : Fin (C₀.dimension + 1)) :
    let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)).app (O.O {j})
        (arithmeticCanonicalDualLifts C₀ i hI hO w ⟨{j}, by simp⟩) =
      ArithCoh.Geom.moduleRes
        (ArithCoh.DRR.Divisor.restrictQuot i
          (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI))
        (O.anti (Finset.empty_subset {j})) w := by
  exact (arithmeticCanonicalDualSection_surjective C₀ i hI hO {j} (by simp) _).choose_spec


/- SOURCE-ONLY APPEND FRAGMENT, not a standalone importable module.
Append in the SAME OWNER after arithmeticCechConnectingRepresentative.
Required additional import: FaltingsRRCanonicalSupportedBoundary (pending).
No existing Ext helper is copied or rebuilt. No S6 trace assertion occurs. -/

private theorem arithmeticCanonicalDualConnectingRepresentative
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (bLift : ∀ I : ArithCoh.CechRes.Idx (Fin (C₀.dimension + 1)) 1,
      Γ(C₀.X, (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I.1))
    (vLift : ∀ I : ArithCoh.CechRes.Idx (Fin (C₀.dimension + 1)) 1,
      Γ(arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI,
        (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O I.1))
    (hb : ∀ j : Fin (C₀.dimension + 1),
      i.app ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O {j})
        (bLift ⟨{j}, by simp⟩) =
      D.presheaf.map (homOfLE (show
        i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O {j} ≤
        i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅ from
          fun _ hx => (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).anti
            (Finset.empty_subset {j}) hx)).op a)
    (hv : ∀ j : Fin (C₀.dimension + 1),
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)).app
          ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O {j})
          (vLift ⟨{j}, by simp⟩) =
      ArithCoh.Geom.moduleRes
        (ArithCoh.DRR.Divisor.restrictQuot i
          (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI))
        ((arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).anti
          (Finset.empty_subset {j})) w) :
    let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
    let hS := (canonicalDualInsertionRow_shortExact C₀ i hI hO).map_of_exact
      (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X)
    ArithCoh.ExtRes.extMap (ArithCoh.CechRes.K O) (ArithCoh.CechRes.dK O)
      (ArithCoh.CechRes.dK_dK O)
      (ArithCoh.CechRes.epi_π O (arithmeticStandardOpens_cov C₀.toProjectiveFlatRelativeCurve))
      0 (canonicalProduct_c C₀ i hI hO O a w bLift vLift hb hv)
      (canonicalProduct_c_closed C₀ i hI hO O a w bLift vLift hb hv) =
      (CategoryTheory.Abelian.Ext.mk₀ (canonicalProduct_q C₀ i hI O a w)).comp
        hS.extClass (zero_add 1) := by
  let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
  exact arithmeticCechConnectingRepresentative C₀.toProjectiveFlatRelativeCurve
    (ArithCoh.Faltings.RRSupportedProduct.abelianRow
      (canonicalDualInsertionRow C₀ i hI hO))
    ((canonicalDualInsertionRow_shortExact C₀ i hI hO).map_of_exact
      (ArithCoh.TwistGeneration.moduleSheafToAb C₀.X))
    (canonicalProduct_q C₀ i hI O a w)
    (canonicalProduct_b C₀ i hI O bLift vLift)
    (canonicalProduct_c C₀ i hI hO O a w bLift vLift hb hv)
    (canonicalProduct_c_closed C₀ i hI hO O a w bLift vLift hb hv)
    (canonicalProduct_c_inclusion C₀ i hI hO O a w bLift vLift hb hv)
    (canonicalProduct_b_over C₀ i hI hO O a w bLift vLift hb hv)


/- SOURCE-ONLY, same-owner append beside the canonical Yoneda application.
Requires the accepted canonical supported-boundary consumer. This identifies
only the literal H0 input; it does not assert S6 trace compatibility. -/

private theorem arithmeticCanonicalProduct_q_H0Sections
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅)) :
    let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
    let Q := ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)
    ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)
      (CategoryTheory.Abelian.Ext.mk₀
        ((ArithCoh.CechRes.k0Iso O).hom ≫ canonicalProduct_q C₀ i hI O a w)) =
      canonicalSupportedProduct C₀ i hI (O.O ∅) a w := by
  let O := arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve
  let Q := ArithCoh.DRR.Divisor.restrictQuot i
    (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI)
  let q := canonicalProduct_q C₀ i hI O a w
  let s := canonicalSupportedProduct C₀ i hI (O.O ∅) a w
  have h0 : ArithCoh.SheafCoh.H0AddEquiv (modAb Q) (O.O ∅)
      (CategoryTheory.Abelian.Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ q)) =
      ArithCoh.CechRes.toCoch O 0 q ∅ := by
    rw [ArithCoh.SheafCoh.H0AddEquiv_mk₀,
      ArithCoh.CechRes.toCoch_pos O 0 q ∅ Finset.card_empty,
      ArithCoh.CechRes.sec_apply]
    rfl
  have hco : ArithCoh.CechRes.toCoch O 0 q ∅ =
      ArithCoh.SheafCech.at0 (modAb Q) O s ∅ :=
    congrFun (ArithCoh.Faltings.RRSupportedProduct.sectionMap_cochain O Q s) ∅
  have hs : ArithCoh.SheafCech.at0 (modAb Q) O s ∅ = s := by
    simpa only [ArithCoh.SheafCech.at0, if_pos rfl] using
      (ArithCoh.SheafCech.sys (modAb Q) O).ρ_id ∅ s
  exact h0.trans (hco.trans hs)

/-- The literal canonical boundary with both affine lifts constructed above,
not supplied as compatibility or surjectivity hypotheses. -/
private def arithmeticCanonicalDualConnectingActualLifts
    {K₀ : Type} [Field K₀] [NumberField K₀]
    (C₀ : LCIProjectiveFlatRelativeCurve K₀)
    {D : Scheme.{0}} (i : D ⟶ C₀.X) [IsClosedImmersion i]
    (hI : LocallyRankOne (ArithCoh.RelativeCanonical.immersionIdealSheaf i))
    (hO : LocallyRankOne (SheafOfModules.unit C₀.X.ringCatSheaf))
    (a : Γ(D, i ⁻¹ᵁ (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅))
    (w : Γ(ArithCoh.DRR.Divisor.restrictQuot i
      (arithmeticSerreTarget C₀ (ArithCoh.RelativeCanonical.immersionIdealSheaf i) hI),
      (arithmeticStandardOpens C₀.toProjectiveFlatRelativeCurve).O ∅)) :=
  arithmeticCanonicalDualConnectingRepresentative C₀ i hI hO a w
    (arithmeticCanonicalScalarLifts C₀ i hI a)
    (arithmeticCanonicalDualLifts C₀ i hI hO w)
    (arithmeticCanonicalScalarLifts_over C₀ i hI a)
    (arithmeticCanonicalDualLifts_over C₀ i hI hO w)

end ArithCoh.Faltings.RiemannRochConstruction
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalScalarSection_surjective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualSection_surjective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalScalarLifts_over
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualLifts_over
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualConnectingRepresentative
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalProduct_q_H0Sections
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualConnectingActualLifts
#check ArithCoh.Faltings.RiemannRochConstruction.arithmeticCanonicalDualConnectingActualLifts
