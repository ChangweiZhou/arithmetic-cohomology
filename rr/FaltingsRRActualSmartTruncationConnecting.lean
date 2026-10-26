import FaltingsRRActualAmbientConnecting
import RequestProject.DRR.Divisor.CurveInsertionH0Naturality
import FaltingsRROriginalCommonCechH1Naturality

/-! CHECKED COMPONENT SOURCE. Apply the existing ExtRes representative
calculation to the ACTUAL smart-truncation snake lift. The representative
body is unchanged from the accepted arithmetic producer, with only its cover
parameter specialized to the original PN cover. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.CechRes CategoryTheory.Abelian
open ArithCoh.TwistGeneration
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} := HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt Z
local instance (Z : TopCat.{0}) : EnoughInjectives (Z.Sheaf AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives Z
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

private theorem originalPNConnectingRepresentative
    (S : ShortComplex (Sh (ArithCoh.Projective.space (𝓞 K) C.dimension).toTopCat)) (hS : S.ShortExact)
    (q : ArithCoh.CechRes.K (pnSys (𝓞 K) C.dimension) 0 ⟶ S.X₃)
    (b : ArithCoh.CechRes.K (pnSys (𝓞 K) C.dimension) 1 ⟶ S.X₂)
    (c : ArithCoh.CechRes.K (pnSys (𝓞 K) C.dimension) 2 ⟶ S.X₁)
    (hc : dK (pnSys (𝓞 K) C.dimension) 2 ≫ c = 0)
    (hcb : c ≫ S.f = dK (pnSys (𝓞 K) C.dimension) 1 ≫ b)
    (hbq : b ≫ S.g = dK (pnSys (𝓞 K) C.dimension) 0 ≫ q) :
    ExtRes.extMap (ArithCoh.CechRes.K (pnSys (𝓞 K) C.dimension))
      (dK (pnSys (𝓞 K) C.dimension)) (dK_dK (pnSys (𝓞 K) C.dimension))
      (epi_π (pnSys (𝓞 K) C.dimension) pnSys_cov) 0 c hc =
        (Ext.mk₀ q).comp hS.extClass (zero_add 1) := by
  let O := pnSys (𝓞 K) C.dimension
  let P := ArithCoh.CechRes.K O
  let d := dK O
  let dd := dK_dK O
  let hepi := epi_π O pnSys_cov
  let l := ExtRes.lift P d dd hepi 1 c
    (ExtRes.ι_comp_eq_zero P d dd hepi 0 c hc)
  have hleft : ExtRes.ι P d dd 0 ≫ b = l ≫ S.f := by
    letI := hepi 1
    apply (cancel_epi (ExtRes.π P d dd 1)).1
    rw [← Category.assoc, ExtRes.π_ι]
    rw [← Category.assoc]
    change d 1 ≫ b = (ExtRes.π P d dd 1 ≫ l) ≫ S.f
    rw [ExtRes.π_lift]
    exact hcb.symm
  let t : ExtRes.S P d dd 0 ⟶ S :=
    { τ₁ := l
      τ₂ := b
      τ₃ := q
      comm₁₂ := hleft.symm
      comm₂₃ := hbq }
  have hn := extClass_naturality (ExtRes.S_shortExact P d dd hepi 0) hS t
  simpa only [ExtRes.extMap, ExtRes.Φ, ExtRes.E, Ext.mk₀_id_comp] using hn


private theorem originalPN_zero_section
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    (O : OpenSys X ι) {F : X.Sheaf AddCommGrpCat.{0}}
    (q : ArithCoh.CechRes.K O 0 ⟶ F) :
    toCoch O 0 q = at0 F O (sec (O.O ∅) F ((k0Iso O).hom ≫ q)) := by
  funext I
  by_cases hI : I = ∅
  · subst I
    rw [toCoch_pos O 0 q ∅ (by simp)]
    simp only [at0, sys_ρ, sres_refl, k0Iso, idx0, ite_true]
  · rw [toCoch_conc O 0 q I (by simpa using hI)]
    exact (at0_conc F O _ I (by simpa using hI)).symm

private theorem originalPN_class_of_cochain
    {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
    {G : X.Sheaf AddCommGrpCat.{0}}
    (O : OpenSys X ι) (hcov : O.O ∅ ≤ ⨆ k, O.O {k})
    (c : (sys G O).Cochain) (hc : (sys G O).Conc 2 c) (hdc : (sys G O).d c = 0)
    (g : ArithCoh.CechRes.K O 2 ⟶ G) (hg : dK O 2 ≫ g = 0)
    (h : c = toCoch O 2 g) :
    cechClass O hcov 0 c hc hdc = cechClassHom O hcov 0 g hg := by
  subst c
  exact cechClass_toCoch O hcov 0 g hc hdc

#eval IO.eprintln "HORIZONTAL_ROW before originalCurveInsertion_smartConnecting_ambient"

/-- The actual smart-truncation Snake delta is the actual ambient sheaf Ext
connecting class. The chosen lift below is exactly ExtensionModel.cycleLift;
its kernel lift is exactly ambientExtension, including all boundary terms. -/
theorem originalCurveInsertion_smartConnecting_ambient
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    let T := curveInsertionExact C E N hN
    let S := curveInsertionSheafSequence C E N
    let hS := ProjectiveCech.abelianSequence_shortExact S
      (curveInsertionSheafSequence_shortExact C E N hN)
    let ρ := baseAction (pnBase (𝓞 K) C.dimension) S.X₁
    let O := pnSys (𝓞 K) C.dimension
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    letI : S.X₁.IsQuasicoherent := by
      change ((Scheme.Modules.pushforward C.embedding).obj (twistDown E.ι N)).IsQuasicoherent
      exact arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C _
        (localFrames_of_locallyRankOne _ hA)
    baseCechCohomologyEquiv ρ O pnSys_cov (projective_acyclic S.X₁) 0 (T.connecting x) =
      (commonCechAmbientH0 C (restrictQuot E.ι N) x).comp hS.extClass (zero_add 1) := by
  dsimp only
  letI := curveInsertionQuotientH0_projective C E N hN
  let T := curveInsertionExact C E N hN
  let S := curveInsertionSheafSequence C E N
  letI : S.X₁.IsQuasicoherent := by
    change ((Scheme.Modules.pushforward C.embedding).obj (twistDown E.ι N)).IsQuasicoherent
    exact arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C _
      (localFrames_of_locallyRankOne _ (locallyRankOne_twistDown E.ι N E.cartier hN))
  let hS := ProjectiveCech.abelianSequence_shortExact S
    (curveInsertionSheafSequence_shortExact C E N hN)
  let O := pnSys (𝓞 K) C.dimension
  let a := ExtensionModel.ambientExtension T x
  let b := ExtensionModel.cycleLift T x
  let xH := commonCechAmbientH0 C (restrictQuot E.ι N) x
  let q : ArithCoh.CechRes.K O 0 ⟶ modAb S.X₃ :=
    (k0Iso O).inv ≫ (sec (O.O ∅) (modAb S.X₃)).symm
      (H0AddEquiv (modAb S.X₃) (O.O ∅) xH)
  have hsection : sec (O.O ∅) (modAb S.X₃) ((k0Iso O).hom ≫ q) =
      H0AddEquiv (modAb S.X₃) (O.O ∅) xH := by
    dsimp only [q]
    rw [Iso.hom_inv_id_assoc]
    exact (sec (O.O ∅) (modAb S.X₃)).apply_symm_apply _
  have hq : Ext.mk₀ ((k0Iso O).hom ≫ q) = xH := by
    apply (H0AddEquiv (modAb S.X₃) (O.O ∅)).injective
    rw [H0AddEquiv_mk₀]
    exact hsection
  have hx : (sys (modAb S.X₃) O).d (toCoch O 0 q) = x.val.val := by
    rw [originalPN_zero_section, hsection]
    let ρ := baseAction (pnBase (𝓞 K) C.dimension) S.X₃
    have hsections : fullCechH0Sections ρ (O.O ∅) xH =
        (fullCechSectionsEquiv ρ O pnSys_cov).symm
          (fullCechTruncationKernelEquiv ρ O x) := by
      dsimp only [xH, commonCechAmbientH0, LinearEquiv.trans_apply]
      exact (fullCechH0Sections ρ (O.O ∅)).apply_symm_apply _
    change (sys (modAb S.X₃) O).d
      (at0 (modAb S.X₃) O (fullCechH0Sections ρ (O.O ∅) xH)) = x.val.val
    rw [hsections]
    have he := (fullCechSectionsEquiv ρ O pnSys_cov).apply_symm_apply
      (fullCechTruncationKernelEquiv ρ O x)
    exact congrArg (fun t => t.val.val) he
  obtain ⟨bH, hbH⟩ := toCoch_surjective O 1 b.val b.property
  obtain ⟨cH, hcH⟩ := toCoch_surjective O 2 a.val.val a.val.property
  have hc : dK O 2 ≫ cH = 0 := by
    apply dK_comp_eq_zero O 0
    rw [hcH]
    exact baseCechCycles_closed _ O a
  have hbq : bH ≫ ((moduleSheafToAb _).map S.g) = dK O 0 ≫ q := by
    apply toCoch_injective O 1
    rw [toCoch_comp, toCoch_d, hbH, hx]
    exact congrArg Subtype.val (ExtensionModel.cycleLift_quotient T x)
  have hcb : cH ≫ ((moduleSheafToAb _).map S.f) = dK O 1 ≫ bH := by
    apply toCoch_injective O 2
    rw [toCoch_comp, toCoch_d, hcH, hbH]
    exact congrArg (fun t => t.val.val) (ExtensionModel.ambientExtension_image T x)
  rw [ExtensionModel.connecting_eq_ambientExtension, baseCechCohomologyEquiv_mk]
  rw [originalPN_class_of_cochain O pnSys_cov a.val.val a.val.property
    (baseCechCycles_closed _ O a) cH hc hcH.symm]
  rw [cechClassHom, originalPNConnectingRepresentative C _ hS q bH cH hc hcb hbq,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hq]

#eval IO.eprintln "HORIZONTAL_ROW before originalCurveInsertion_smartConnecting"

/-- Original smart-truncation delta to ORIGINAL arithmetic curve delta.
The ambient direct image is removed through the actual closed-embedding
H0/H1 equivalences, using their existing Ext-product calculation. -/
theorem originalCurveInsertion_smartConnecting
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    letI := closedImmersion_unit_epi E.ι N hN
    let A := twistDown E.ι N
    let hA := locallyRankOne_twistDown E.ι N E.cartier hN
    let hS := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    commonCechTruncationH1 C A hA ((curveInsertionExact C E N hN).connecting x) =
      (commonCechTruncationH0 C (restrictQuot E.ι N) x).comp hS.extClass (zero_add 1) := by
  letI := closedImmersion_unit_epi E.ι N hN
  letI : IsClosedImmersion C.embedding := C.closed
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  letI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C A
    (localFrames_of_locallyRankOne A hA)
  change arithmeticCurve_sheafH_linearEquiv C A 1
    (baseCechCohomologyEquiv
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj A))
      (pnSys (𝓞 K) C.dimension) pnSys_cov
      (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj A)) 0
      ((curveInsertionExact C E N hN).connecting x)) = _
  have hambient := originalCurveInsertion_smartConnecting_ambient C E N hN x
  have htransport := congrArg (arithmeticCurve_sheafH_linearEquiv C A 1) hambient
  have h := arithmeticOriginalAmbientCohomology_connecting C E N hN
    (commonCechAmbientH0 C (restrictQuot E.ι N) x)
  have hunder (L : C.X.Modules) (q : ℕ)
      (pS : C.X ⟶ Spec (CommRingCat.of (𝓞 K)))
      (hi : C.embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) C.dimension = pS)
      (y : HR (baseHom (ArithCoh.Projective.structureMap (𝓞 K) C.dimension))
        (pushforward C.embedding L) q) :
      closedImmersion_sheafH_over_linearEquiv C.embedding L q pS
        (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) hi y =
      closedEmbedding_sheafH'_equiv C.embedding.base C.embedding.isClosedEmbedding
        (modAb L) q ⊤ y := by
    subst pS
    rfl
  apply htransport.trans
  change arithmeticCurve_sheafH_linearEquiv C A 1
      ((commonCechAmbientH0 C (restrictQuot E.ι N) x).comp _ (zero_add 1)) =
    (arithmeticCurve_sheafH_linearEquiv C (restrictQuot E.ι N) 0
      (commonCechAmbientH0 C (restrictQuot E.ι N) x)).comp _ (zero_add 1)
  simpa only [arithmeticCurve_sheafH_linearEquiv, hunder] using h

end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "HORIZONTAL_ROW module complete FaltingsRRActualSmartTruncationConnecting"
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalCurveInsertion_smartConnecting_ambient
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalCurveInsertion_smartConnecting
