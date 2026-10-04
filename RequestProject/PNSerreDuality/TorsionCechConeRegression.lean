module

public import RequestProject.PNSerreDuality.TorsionCokernelRegression
public import RequestProject.PNSerreDuality.TwoTermCechComparison
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-! The actual O/2O regression is affine-locally nonflat, and its literal two-term
Cech cone augments quasi-isomorphically to the actual cokernel sheaf's Cech complex. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.P1Geom ArithCoh.CechSys

local instance torsionCechHasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.PNSerre

/-- The cokernel identity annihilates sections on every open, including affine charts. -/
theorem p1TwoCokernel_sections_two (W : (space ℤ 1).Opens) (s : Γ(p1TwoCokernel, W)) :
    (2 : ℤ) • s = 0 := by
  have h := congrArg (fun f : p1TwoCokernel ⟶ p1TwoCokernel => f.app W s)
    p1TwoCokernel_two_id
  simpa [two_smul] using h

/-- A standard affine chart contains a nonzero class annihilated by two.
This is a local nonflatness witness, rather than only global-section torsion. -/
theorem p1TwoCokernel_chart_torsion :
    ∃ i : Fin 2, ∃ s : Γ(p1TwoCokernel, standardOpen ℤ 1 i),
      s ≠ 0 ∧ (2 : ℤ) • s = 0 := by
  obtain ⟨x, hx, _⟩ := p1TwoCokernel_H0_torsion
  let s := H0AddEquiv (modAb p1TwoCokernel) ⊤ x
  have hs : s ≠ 0 := by
    intro h
    apply hx
    exact (H0AddEquiv (modAb p1TwoCokernel) ⊤).injective (h.trans (map_zero _).symm)
  have hlocal : ∃ i : Fin 2,
      p1TwoCokernel.presheaf.map (homOfLE (le_top : standardOpen ℤ 1 i ≤ ⊤)).op s ≠ 0 := by
    by_contra! h
    apply hs
    apply (show TopCat.Sheaf AddCommGrpCat (space ℤ 1) from
      ⟨p1TwoCokernel.presheaf, p1TwoCokernel.isSheaf⟩).eq_of_locally_eq'
      (standardOpen ℤ 1) ⊤ (fun _ => homOfLE le_top)
      (by rw [standardOpen_covers]) s 0
    intro i
    simpa only [map_zero] using h i
  obtain ⟨i, hi⟩ := hlocal
  exact ⟨i, _, hi, p1TwoCokernel_sections_two _ _⟩

/-- An actual affine chart section module is not flat over Z. -/
theorem p1TwoCokernel_affine_chart_not_flat :
    ∃ i : Fin 2, ¬ Module.Flat ℤ Γ(p1TwoCokernel, standardOpen ℤ 1 i) := by
  obtain ⟨i, s, hs, htwo⟩ := p1TwoCokernel_chart_torsion
  refine ⟨i, fun hflat => ?_⟩
  letI := hflat
  exact hs ((Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Γ(p1TwoCokernel, standardOpen ℤ 1 i))
    (mem_nonZeroDivisors_of_ne_zero (show (2 : ℤ) ≠ 0 by decide))).right_eq_zero_of_smul htwo)

/-- The source O itself has its actual finite free global presentation. -/
instance p1Zero_isFinitePresentation : (PNTwist ℤ 1 0).IsFinitePresentation := by
  let P := SheafOfModules.Presentation.of_isIso p1FreeOneIso.hom
    (SheafOfModules.presentationFree (R := (space ℤ 1).ringCatSheaf) (Fin 1))
  exact ArithCoh.ClosedImmersion.isFinitePresentation_of_presentation _ P

/-- Affine acyclicity, not flatness of the quotient, supplies the local quotient lifts. -/
theorem p1TwoCokernel_sections_surjective {I : Finset (Fin 2)} (hI : I.Nonempty) :
    Function.Surjective (p1TwoCokernelπ.app (stdInter ℤ 1 I)) := by
  have hU := isAffineOpen_stdInter (R := ℤ) hI
  exact sections_g_surjective_of_cechRefinable p1TwoCokernelAbSequence_shortExact _
    (ArithCoh.Projective.cechRefinable_of_localizesOn hU
      (ArithCoh.ProjectiveFiniteness.localizesOn_of_isQuasicoherent (PNTwist ℤ 1 0) hU))

/-- Actual cochainwise injection. -/
theorem p1TwoCech_injective (q : ℕ) :
    Function.Injective (moduleCechLinearMap p1TwoTwistMap q) := by
  intro x y h
  apply Subtype.ext
  funext I
  exact sections_f_injective p1TwoCokernelAbSequence_shortExact (stdInter ℤ 1 I)
    (congrFun (congrArg Subtype.val h) I)

/-- Actual quotient lifts in each Cech degree, with no chosen module splitting. -/
theorem p1TwoCech_surjective (q : ℕ) :
    Function.Surjective (moduleCechLinearMap p1TwoCokernelπ q) := by
  classical
  intro x
  let S := baseCechSystem (baseAction (pnBase ℤ 1) (PNTwist ℤ 1 0)) (pnSys ℤ 1)
  let T := baseCechSystem (baseAction (pnBase ℤ 1) p1TwoCokernel) (pnSys ℤ 1)
  have hlift : ∀ I : {I : Finset (Fin 2) // I.card = q + 1},
      ∃ y : S.M I.1, p1TwoCokernelπ.app (stdInter ℤ 1 I.1) y = x.1 I.1 := by
    intro I
    apply p1TwoCokernel_sections_surjective
    exact Finset.card_pos.mp (by rw [I.2]; omega)
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (q + 1)).injective
  funext I
  change p1TwoCokernelπ.app (stdInter ℤ 1 I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv S (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

/-- Actual sectionwise exactness assembles into exact cochain rows. -/
theorem p1TwoCech_exact (q : ℕ) (x : actualModuleCochains (PNTwist ℤ 1 0) q)
    (hx : moduleCechLinearMap p1TwoCokernelπ q x = 0) :
    ∃ y : actualModuleCochains (PNTwist ℤ 1 0) q,
      moduleCechLinearMap p1TwoTwistMap q y = x := by
  classical
  let S := baseCechSystem (baseAction (pnBase ℤ 1) (PNTwist ℤ 1 0)) (pnSys ℤ 1)
  have hlift : ∀ I : {I : Finset (Fin 2) // I.card = q + 1},
      ∃ y : S.M I.1, p1TwoTwistMap.app (stdInter ℤ 1 I.1) y = x.1 I.1 := by
    intro I
    exact sections_exact p1TwoCokernelAbSequence_shortExact _ _
      (congrFun (congrArg Subtype.val hx) I.1)
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv S (q + 1)).injective
  funext I
  change p1TwoTwistMap.app (stdInter ℤ 1 I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv S (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

/-- Existing actual sheaf cochain functor, specialized to P1 over Z. -/
def p1TorsionCechMap {F G : (space ℤ 1).Modules} (f : F ⟶ G) :
    sheafCechComplex (baseAction (pnBase ℤ 1) F) (pnSys ℤ 1) ⟶
      sheafCechComplex (baseAction (pnBase ℤ 1) G) (pnSys ℤ 1) :=
  sheafCechComplexMap (baseAction (pnBase ℤ 1) F) (pnSys ℤ 1)
    (baseAction (pnBase ℤ 1) G) ((SheafOfModules.toSheaf _).map f)
    (toSheaf_map_baseAct_comm _ f)

lemma p1TwoCech_zero : p1TorsionCechMap p1TwoTwistMap ≫ p1TorsionCechMap p1TwoCokernelπ = 0 := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  change (moduleCechLinearMap p1TwoCokernelπ q).comp
    (moduleCechLinearMap p1TwoTwistMap q) = 0
  rw [moduleCechLinearMap_comp]
  change moduleCechLinearMap (p1TwoTwistMap ≫ cokernel.π p1TwoTwistMap) q = 0
  rw [cokernel.condition, moduleCechLinearMap_zero]

/-- The literal short exact sequence of actual Cech complexes in nonnegative degrees. -/
def p1TwoCechSequenceNat : ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (p1TorsionCechMap p1TwoTwistMap) (p1TorsionCechMap p1TwoCokernelπ) p1TwoCech_zero

theorem p1TwoCechSequenceNat_shortExact : p1TwoCechSequenceNat.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).2 (p1TwoCech_exact q))
    ((ModuleCat.mono_iff_injective _).2 (p1TwoCech_injective q))
    ((ModuleCat.epi_iff_surjective _).2 (p1TwoCech_surjective q))

/-- Integer extension of the very same actual Cech short complex. -/
def p1TwoCechSequence : ShortComplex (CochainComplex (ModuleCat ℤ) ℤ) :=
  p1TwoCechSequenceNat.map (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℤ))

theorem p1TwoCechSequence_shortExact : p1TwoCechSequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    let eO := (sheafCechComplex (baseAction (pnBase ℤ 1) (PNTwist ℤ 1 0)) (pnSys ℤ 1)).extendXIso
      ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl
    let eF := (sheafCechComplex (baseAction (pnBase ℤ 1) p1TwoCokernel) (pnSys ℤ 1)).extendXIso
      ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl
    let e : p1TwoCechSequence.map (HomologicalComplex.eval _ _ (q : ℤ)) ≅
        p1TwoCechSequenceNat.map (HomologicalComplex.eval _ _ q) :=
      ShortComplex.isoMk eO eO eF
        (by
          change eO.hom ≫ (p1TorsionCechMap p1TwoTwistMap).f q =
            (HomologicalComplex.extendMap (p1TorsionCechMap p1TwoTwistMap)
              ComplexShape.embeddingUpNat).f (q : ℤ) ≫ eO.hom
          rw [HomologicalComplex.extendMap_f (p1TorsionCechMap p1TwoTwistMap)
            ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl]
          simp [eO])
        (by
          change eO.hom ≫ (p1TorsionCechMap p1TwoCokernelπ).f q =
            (HomologicalComplex.extendMap (p1TorsionCechMap p1TwoCokernelπ)
              ComplexShape.embeddingUpNat).f (q : ℤ) ≫ eF.hom
          rw [HomologicalComplex.extendMap_f (p1TorsionCechMap p1TwoCokernelπ)
            ComplexShape.embeddingUpNat (i := q) (i' := (q : ℤ)) rfl]
          simp [eO, eF])
    exact (ShortComplex.shortExact_iff_of_iso e).2
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
        p1TwoCechSequenceNat_shortExact q)
  · have hO : IsZero (p1TwoCechSequence.X₁.X k) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat k
        (fun q => by change (q : ℤ) ≠ k; omega)
    have hF : IsZero (p1TwoCechSequence.X₃.X k) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat k
        (fun q => by change (q : ℤ) ≠ k; omega)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ hO)
      (hO.mono _) (hF.epi _)

/-- The literal two-term actual Cech cone augments to the actual torsion sheaf. -/
def p1TwoCokernelConeAugmentation :
    CochainComplex.mappingCone p1TwoCechSequence.f ⟶ p1TwoCechSequence.X₃ :=
  CochainComplex.mappingCone.descShortComplex p1TwoCechSequence

/-- This actual cone-to-sheaf map is a quasi-isomorphism by its proved Cech rows. -/
theorem p1TwoCokernelConeAugmentation_quasiIso : QuasiIso p1TwoCokernelConeAugmentation :=
  CochainComplex.mappingCone.quasiIso_descShortComplex p1TwoCechSequence_shortExact

/-- The augmentation is on exactly the same literal cone used by the trace consumer. -/
def p1TwoActualConeAugmentation :
    twistHomActualCechCone p1TwoTwistMap ⟶
      sheafCechComplexZ (baseAction (pnBase ℤ 1) p1TwoCokernel) (pnSys ℤ 1) :=
  p1TwoCokernelConeAugmentation

/-- The actual nonflat cokernel regression uses both consumers on the same cone. -/
theorem p1TwoActualCone_augmentation_and_trace :
    QuasiIso p1TwoActualConeAugmentation ∧
      QuasiIso (twistHomActualConeTraceMap p1TwoTwistMap (by decide)) :=
  ⟨p1TwoCokernelConeAugmentation_quasiIso,
    twistHomActualConeTraceMap_quasiIso p1TwoTwistMap (by decide)⟩

end ArithCoh.PNSerre
