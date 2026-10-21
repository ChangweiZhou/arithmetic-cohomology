import LocalTemperedPointSection

/-!
# Original arithmetic section from any actual unmarked tempered endpoint path

An INPUT natural isomorphism joins the original constructed rational tempered
fibre to the pinned generic tempered fibre on the SAME whole cover category.
Its finite-etale restriction need not be the previously constructed marked
path. The difference of those two ordinary paths is an actual automorphism
of the original generic finite-etale fibre. Under the already constructed
native comparison/restriction it gives a constant element c of GK. The
transported rational action has arithmetic projection c*sigma*c^-1, so
precomposing by c^-1*sigma*c gives an exact continuous section of the
ORIGINAL independently defined restriction o tempToEtale.

No ArithmeticProjection, analytic comparison, marking of the input tempered
path, or existence of a tempered natural isomorphism is assumed as a proved
conclusion. This file is DRAFT pending the serialized compiler check.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups
namespace Iut.SourceFaithful.LocalTemperedPathSection

section Formal
universe u v
variable {C : Type u} [Category C] {F G : C ⥤ Type v}

/-- Conjugation along a supplied actual natural isomorphism. -/
def transport (eta : F ≅ G) : FibreAut F →* FibreAut G :=
  FibreAut.restrict (𝟭 C) ((Functor.leftUnitor F) ≪≫ eta)

theorem transport_app (eta : F ≅ G) (s : FibreAut F) (X : C) (x : G.obj X) :
    (transport eta s).app X x = eta.hom.app X (s.app X (eta.inv.app X x)) := rfl

theorem transport_continuous (eta : F ≅ G) : Continuous (transport eta) :=
  FibreAut.continuous_restrict _ _

/-- Changing a path only conjugates transport by the actual path difference. -/
theorem transport_conjugacy (eta₀ eta₁ : F ≅ G) (s : FibreAut F) :
    transport eta₁ s =
      (show FibreAut G from eta₀.symm ≪≫ eta₁) * transport eta₀ s *
        (show FibreAut G from eta₀.symm ≪≫ eta₁)⁻¹ := by
  apply FibreAut.ext
  intro X x
  change eta₁.hom.app X (s.app X (eta₁.inv.app X x)) =
    eta₁.hom.app X (eta₀.inv.app X (eta₀.hom.app X (s.app X
      (eta₀.inv.app X (eta₀.hom.app X (eta₁.inv.app X x))))))
  rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply]

universe u'
variable {B : Type u'} [Category B] {f g : B ⥤ Type v}

/-- Restricting an actual endpoint path along an actual cover functor commutes
with the original restriction homomorphisms on automorphism groups. -/
theorem restrict_transport (E : B ⥤ C) (epsilonF : E ⋙ F ≅ f)
    (epsilonG : E ⋙ G ≅ g) (eta : F ≅ G) (s : FibreAut F) :
    FibreAut.restrict E epsilonG (transport eta s) =
      transport (epsilonF.symm ≪≫ Functor.isoWhiskerLeft E eta ≪≫ epsilonG)
        (FibreAut.restrict E epsilonF s) := by
  apply FibreAut.ext
  intro X x
  change epsilonG.hom.app X (eta.hom.app (E.obj X)
      (s.app (E.obj X) (eta.inv.app (E.obj X) (epsilonG.inv.app X x)))) =
    epsilonG.hom.app X (eta.hom.app (E.obj X)
      (epsilonF.inv.app X (epsilonF.hom.app X (s.app (E.obj X)
        (epsilonF.inv.app X (epsilonF.hom.app X
          (eta.inv.app (E.obj X) (epsilonG.inv.app X x))))))))
  rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply]

end Formal

section Original
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
open ActualOriginalThetaResiduePaths ActualOriginalThetaResidueConstruction
open ActualOriginalThetaConstantRestriction ActualOriginalThetaConstructedMarkedPath
open LocalTemperedNativePoint LocalTemperedPointSection

variable (h27 : AffOrbicurve.CanLift27.{0})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- The pinned generic tempered fibre used by the ORIGINAL PiX. -/
abbrev genericTemperedFibre :=
  tempFibre (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
    ((nativeAffine h27 D w).V (BaseValuation h27 D w))
    ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w))

/-- The only extra input to this integration: an actual, possibly unmarked,
natural isomorphism on every original tempered cover and arrow. -/
abbrev EndpointPath := originalPointFibre h27 D w htwo hw z j ≅ genericTemperedFibre h27 D w

variable (eta : EndpointPath h27 D w htwo hw z j)

/-- The given unmarked path acts on the unchanged ORIGINAL tempered group. -/
def temperedTransport : FibreAut (originalPointFibre h27 D w htwo hw z j) →* PiX h27 D w :=
  transport eta

theorem temperedTransport_continuous : Continuous (temperedTransport h27 D w htwo hw z j eta) :=
  transport_continuous eta

/-- The exact finite-etale restriction of the supplied tempered path. -/
def inducedEtalePath : GeometricPath h27 D w htwo hw z j
    (originalPointResidue h27 D w htwo hw z j) := by
  let e := nativeEvaluation h27 D w htwo hw z j
    (originalPointResidue h27 D w htwo hw z j)
  letI : Algebra (Base h27 D w) (Closure h27 D w) :=
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra
  letI : Algebra (Coordinate h27 D w) (Closure h27 D w) :=
    (evaluationEmbedding h27 D w e).toAlgebra
  letI : IsScalarTower (Base h27 D w) (Coordinate h27 D w) (Closure h27 D w) :=
    IsScalarTower.of_algebraMap_eq fun x => (evaluationEmbedding_base h27 D w e x).symm
  exact
    (etaleToTempFibreIso (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
      (pointValuation h27 D w) (pointValuation_comap h27 D w)).symm ≪≫
    Functor.isoWhiskerLeft
      (etaleToTemp (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)) eta ≪≫
    etaleToTempFibreIso (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
      ((nativeAffine h27 D w).V (BaseValuation h27 D w))
      ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w))

/-- The original tempered-to-etale comparison commutes with this restriction
by the proved actual cover functor, without a new comparison-square input. -/
theorem temperedTransport_comparison
    (a : FibreAut (originalPointFibre h27 D w htwo hw z j)) :
    tempToEtale h27 D w (temperedTransport h27 D w htwo hw z j eta a) =
      nativeComparison h27 D w
        (pathTransport h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j)
          (inducedEtalePath h27 D w htwo hw z j eta)
          (pointComparison h27 D w
            (nativeEvaluation h27 D w htwo hw z j
              (originalPointResidue h27 D w htwo hw z j)) a)) := by
  let e := nativeEvaluation h27 D w htwo hw z j
    (originalPointResidue h27 D w htwo hw z j)
  letI : Algebra (Base h27 D w) (Closure h27 D w) :=
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra
  letI : Algebra (Coordinate h27 D w) (Closure h27 D w) :=
    (evaluationEmbedding h27 D w e).toAlgebra
  letI : IsScalarTower (Base h27 D w) (Coordinate h27 D w) (Closure h27 D w) :=
    IsScalarTower.of_algebraMap_eq fun x => (evaluationEmbedding_base h27 D w e x).symm
  exact congrArg (nativeComparison h27 D w)
    (restrict_transport
      (etaleToTemp (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w))
      (etaleToTempFibreIso (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
        (pointValuation h27 D w) (pointValuation_comap h27 D w))
      (etaleToTempFibreIso (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
        ((nativeAffine h27 D w).V (BaseValuation h27 D w))
        ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w))) eta a)

variable (gamma₀ : GeometricPath h27 D w htwo hw z j
  (originalPointResidue h27 D w htwo hw z j))

/-- Actual constant change induced by the difference of the two ordinary paths. -/
def constantDefect : GK h27 D w :=
  restriction h27 D w (nativeComparison h27 D w
    (show FibreAut (genericFibre h27 D w) from
      gamma₀.symm ≪≫ inducedEtalePath h27 D w htwo hw z j eta))

/-- Conjugation correction in the same ORIGINAL native Galois group. -/
def inverseConjugation (c : GK h27 D w) : GK h27 D w →* GK h27 D w where
  toFun sigma := c⁻¹ * sigma * c
  map_one' := by simp
  map_mul' sigma tau := by simp [mul_assoc]

theorem inverseConjugation_continuous (c : GK h27 D w) :
    Continuous (inverseConjugation h27 D w c) := by
  change Continuous (fun sigma : GK h27 D w => c⁻¹ * sigma * c)
  exact (continuous_const.mul continuous_id).mul continuous_const

/-- The transported rational action's only arithmetic defect is the displayed
inner constant conjugation. The reference ordinary path's section square is
the existing constructed theorem, not a condition on the new tempered path. -/
theorem transported_action_arithmetic
    (hgamma₀ : (restriction h27 D w).comp
      (etaleDecomposition h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j) gamma₀) = MonoidHom.id _)
    (sigma : GK h27 D w) :
    restriction h27 D w (tempToEtale h27 D w
      (temperedTransport h27 D w htwo hw z j eta
        (originalPointAction h27 D w htwo hw z j sigma))) =
      constantDefect h27 D w htwo hw z j eta gamma₀ * sigma *
        (constantDefect h27 D w htwo hw z j eta gamma₀)⁻¹ := by
  rw [temperedTransport_comparison, LocalTemperedPointComparison.originalPointComparison_action]
  have hc := transport_conjugacy gamma₀ (inducedEtalePath h27 D w htwo hw z j eta)
    (evaluationAction h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j) sigma)
  change restriction h27 D w (nativeComparison h27 D w
    (transport (inducedEtalePath h27 D w htwo hw z j eta)
      (evaluationAction h27 D w htwo hw z j (originalPointResidue h27 D w htwo hw z j) sigma))) = _
  rw [hc]
  simp only [map_mul, map_inv]
  have hs := congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hgamma₀
  change restriction h27 D w (etaleDecomposition h27 D w htwo hw z j
    (originalPointResidue h27 D w htwo hw z j) gamma₀ sigma) = sigma at hs
  change constantDefect h27 D w htwo hw z j eta gamma₀ *
    restriction h27 D w (etaleDecomposition h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) gamma₀ sigma) *
    (constantDefect h27 D w htwo hw z j eta gamma₀)⁻¹ = _
  rw [hs]

/-- The exact corrected action, valued in the ORIGINAL pinned generic PiX. -/
def correctedSection : GK h27 D w →* PiX h27 D w :=
  (temperedTransport h27 D w htwo hw z j eta).comp
    ((originalPointAction h27 D w htwo hw z j).comp
      (inverseConjugation h27 D w (constantDefect h27 D w htwo hw z j eta gamma₀)))

include eta in
/-- Any actual unmarked tempered endpoint path suffices for a continuous
section and surjectivity of the original arithmetic projection. No existence
of that path, ArithmeticProjection, or analytic equivalence is asserted here. -/
theorem exists_original_arithmetic_section_of_path :
    ∃ s : GK h27 D w →* PiX h27 D w,
      Continuous s ∧
      ((restriction h27 D w).comp (tempToEtale h27 D w)).comp s = MonoidHom.id _ ∧
      Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w)) := by
  obtain ⟨gamma₀, -, hgamma₀⟩ := exists_constructed_marked_path h27 D w htwo hw z j
  let s := correctedSection h27 D w htwo hw z j eta gamma₀
  have hs : ((restriction h27 D w).comp (tempToEtale h27 D w)).comp s = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro sigma
    change restriction h27 D w (tempToEtale h27 D w
      (temperedTransport h27 D w htwo hw z j eta
        (originalPointAction h27 D w htwo hw z j
          ((constantDefect h27 D w htwo hw z j eta gamma₀)⁻¹ * sigma *
            constantDefect h27 D w htwo hw z j eta gamma₀)))) = sigma
    rw [transported_action_arithmetic h27 D w htwo hw z j eta gamma₀ hgamma₀]
    simp [mul_assoc]
  refine ⟨s, ?_, hs, ?_⟩
  · exact (temperedTransport_continuous h27 D w htwo hw z j eta).comp
      ((originalPointAction_continuous h27 D w htwo hw z j).comp
        (inverseConjugation_continuous h27 D w _))
  · intro sigma
    exact ⟨s sigma, congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hs⟩

include htwo hw z j in
/-- The ORIGINAL constructed residue supplies the tempered endpoint path, so
the resulting continuous arithmetic section and surjectivity have no path
or compatible-family premise. The original comparison and restriction maps
remain exactly those used by the preceding theorem. -/
theorem exists_original_arithmetic_section :
    ∃ s : GK h27 D w →* PiX h27 D w,
      Continuous s ∧
      ((restriction h27 D w).comp (tempToEtale h27 D w)).comp s = MonoidHom.id _ ∧
      Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w)) := by
  obtain ⟨originalEta⟩ := originalPointPath_nonempty h27 D w htwo hw z j
  exact exists_original_arithmetic_section_of_path h27 D w htwo hw z j originalEta

end Original
end Iut.SourceFaithful.LocalTemperedPathSection

#print axioms Iut.SourceFaithful.LocalTemperedPathSection.transport_conjugacy
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.restrict_transport
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.inducedEtalePath
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.temperedTransport_comparison
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.transported_action_arithmetic
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.correctedSection
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.exists_original_arithmetic_section_of_path
#print axioms Iut.SourceFaithful.LocalTemperedPathSection.exists_original_arithmetic_section
