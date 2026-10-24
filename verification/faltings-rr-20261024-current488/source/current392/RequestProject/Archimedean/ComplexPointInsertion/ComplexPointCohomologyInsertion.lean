module

public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorExactRows
public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorContraction
public import RequestProject.Archimedean.AlgebraicFibres
public import RequestProject.DRR.Divisor.SupportedQuotientH1
public import RequestProject.TwistGeneration.KernelLinearSequencesCore
public import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible
public import RequestProject.PNCohomology.LESFinitenessCore
public import RequestProject.ClosedImmersion.PushforwardSectionsCore
public import RequestProject.SheafCohomology.H0SectionsCore
public import RequestProject.RelativeCanonical.GeometricComplexPointFibre

/-!
Checked current392 component, with importing audit393: LINE-level insertion on arbitrary line bundles on X_C.
The five maps below are the actual H' and Ext maps of the original restriction
kernel sequence. Exactness and the final surjection are proved, not hypotheses.
The algebraic intermediate retains finite-dimensionality of the four actual
line-bundle H0/H1 spaces. The geometric endpoint derives the quotient's H0
finiteness independently from its actual rank-one point fibre, then derives
both twist-side finite-dimensional instances. It requires only H0/H1(N) finite.
The quotient determinant-to-fibre map uses no chosen frame in its forward map.
No arithmetic horizontal divisor or descent of N to O_K is required.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.TwistGeneration ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean.ComplexPointInsertion

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]

/-- Actual complex-linear Ext cohomology, with its existing structural action. -/
abbrev pointH (M : (complexFibre C σ).Modules) (q : ℕ) :=
  HR (baseHom (complexFibreMap C σ)) M q

/-- The actual exterior/dual determinant line of this cohomology. -/
abbrev pointLambda (M : (complexFibre C σ).Modules) :=
  DetLine (Module.finrank ℂ (pointH C σ M 0))
    (Module.finrank ℂ (pointH C σ M 1))
    (pointH C σ M 0) (pointH C σ M 1)

variable (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

local instance pointClosed : IsClosedImmersion p.val := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  haveI : IsClosedImmersion (p.val ≫ complexFibreMap C σ) := by
    rw [p.property]
    infer_instance
  exact IsClosedImmersion.of_comp p.val (complexFibreMap C σ)

abbrev pointRestrictionSheafMap :=
  (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N

abbrev pointAbelianSequence := abelianKernelSequence (pointRestrictionSheafMap C σ p N)

/-- The short exact sequence is derived from the actual adjunction unit and local frames. -/
theorem pointSequence_shortExact (hN : LocallyRankOne N) :
    (pointAbelianSequence C σ p N).ShortExact := by
  haveI := closedImmersion_unit_epi p.val N hN
  exact ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _

theorem pointInclusion_comm (r : ℂ) :
    baseAct (baseHom (complexFibreMap C σ)) (twistDown p.val N) r ≫
        (pointAbelianSequence C σ p N).f =
      (pointAbelianSequence C σ p N).f ≫
        baseAct (baseHom (complexFibreMap C σ)) N r :=
  module_baseAct_naturality (baseHom (complexFibreMap C σ)) (kernel.ι _) r

theorem pointRestriction_comm (r : ℂ) :
    baseAct (baseHom (complexFibreMap C σ)) N r ≫
        (pointAbelianSequence C σ p N).g =
      (pointAbelianSequence C σ p N).g ≫
        baseAct (baseHom (complexFibreMap C σ)) (restrictQuot p.val N) r :=
  module_baseAct_naturality (baseHom (complexFibreMap C σ))
    (pointRestrictionSheafMap C σ p N) r

/-- Original inclusion on actual cohomology, in either degree. -/
def pointInclusion (q : ℕ) :
    pointH C σ (twistDown p.val N) q →ₗ[ℂ] pointH C σ N q :=
  H'mapR (baseAction (baseHom (complexFibreMap C σ)) (twistDown p.val N))
    (baseAction (baseHom (complexFibreMap C σ)) N)
    (pointAbelianSequence C σ p N).f (pointInclusion_comm C σ p N) q ⊤

/-- Original restriction on actual cohomology. -/
def pointRestriction (q : ℕ) :
    pointH C σ N q →ₗ[ℂ] pointH C σ (restrictQuot p.val N) q :=
  H'mapR (baseAction (baseHom (complexFibreMap C σ)) N)
    (baseAction (baseHom (complexFibreMap C σ)) (restrictQuot p.val N))
    (pointAbelianSequence C σ p N).g (pointRestriction_comm C σ p N) q ⊤

/-- The original Ext connecting map of precisely this short exact sequence. -/
def pointConnecting (hN : LocallyRankOne N) :
    pointH C σ (restrictQuot p.val N) 0 →ₗ[ℂ]
      pointH C σ (twistDown p.val N) 1 :=
  extConnR (pointSequence_shortExact C σ p N hN)
    (baseAction (baseHom (complexFibreMap C σ)) (twistDown p.val N))
    (baseAction (baseHom (complexFibreMap C σ)) N)
    (baseAction (baseHom (complexFibreMap C σ)) (restrictQuot p.val N))
    (pointInclusion_comm C σ p N) (pointRestriction_comm C σ p N) 0 ⊤

/-- No replacement connecting homomorphism is used in the determinant construction. -/
theorem pointConnecting_apply (hN : LocallyRankOne N)
    (x : pointH C σ (restrictQuot p.val N) 0) :
    pointConnecting C σ p N hN x =
      Abelian.Ext.comp (x : (modAb (restrictQuot p.val N)).H' 0 ⊤)
        (pointSequence_shortExact C σ p N hN).extClass rfl := rfl

variable (hN : LocallyRankOne N)

include hN in
theorem pointInclusion_zero_injective :
    Function.Injective (pointInclusion C σ p N 0) :=
  H'mapR_f_zero_injective (pointSequence_shortExact C σ p N hN) _ _
    (pointInclusion_comm C σ p N) ⊤

include hN in
theorem pointInclusion_restriction_exact (q : ℕ) :
    Function.Exact (pointInclusion C σ p N q) (pointRestriction C σ p N q) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_f_eq_ker_H'mapR_g (pointSequence_shortExact C σ p N hN) _ _ _
      (pointInclusion_comm C σ p N) (pointRestriction_comm C σ p N) q ⊤).symm

theorem pointRestriction_connecting_exact :
    Function.Exact (pointRestriction C σ p N 0) (pointConnecting C σ p N hN) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_g_eq_ker_extConnR (pointSequence_shortExact C σ p N hN) _ _ _
      (pointInclusion_comm C σ p N) (pointRestriction_comm C σ p N) 0 ⊤).symm

theorem pointConnecting_inclusion_exact :
    Function.Exact (pointConnecting C σ p N hN) (pointInclusion C σ p N 1) :=
  LinearMap.exact_iff.mpr
    (range_extConnR_eq_ker_H'mapR_f (pointSequence_shortExact C σ p N hN) _ _ _
      (pointInclusion_comm C σ p N) (pointRestriction_comm C σ p N) ⊤ 0).symm

include hExtP hInjP hN in
/-- Actual affine point support gives H1(Q_p)=0 for arbitrary N over X_C. -/
theorem pointQuotient_H1_subsingleton :
    Subsingleton (pointH C σ (restrictQuot p.val N) 1) :=
  restrictQuot_H1_subsingleton p.val N hN

include hExtP hInjP hN in
/-- Complete proof of the last surjection; no H2 of the curve is used. -/
theorem pointInclusion_one_surjective :
    Function.Surjective (pointInclusion C σ p N 1) := by
  letI : Subsingleton (pointH C σ (restrictQuot p.val N) 1) :=
    pointQuotient_H1_subsingleton C σ p N hN
  intro y
  exact (pointInclusion_restriction_exact C σ p N hN 1 y).mp
    (Subsingleton.elim (pointRestriction C σ p N 1 y) 0)

include hN in
/-- Finiteness of supported H0 follows from the exact original H0--H1 segment. -/
theorem pointQuotient_H0_finite
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)] :
    FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
  module_finite_of_exact (pointRestriction C σ p N 0) (pointConnecting C σ p N hN)
    (LinearMap.exact_iff.mp (pointRestriction_connecting_exact C σ p N hN)).symm

/-- Image of the actual evaluation/restriction map. -/
abbrev pointEvaluationImage := LinearMap.range (pointRestriction C σ p N 0)

/-- Image of the actual Ext connecting map. -/
abbrev pointConnectingImage := LinearMap.range (pointConnecting C σ p N hN)

/-- The three rows are constructed from the actual arrows and their proved exactness. -/
def pointFirstRow : ExactRow ℂ (pointH C σ (twistDown p.val N) 0)
    (pointH C σ N 0) (pointEvaluationImage C σ p N) :=
  firstImageRow (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)

def pointMiddleRow : ExactRow ℂ (pointEvaluationImage C σ p N)
    (pointH C σ (restrictQuot p.val N) 0) (pointConnectingImage C σ p N hN) :=
  middleImageRow (pointRestriction C σ p N 0) (pointConnecting C σ p N hN)
    (pointRestriction_connecting_exact C σ p N hN)

include hExtP hInjP in
def pointLastRow : ExactRow ℂ (pointConnectingImage C σ p N hN)
    (pointH C σ (twistDown p.val N) 1) (pointH C σ N 1) :=
  lastImageRow (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN)

section FiniteInsertion
variable [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
  [FiniteDimensional ℂ (pointH C σ N 0)]
  [FiniteDimensional ℂ (pointH C σ N 1)]

include hExtP hInjP in
/-- Actual line-level point insertion. The original Ext connecting map determines
its middle image and hence both quotient rows. No determinant map is an input.
The ordinary convention orders each exact row's kernel before quotient lifts. -/
def complexPointCohomologyInsertion :
    (pointLambda C σ (twistDown p.val N) ⊗[ℂ]
      TopExterior (pointH C σ (restrictQuot p.val N) 0)) ≃ₗ[ℂ] pointLambda C σ N := by
  letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
    pointQuotient_H0_finite C σ p N hN
  exact fiveTermExteriorMap
    (rowExterior (pointFirstRow C σ p N hN))
    (rowExterior (pointMiddleRow C σ p N hN))
    (rowExterior (pointLastRow C σ p N hN))

include hExtP hInjP in
/-- Concrete defining formula, retaining the three actual image-row wedge maps.
The dual functional on b is exactly φ(γ(v ⊗ b)); no unknown scalar occurs. -/
theorem complexPointCohomologyInsertion_tmul
    (a : TopExterior (pointH C σ (twistDown p.val N) 0))
    (φ : Module.Dual ℂ (TopExterior (pointH C σ (twistDown p.val N) 1)))
    (u : TopExterior (pointEvaluationImage C σ p N))
    (v : TopExterior (pointConnectingImage C σ p N hN)) :
    letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
      pointQuotient_H0_finite C σ p N hN
    complexPointCohomologyInsertion C σ p N hN
      ((a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ]
        rowExterior (pointMiddleRow C σ p N hN) (u ⊗ₜ[ℂ] v)) =
      rowExterior (pointFirstRow C σ p N hN) (a ⊗ₜ[ℂ] u) ⊗ₜ[ℂ]
        φ.comp ((rowExterior (pointLastRow C σ p N hN)).toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior (pointConnectingImage C σ p N hN))
            (TopExterior (pointH C σ N 1)) v)) := by
  letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
    pointQuotient_H0_finite C σ p N hN
  simp only [complexPointCohomologyInsertion, fiveTermExteriorMap,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
    TensorProduct.tensorTensorTensorComm_tmul, dualExteriorCancellation_tmul]

end FiniteInsertion


section SupportedH0Fibre

/-- The canonical scalar action on actual Spec-C global sections agrees
definitionally with the existing structure-map action. -/
theorem complexModuleSpecΓ_smul_baseSec
    (M : (Spec (CommRingCat.of ℂ)).Modules) (r : ℂ)
    (v : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj M) :
    (r • v : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj M) =
      baseSec (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r •
        (show Γ(M, ⊤) from v) := by
  rfl

variable {X : Scheme.{0}}

/-- A local frame supplies a coordinate only to prove the actual fibre has
dimension one. No smoothness, Cartier equation, or arithmetic descent is used. -/
theorem geometricFibre_nonempty_linearEquiv
    (M : X.Modules) (hM : LocallyRankOne M)
    (q : Spec (CommRingCat.of ℂ) ⟶ X) :
    Nonempty (GeometricComplexPointFibre M q ≃ₗ[ℂ] ℂ) := by
  obtain ⟨U, hqU, ⟨e⟩⟩ := hM (q default)
  have hRange : Set.range q ⊆ Set.range U.ι := by
    rintro y ⟨x, rfl⟩
    have hx : q x ∈ U := by
      simpa only [Subsingleton.elim x default] using hqU
    exact ⟨⟨q x, hx⟩, rfl⟩
  exact ⟨geometricComplexPointFibreCoordinates M q U
    (IsOpenImmersion.lift U.ι q hRange)
    (IsOpenImmersion.lift_fac U.ι q hRange) e⟩

variable
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (f : X ⟶ Spec (CommRingCat.of ℂ))
  (q : Spec (CommRingCat.of ℂ) ⟶ X) (hq : q ≫ f = 𝟙 _)
  (M : X.Modules)

/-- Degree-zero cohomology of the original supported restriction sheaf is
the original point fibre. The map is H0-to-sections followed by the literal
pushforward section identity, not a selected isomorphism of one-dimensional spaces. -/
def supportedH0PointFibre :
    HR (baseHom f) (restrictQuot q M) 0 ≃ₗ[ℂ] GeometricComplexPointFibre M q where
  toAddEquiv := (H0AddEquiv (modAb (restrictQuot q M)) ⊤).trans
    (ArithCoh.ClosedImmersion.globalSectionsEquiv q ((Scheme.Modules.pullback q).obj M))
  map_smul' r x := by
    change ArithCoh.ClosedImmersion.globalSectionsEquiv q _
      (H0AddEquiv _ ⊤ (H'map (baseAct (baseHom f) (restrictQuot q M) r) 0 ⊤ x)) = _
    rw [H'map_apply, H0AddEquiv_comp_mk₀, baseAct_app,
      ArithCoh.ClosedImmersion.globalSectionsEquiv_smul]
    have hscalar : q.appTop (baseSec (baseHom f) ⊤ r) =
        baseSec (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r := by
      simpa only [← ArithCoh.ClosedImmersion.baseHom_comp q f, hq] using
        ArithCoh.ClosedImmersion.baseSec_preimage q (baseHom f) (⊤ : X.Opens) r
    calc
      _ = baseSec (baseHom (𝟙 (Spec (CommRingCat.of ℂ)))) ⊤ r •
          ArithCoh.ClosedImmersion.globalSectionsEquiv q
            ((Scheme.Modules.pullback q).obj M)
            (H0AddEquiv (modAb (restrictQuot q M)) ⊤ x) := by
        rw [hscalar]
      _ = _ := (complexModuleSpecΓ_smul_baseSec ((Scheme.Modules.pullback q).obj M) r _).symm

/-- The H0-to-fibre comparison sends the original restriction map to the
actual adjunction unit on sections, fixing its normalization without a scalar choice. -/
theorem supportedH0PointFibre_restriction
    (x : HR (baseHom f) M 0) :
    supportedH0PointFibre f q hq M
      (cohomologyLinearMap (baseHom f)
        ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) 0 x) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app ⊤
        (H0AddEquiv (modAb M) ⊤ x) := by
  exact H0AddEquiv_comp_mk₀ ⊤ x _

include hq in
/-- Supported H0 finiteness comes from the actual point fibre, independently
of any finiteness hypothesis on the curve's line-bundle cohomology. -/
theorem supportedH0PointFibre_finite (hM : LocallyRankOne M) :
    FiniteDimensional ℂ (HR (baseHom f) (restrictQuot q M) 0) := by
  obtain ⟨e⟩ := geometricFibre_nonempty_linearEquiv M hM q
  exact FiniteDimensional.of_injective
    ((supportedH0PointFibre f q hq M).trans e).toLinearMap
    ((supportedH0PointFibre f q hq M).trans e).injective

include hq in
theorem supportedH0PointFibre_finrank_one (hM : LocallyRankOne M) :
    Module.finrank ℂ (HR (baseHom f) (restrictQuot q M) 0) = 1 := by
  obtain ⟨e⟩ := geometricFibre_nonempty_linearEquiv M hM q
  simpa using ((supportedH0PointFibre f q hq M).trans e).finrank_eq

end SupportedH0Fibre

/-- Specialization of the actual H0 comparison to an arbitrary complex point. -/
abbrev pointQuotientH0FibreEquiv :
    pointH C σ (restrictQuot p.val N) 0 ≃ₗ[ℂ] GeometricComplexPointFibre N p.val :=
  supportedH0PointFibre (complexFibreMap C σ) p.val p.property N

/-- Original point restriction remains original fibre evaluation. -/
theorem pointQuotientH0FibreEquiv_restriction (x : pointH C σ N 0) :
    pointQuotientH0FibreEquiv C σ p N (pointRestriction C σ p N 0 x) =
      (pointRestrictionSheafMap C σ p N).app ⊤
        (H0AddEquiv (modAb N) ⊤ x) := by
  exact supportedH0PointFibre_restriction (complexFibreMap C σ) p.val p.property N x

include hN in
/-- The canonical first-exterior identification followed by actual H0-to-fibre.
A local frame was used only to prove the degree is one, never to define this map. -/
def pointQuotientDetFibreEquiv :
    TopExterior (pointH C σ (restrictQuot p.val N) 0) ≃ₗ[ℂ]
      GeometricComplexPointFibre N p.val :=
  (topExteriorRankOneEquiv (pointH C σ (restrictQuot p.val N) 0)
    (supportedH0PointFibre_finrank_one (complexFibreMap C σ) p.val p.property N hN)).trans
      (pointQuotientH0FibreEquiv C σ p N)

include hN in
/-- Finite H0 propagates downward through the original injective inclusion. -/
theorem pointTwist_H0_finite
    [FiniteDimensional ℂ (pointH C σ N 0)] :
    FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
  FiniteDimensional.of_injective (pointInclusion C σ p N 0)
    (pointInclusion_zero_injective C σ p N hN)

include hN in
/-- Finite H1 propagates downward using the original Ext connecting map and
the independently finite point quotient. No H2 is involved. -/
theorem pointTwist_H1_finite
    [FiniteDimensional ℂ (pointH C σ N 1)] :
    FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) := by
  letI := supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property N hN
  exact module_finite_of_exact (pointConnecting C σ p N hN)
    (pointInclusion C σ p N 1)
    (LinearMap.exact_iff.mp (pointConnecting_inclusion_exact C σ p N hN)).symm

section GeometricInsertion
variable [FiniteDimensional ℂ (pointH C σ N 0)]
  [FiniteDimensional ℂ (pointH C σ N 1)]

include hExtP hInjP hN in
/-- Actual point insertion with its actual geometric fibre factor. Only
H0(N) and H1(N) finiteness are retained as seed hypotheses; both twist-side
instances and quotient finiteness are derived from the original sequence. -/
def complexPointGeometricInsertion :
    (pointLambda C σ (twistDown p.val N) ⊗[ℂ]
      GeometricComplexPointFibre N p.val) ≃ₗ[ℂ] pointLambda C σ N := by
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  exact (TensorProduct.congr
    (LinearEquiv.refl ℂ (pointLambda C σ (twistDown p.val N)))
    (pointQuotientDetFibreEquiv C σ p N hN).symm).trans
      (complexPointCohomologyInsertion C σ p N hN)

include hExtP hInjP hN in
/-- The geometric endpoint is exactly the constructed original-cohomology
insertion after its canonical quotient-to-fibre identification. -/
theorem complexPointGeometricInsertion_tmul
    (x : pointLambda C σ (twistDown p.val N))
    (z : TopExterior (pointH C σ (restrictQuot p.val N) 0)) :
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
      pointTwist_H0_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
      pointTwist_H1_finite C σ p N hN
    complexPointGeometricInsertion C σ p N hN
      (x ⊗ₜ[ℂ] pointQuotientDetFibreEquiv C σ p N hN z) =
      complexPointCohomologyInsertion C σ p N hN (x ⊗ₜ[ℂ] z) := by
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  simp only [complexPointGeometricInsertion, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]

end GeometricInsertion

end ArithCoh.Archimedean.ComplexPointInsertion


