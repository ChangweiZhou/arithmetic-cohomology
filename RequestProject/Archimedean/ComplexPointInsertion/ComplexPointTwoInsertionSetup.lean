module

public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionCore

/-! Fixed-pair endpoint block of the fresh bounded-check variant.
The original declaration statements and assumptions are unchanged. -/

@[expose] public section
noncomputable section



open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.TwistGeneration ArithCoh.FiniteHermitian
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexPointInsertion.PointPair

section OriginalModuleSequences

variable {X : Scheme.{0}}
  [HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))

lemma moduleMap_comp {A B D : X.Modules} (f : A ⟶ B) (g : B ⟶ D) (j : ℕ) :
    cohomologyLinearMap φ (f ≫ g) j =
      (cohomologyLinearMap φ g j).comp (cohomologyLinearMap φ f j) := by
  ext x
  change H'map ((moduleSheafToAb X).map (f ≫ g)) j ⊤ x =
    H'map ((moduleSheafToAb X).map g) j ⊤
      (H'map ((moduleSheafToAb X).map f) j ⊤ x)
  rw [Functor.map_comp, H'map_comp]

variable (S : ShortComplex X.Modules) (hS : S.ShortExact)

abbrev seqF (j : ℕ) := cohomologyLinearMap φ S.f j
abbrev seqG (j : ℕ) := cohomologyLinearMap φ S.g j

/-- The original mapped extension class, with its canonical base-linearity. -/
def seqδ : HR φ S.X₃ 0 →ₗ[ℂ] HR φ S.X₁ 1 :=
  extConnR (hS.map_of_exact (moduleSheafToAb X))
    (baseAction φ S.X₁) (baseAction φ S.X₂) (baseAction φ S.X₃)
    (module_baseAct_naturality φ S.f) (module_baseAct_naturality φ S.g) 0 ⊤

theorem seqδ_apply (x : HR φ S.X₃ 0) :
    seqδ φ S hS x =
      Abelian.Ext.comp (x : (modAb S.X₃).H' 0 ⊤)
        (hS.map_of_exact (moduleSheafToAb X)).extClass rfl := rfl

include hS

theorem seqF_zero_injective : Function.Injective (seqF φ S 0) :=
  H'mapR_f_zero_injective (hS.map_of_exact (moduleSheafToAb X)) _ _
    (module_baseAct_naturality φ S.f) ⊤

theorem seqFG_exact (j : ℕ) : Function.Exact (seqF φ S j) (seqG φ S j) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_f_eq_ker_H'mapR_g
      (hS.map_of_exact (moduleSheafToAb X)) _ _ _
      (module_baseAct_naturality φ S.f) (module_baseAct_naturality φ S.g) j ⊤).symm

theorem seqGδ_exact : Function.Exact (seqG φ S 0) (seqδ φ S hS) :=
  LinearMap.exact_iff.mpr
    (range_H'mapR_g_eq_ker_extConnR
      (hS.map_of_exact (moduleSheafToAb X)) _ _ _
      (module_baseAct_naturality φ S.f) (module_baseAct_naturality φ S.g) 0 ⊤).symm

theorem seqδF_exact : Function.Exact (seqδ φ S hS) (seqF φ S 1) :=
  LinearMap.exact_iff.mpr
    (range_extConnR_eq_ker_H'mapR_f
      (hS.map_of_exact (moduleSheafToAb X)) _ _ _
      (module_baseAct_naturality φ S.f) (module_baseAct_naturality φ S.g) ⊤ 0).symm

theorem seqF_one_surjective [Subsingleton (HR φ S.X₃ 1)] :
    Function.Surjective (seqF φ S 1) := by
  intro y
  exact (seqFG_exact φ S hS 1 y).mp (Subsingleton.elim _ _)

/-- Degree-one exactness suffices; no H2 hypothesis occurs. -/
theorem seqH1_subsingleton [Subsingleton (HR φ S.X₁ 1)]
    [Subsingleton (HR φ S.X₃ 1)] : Subsingleton (HR φ S.X₂ 1) := by
  have hz : ∀ z : HR φ S.X₂ 1, z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := (seqFG_exact φ S hS 1 z).mp (Subsingleton.elim _ _)
    calc
      z = seqF φ S 1 w := hw.symm
      _ = seqF φ S 1 0 := congrArg (seqF φ S 1) (Subsingleton.elim _ _)
      _ = 0 := map_zero _
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem seqG_zero_surjective [Subsingleton (HR φ S.X₁ 1)] :
    Function.Surjective (seqG φ S 0) := by
  intro y
  exact (seqGδ_exact φ S hS y).mp (Subsingleton.elim _ _)

/-- The original H0 maps form an exact row when the first H1 vanishes. -/
def seqH0Row [Subsingleton (HR φ S.X₁ 1)] :
    ExactRow ℂ (HR φ S.X₁ 0) (HR φ S.X₂ 0) (HR φ S.X₃ 0) where
  i := seqF φ S 0
  q := seqG φ S 0
  injective := seqF_zero_injective φ S hS
  surjective := seqG_zero_surjective φ S hS
  exact := seqFG_exact φ S hS 0

theorem seqH0_finite [FiniteDimensional ℂ (HR φ S.X₁ 0)]
    [FiniteDimensional ℂ (HR φ S.X₃ 0)] :
    FiniteDimensional ℂ (HR φ S.X₂ 0) :=
  module_finite_of_exact (seqF φ S 0) (seqG φ S 0)
    (LinearMap.exact_iff.mp (seqFG_exact φ S hS 0)).symm

end OriginalModuleSequences

section FixedPair

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ)))
      AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)

local instance pointClosed_ComplexPointTwoInsertionSetup (r : ComplexRationalPoint C σ) :
    IsClosedImmersion r.val := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  haveI : IsClosedImmersion (r.val ≫ complexFibreMap C σ) := by
    rw [r.property]
    infer_instance
  exact IsClosedImmersion.of_comp r.val (complexFibreMap C σ)

abbrev middle := twistDown q.val N
abbrev source := twistDown p.val (middle C σ q N)
abbrev first : source C σ p q N ⟶ middle C σ q N :=
  (insertionSequence p.val (middle C σ q N)).f
abbrev second : middle C σ q N ⟶ N := (insertionSequence q.val N).f

/-- Supported quotient endpoints, exactly as in the accepted point insertion. -/
abbrev Q1 := restrictQuot p.val (middle C σ q N)
abbrev Q2 := restrictQuot q.val N
/-- The total quotient remains the literal cokernel of the literal composite. -/
abbrev QT := cokernel (first C σ p q N ≫ second C σ q N)
abbrev S1 := insertionSequence p.val (middle C σ q N)
abbrev S2 := insertionSequence q.val N
abbrev ST := ShortComplex.cokernelSequence (first C σ p q N ≫ second C σ q N)

/-- Genuine local rank one supplies the original first restriction epimorphism. -/
theorem first_shortExact (hM : LocallyRankOne (middle C σ q N)) :
    (S1 C σ p q N).ShortExact := by
  haveI := closedImmersion_unit_epi p.val (middle C σ q N) hM
  exact ArithCoh.TwistGeneration.kernelSequence_shortExact _

theorem second_shortExact (hN : LocallyRankOne N) :
    (S2 C σ q N).ShortExact := by
  haveI := closedImmersion_unit_epi q.val N hN
  exact ArithCoh.TwistGeneration.kernelSequence_shortExact _

theorem total_shortExact : (ST C σ p q N).ShortExact :=
  OriginalCokernel.cokernelSequence_shortExact _

/-- Canonical transport to the ORIGINAL supported quotients, normalized by projection. -/
abbrev SQ (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N)) :=
  OriginalCokernel.supportedFiltration
    (first_shortExact C σ p q N hM) (second_shortExact C σ q N hN)

theorem quotient_shortExact (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) : (SQ C σ p q N hN hM).ShortExact :=
  OriginalCokernel.supportedFiltration_shortExact _ _

abbrev pairBase := baseHom (complexFibreMap C σ)

/-- First/second maps are literally the accepted original point maps. -/
abbrev firstInclusion (j : ℕ) := pointInclusion C σ p (middle C σ q N) j
abbrev secondInclusion (j : ℕ) := pointInclusion C σ q N j
abbrev firstProjection (j : ℕ) := pointRestriction C σ p (middle C σ q N) j
abbrev secondProjection (j : ℕ) := pointRestriction C σ q N j
abbrev δ1 (hM : LocallyRankOne (middle C σ q N)) :=
  pointConnecting C σ p (middle C σ q N) hM
abbrev δ2 (hN : LocallyRankOne N) := pointConnecting C σ q N hN

abbrev totalInclusion (j : ℕ) := seqF (pairBase C σ) (ST C σ p q N) j
abbrev totalProjection (j : ℕ) := seqG (pairBase C σ) (ST C σ p q N) j
abbrev δT := seqδ (pairBase C σ) (ST C σ p q N) (total_shortExact C σ p q N)

theorem totalInclusion_eq_comp (j : ℕ) :
    totalInclusion C σ p q N j =
      (secondInclusion C σ q N j).comp (firstInclusion C σ p q N j) :=
  moduleMap_comp _ _ _ _

/-- The original total extension class, not a transported replacement connecting map. -/
theorem δT_apply (x : pointH C σ (QT C σ p q N) 0) :
    δT C σ p q N x =
      Abelian.Ext.comp (x : (modAb (QT C σ p q N)).H' 0 ⊤)
        ((total_shortExact C σ p q N).map_of_exact
          (moduleSheafToAb (complexFibre C σ))).extClass rfl := rfl

theorem total_zero_injective : Function.Injective (totalInclusion C σ p q N 0) :=
  seqF_zero_injective _ _ (total_shortExact C σ p q N)

theorem total_FG_exact (j : ℕ) :
    Function.Exact (totalInclusion C σ p q N j) (totalProjection C σ p q N j) :=
  seqFG_exact _ _ (total_shortExact C σ p q N) j

theorem total_Gδ_exact :
    Function.Exact (totalProjection C σ p q N 0) (δT C σ p q N) :=
  seqGδ_exact _ _ (total_shortExact C σ p q N)

theorem total_δF_exact :
    Function.Exact (δT C σ p q N) (totalInclusion C σ p q N 1) :=
  seqδF_exact _ _ (total_shortExact C σ p q N)

include hExtP hInjP in
theorem Q1_H1_subsingleton (hM : LocallyRankOne (middle C σ q N)) :
    Subsingleton (pointH C σ (Q1 C σ p q N) 1) :=
  pointQuotient_H1_subsingleton C σ p (middle C σ q N) hM

include hExtP hInjP in
theorem Q2_H1_subsingleton (hN : LocallyRankOne N) :
    Subsingleton (pointH C σ (Q2 C σ q N) 1) :=
  pointQuotient_H1_subsingleton C σ q N hN

include hExtP hInjP in
/-- Degree-one vanishing is derived from the supported endpoint filtration. -/
theorem QT_H1_subsingleton (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    Subsingleton (pointH C σ (QT C σ p q N) 1) := by
  letI : Subsingleton (HR (pairBase C σ) (SQ C σ p q N hN hM).X₁ 1) :=
    Q1_H1_subsingleton C σ p q N hM
  letI : Subsingleton (HR (pairBase C σ) (SQ C σ p q N hN hM).X₃ 1) :=
    Q2_H1_subsingleton C σ q N hN
  exact seqH1_subsingleton (pairBase C σ) (SQ C σ p q N hN hM)
    (quotient_shortExact C σ p q N hN hM)

include hExtP hInjP in
theorem total_one_surjective (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    Function.Surjective (totalInclusion C σ p q N 1) := by
  letI : Subsingleton (HR (pairBase C σ) (ST C σ p q N).X₃ 1) :=
    QT_H1_subsingleton C σ p q N hN hM
  exact seqF_one_surjective _ _ (total_shortExact C σ p q N)

/-- Both supported endpoint H0 spaces are independently finite by their actual fibres. -/
theorem Q1_H0_finite (hM : LocallyRankOne (middle C σ q N)) :
    FiniteDimensional ℂ (pointH C σ (Q1 C σ p q N) 0) :=
  supportedH0PointFibre_finite (complexFibreMap C σ)
    p.val p.property (middle C σ q N) hM

theorem Q2_H0_finite (hN : LocallyRankOne N) :
    FiniteDimensional ℂ (pointH C σ (Q2 C σ q N) 0) :=
  supportedH0PointFibre_finite (complexFibreMap C σ) q.val q.property N hN

theorem QT_H0_finite (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    FiniteDimensional ℂ (pointH C σ (QT C σ p q N) 0) := by
  letI : FiniteDimensional ℂ (HR (pairBase C σ) (SQ C σ p q N hN hM).X₁ 0) :=
    Q1_H0_finite C σ p q N hM
  letI : FiniteDimensional ℂ (HR (pairBase C σ) (SQ C σ p q N hN hM).X₃ 0) :=
    Q2_H0_finite C σ q N hN
  exact seqH0_finite (pairBase C σ) (SQ C σ p q N hN hM)
    (quotient_shortExact C σ p q N hN hM)

include hExtP hInjP in
/-- Derived from H1(Q1)=0, with the original transported filtration arrows. -/
def quotientH0Row (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N)) :
    ExactRow ℂ (pointH C σ (Q1 C σ p q N) 0)
      (pointH C σ (QT C σ p q N) 0) (pointH C σ (Q2 C σ q N) 0) := by
  letI : Subsingleton (HR (pairBase C σ) (SQ C σ p q N hN hM).X₁ 1) :=
    Q1_H1_subsingleton C σ p q N hM
  exact seqH0Row (pairBase C σ) (SQ C σ p q N hN hM)
    (quotient_shortExact C σ p q N hN hM)

/-- Original first square from the original supported insertion to the total cokernel. -/
theorem quotient_first_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (totalProjection C σ p q N 0).comp (secondInclusion C σ q N 0) =
      (seqF (pairBase C σ) (SQ C σ p q N hN hM) 0).comp
        (firstProjection C σ p q N 0) := by
  change (cohomologyLinearMap (pairBase C σ) _ 0).comp
      (cohomologyLinearMap (pairBase C σ) _ 0) =
    (cohomologyLinearMap (pairBase C σ) _ 0).comp
      (cohomologyLinearMap (pairBase C σ) _ 0)
  rw [← moduleMap_comp, ← moduleMap_comp]
  exact congrArg (fun k => cohomologyLinearMap (pairBase C σ) k 0)
    (OriginalCokernel.firstOriginalToTotal
      (first_shortExact C σ p q N hM) (second_shortExact C σ q N hN)).comm₂₃

theorem quotient_second_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (seqG (pairBase C σ) (SQ C σ p q N hN hM) 0).comp
        (totalProjection C σ p q N 0) = secondProjection C σ q N 0 := by
  change (cohomologyLinearMap (pairBase C σ) _ 0).comp
      (cohomologyLinearMap (pairBase C σ) _ 0) = _
  rw [← moduleMap_comp]
  have hh := (OriginalCokernel.totalToSecondOriginal
    (first_shortExact C σ p q N hM) (second_shortExact C σ q N hN)).comm₂₃
  have hh' : (ST C σ p q N).g ≫ (SQ C σ p q N hN hM).g = (S2 C σ q N).g := by
    simpa only [Category.id_comp] using hh.symm
  exact congrArg (fun k => cohomologyLinearMap (pairBase C σ) k 0) hh'

/-- Both connecting squares are derived from the original extension classes. -/
theorem connecting_first_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (δT C σ p q N).comp (seqF (pairBase C σ) (SQ C σ p q N hN hM) 0) =
      pointConnecting C σ p (middle C σ q N) hM := by
  ext x
  exact OriginalCokernel.supported_first_connecting_square
    (first_shortExact C σ p q N hM) (second_shortExact C σ q N hN)
    (moduleSheafToAb (complexFibre C σ)) x

theorem connecting_second_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (firstInclusion C σ p q N 1).comp (δT C σ p q N) =
      (pointConnecting C σ q N hN).comp
        (seqG (pairBase C σ) (SQ C σ p q N hN hM) 0) := by
  ext x
  exact OriginalCokernel.supported_second_connecting_square
    (first_shortExact C σ p q N hM) (second_shortExact C σ q N hN)
    (moduleSheafToAb (complexFibre C σ)) x

include hExtP hInjP in
theorem row_quotient_first_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (totalProjection C σ p q N 0).comp (secondInclusion C σ q N 0) =
      (quotientH0Row C σ p q N hN hM).i.comp (firstProjection C σ p q N 0) :=
  quotient_first_square C σ p q N hN hM

include hExtP hInjP in
theorem row_quotient_second_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (quotientH0Row C σ p q N hN hM).q.comp (totalProjection C σ p q N 0) =
      secondProjection C σ q N 0 := quotient_second_square C σ p q N hN hM

include hExtP hInjP in
theorem row_connecting_first_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (δT C σ p q N).comp (quotientH0Row C σ p q N hN hM).i =
      pointConnecting C σ p (middle C σ q N) hM :=
  connecting_first_square C σ p q N hN hM

include hExtP hInjP in
theorem row_connecting_second_square (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (firstInclusion C σ p q N 1).comp (δT C σ p q N) =
      (pointConnecting C σ q N hN).comp (quotientH0Row C σ p q N hN hM).q :=
  connecting_second_square C σ p q N hN hM

theorem middle_H0_finite (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ N 0)] :
    FiniteDimensional ℂ (pointH C σ (middle C σ q N) 0) :=
  pointTwist_H0_finite C σ q N hN

theorem middle_H1_finite (hN : LocallyRankOne N)
    [FiniteDimensional ℂ (pointH C σ N 1)] :
    FiniteDimensional ℂ (pointH C σ (middle C σ q N) 1) :=
  pointTwist_H1_finite C σ q N hN

theorem source_H0_finite (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] :
    FiniteDimensional ℂ (pointH C σ (source C σ p q N) 0) := by
  letI := middle_H0_finite C σ q N hN
  exact pointTwist_H0_finite C σ p (middle C σ q N) hM

theorem source_H1_finite (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 1)] :
    FiniteDimensional ℂ (pointH C σ (source C σ p q N) 1) := by
  letI := middle_H1_finite C σ q N hN
  exact pointTwist_H1_finite C σ p (middle C σ q N) hM

theorem total_composite_FG_exact :
    Function.Exact
      ((pointInclusion C σ q N 0).comp (pointInclusion C σ p (middle C σ q N) 0))
      (totalProjection C σ p q N 0) := by
  rw [← totalInclusion_eq_comp]
  exact total_FG_exact C σ p q N 0

theorem total_composite_δF_exact :
    Function.Exact (δT C σ p q N)
      ((pointInclusion C σ q N 1).comp (pointInclusion C σ p (middle C σ q N) 1)) := by
  rw [← totalInclusion_eq_comp]
  exact total_δF_exact C σ p q N

include hExtP hInjP in
/-- The original total sequence, written with the proved composite H0/H1 maps.
This normal form avoids any subsequent determinant map-replacement argument. -/
def totalInsertion (hN : LocallyRankOne N) (hM : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)] :
    (pointLambda C σ (source C σ p q N) ⊗[ℂ]
      TopExterior (pointH C σ (QT C σ p q N) 0)) ≃ₗ[ℂ] pointLambda C σ N := by
  letI := source_H0_finite C σ p q N hN hM
  letI := source_H1_finite C σ p q N hN hM
  letI := QT_H0_finite C σ p q N hN hM
  exact imageFiveTermInsertion
    ((pointInclusion C σ q N 0).comp (pointInclusion C σ p (middle C σ q N) 0))
    (totalProjection C σ p q N 0) (δT C σ p q N)
    ((pointInclusion C σ q N 1).comp (pointInclusion C σ p (middle C σ q N) 1))
    ((pointInclusion_zero_injective C σ q N hN).comp
      (pointInclusion_zero_injective C σ p (middle C σ q N) hM))
    (total_composite_FG_exact C σ p q N) (total_Gδ_exact C σ p q N)
    (total_composite_δF_exact C σ p q N)
    ((pointInclusion_one_surjective C σ q N hN).comp
      (pointInclusion_one_surjective C σ p (middle C σ q N) hM))

include hExtP hInjP in
def quotientExterior (hN : LocallyRankOne N)
    (hM : LocallyRankOne (middle C σ q N)) :
    (TopExterior (pointH C σ (Q1 C σ p q N) 0) ⊗[ℂ]
      TopExterior (pointH C σ (Q2 C σ q N) 0)) ≃ₗ[ℂ]
        TopExterior (pointH C σ (QT C σ p q N) 0) := by
  letI := Q1_H0_finite C σ p q N hM
  letI := Q2_H0_finite C σ q N hN
  letI := QT_H0_finite C σ p q N hN hM
  exact rowExterior (quotientH0Row C σ p q N hN hM)

end FixedPair
end ArithCoh.Archimedean.ComplexPointInsertion.PointPair
