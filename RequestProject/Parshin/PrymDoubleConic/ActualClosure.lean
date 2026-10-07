import RequestProject.Parshin.PrymDoubleConic.ProducerConsumer

/-!
The fixed-model and compact metric closure is composed with actual coefficient-
sheaf determinant lattices. The W/D tail bounds are derived internally. The
only arithmetic equalities supplied are the geometric common-section
realization, numerical Noether and the individual actual RR identities.
The arithmetic field-degree identity fixes normalization explicitly.
-/
set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Parshin.PrymDoubleConic
open PrymProducerBridge
variable {K : Type} [Field K] [NumberField K]
  {E V : Type*} [DecidableEq E] [AddCommGroup V] [PartialOrder V]
  [IsOrderedAddMonoid V] {M : FixedComparisonModel E V} {F : Type*}

theorem produced_fixed_model_packet_closure
    (norm delta : InfinityTail → ℝ) (hNorm : Continuous norm)
    (hPositive : ∀ r, 0 < norm r) (hDelta : Continuous delta) (constant : ℝ) :
    ∃ CW CD : ℝ, ∀ (n : ℕ) (hn : 12 ≤ n) (S : M.Specialization n F)
      (C : LCIProjectiveFlatRelativeCurve K)
      (eta : Fin 63 → C.X.Modules) (hEta : ∀ i, LocallyRankOne (eta i))
      (hodgeMetric targetMetric : InfinitePlace K → ℝ)
      (rootMetric : Fin 63 → InfinitePlace K → ℝ)
      (vertical : Fin 63 → MetrizedFractionalLine K)
      (U errorTarget : MetrizedFractionalLine K)
      (errorRoots : Fin 63 → MetrizedFractionalLine K)
      (sectionCoordinate : K) (hSection : sectionCoordinate ≠ 0) (W : ℝ),
      Module.finrank ℚ K = S.degree →
      (producedHodgeLine C hodgeMetric).finiteSectionDegree sectionCoordinate /
        (S.degree : ℝ) = S.mass .hodge →
      (producedHodgeLine C hodgeMetric).infiniteSectionLogNorm sectionCoordinate /
        (S.degree : ℝ) = Real.log (norm (infinityParameter n hn)) →
      12 * ((producedHodgeLine C hodgeMetric).degree / (S.degree : ℝ)) =
        W + S.mass .boundary + delta (infinityParameter n hn) + constant →
      12*(bicanonicalFractionalLine C targetMetric).degree =
        13*((S.degree : ℝ)*W) + (S.degree : ℝ)*S.mass .boundary +
          U.degree + errorTarget.degree →
      (∀ i, 12*(rootFractionalLine C (eta i) (hEta i) (rootMetric i)).degree =
        (S.degree : ℝ)*W + (S.degree : ℝ)*S.mass .boundary +
          6*(vertical i).degree + U.degree + (errorRoots i).degree) →
      |normalizedCorrectedInvariant (prymCorrectedLine C eta hEta targetMetric
          rootMetric vertical U errorTarget errorRoots) (S.degree : ℝ) +
        5*Real.log (n : ℝ)| ≤ (7*CW + 5*CD)/12 ∧
      |(prymCorrectedLine C eta hEta targetMetric rootMetric vertical U
          errorTarget errorRoots).degree / (S.degree : ℝ) +
        3780*Real.log (n : ℝ)| ≤ 441*CW + 315*CD := by
  obtain ⟨CH, CD, CW, CS, hClosure⟩ :=
    fixed_model_noether_closure (M := M) (F := F) norm delta hNorm hPositive hDelta constant
  refine ⟨CW, CD, ?_⟩
  intro n hn S C eta hEta hodgeMetric targetMetric rootMetric vertical U errorTarget
    errorRoots sectionCoordinate hSection W _hFieldDegree hFinite hInfinite hNoether hTarget hRoots
  have hRealization : (producedHodgeLine C hodgeMetric).degree / (S.degree : ℝ) =
      realizedHodgeHeight S norm hn := by
    rw [MetrizedFractionalLine.degree_eq_section _ hSection, sub_div, hFinite, hInfinite]
    rfl
  have hNumerical : 12*realizedHodgeHeight S norm hn = W + S.mass .boundary +
      delta (infinityParameter n hn) + constant := by
    rw [← hRealization]
    exact hNoether
  have hFacts := hClosure n hn S W hNumerical
  have hW := hFacts.2.2.1
  have hD := hFacts.2.1
  have hd : (0 : ℝ) < S.degree := by exact_mod_cast S.degree_pos
  exact ⟨produced_normalized_corrected_invariant_error C eta hEta targetMetric rootMetric
      vertical U errorTarget errorRoots (S.degree : ℝ) W (S.mass .boundary)
      (Real.log (n : ℝ)) CW CD hd hTarget hRoots hW hD,
    produced_normalized_packet_error C eta hEta targetMetric rootMetric vertical U
      errorTarget errorRoots (S.degree : ℝ) W (S.mass .boundary)
      (Real.log (n : ℝ)) CW CD hd hTarget hRoots hW hD⟩

end ArithCoh.Parshin.PrymDoubleConic
