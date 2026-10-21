import LocalSourceAssemblyNativeLogAlgebraic

/-!
# Actual analytic realization of the native-log input

The SAME original PadicAlgCl/unit-quotient logarithm is computed in each
element's finite generated field, with its canonical valuation. Its norm is
proved equal to the ORIGINAL spectral norm. Small-log isometry is uniform in
that field, hence proves global norm-topology continuity on actual units;
in particular every original StageUnits map is continuous, even when the
intermediate base K is not finite over Qp. Principal-series identity is
retained. No strict ind-topology identification is asserted. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis

open Filter Topology PadicField PadicLogVolume IntermediateField
open LocalSourceAssemblyNativeValued LocalSourceAssemblyNativeLogFinite
open LocalSourceAssemblyNativeLogOmega LocalSourceAssemblyNativeLogOmega.PadicSub
open ActualGaloisUnits ActualLocalUnitSystem ActualTautologicalLogFrobenioid
open LocalSourceAssemblyNativeLogAlgebraic
open scoped Valued WithZero

variable (p : ℕ) [hp : Fact p.Prime]

/-- Finite analytic computation uses the exact canonical valuation norm;
the next lemma proves its equality to the ORIGINAL ambient spectral norm. -/
local instance finiteNormedField (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : NormedField F := Valued.toNormedField F ℤᵐ⁰

/-- The canonical finite valuation gives exactly the ORIGINAL ambient norm. -/
theorem finite_norm_eq (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] (x : F) : ‖x‖ = ‖(x : PadicAlgCl p)‖ := by
  rw [norm_padicValued, ← nrm_map F.val, nrm_apply, PadicAlgCl.spectralNorm_eq]
  rfl

private abbrev finiteMetric (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : PseudoMetricSpace F :=
  (finiteNormedField p F).toMetricSpace.toPseudoMetricSpace

theorem finite_inclusion_continuous (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    @Continuous F (PadicAlgCl p)
      (finiteMetric p F).toUniformSpace.toTopologicalSpace inferInstance F.val := by
  have hi : @Isometry F (PadicAlgCl p)
      (finiteMetric p F).toPseudoEMetricSpace inferInstance F.val := by
    apply (@isometry_iff_dist_eq F (PadicAlgCl p)
      (finiteMetric p F) inferInstance F.val).mpr
    intro x y
    calc
      dist (F.val x) (F.val y) = ‖-F.val x + F.val y‖ := NormedField.dist_eq _ _
      _ = ‖F.val (-x + y)‖ := by rw [map_add, map_neg]
      _ = ‖-x + y‖ := (finite_norm_eq p F (-x + y)).symm
      _ = @dist F (finiteMetric p F).toDist x y :=
        (@NormedField.dist_eq F (finiteNormedField p F) x y).symm
  exact @Isometry.continuous F (PadicAlgCl p)
    (finiteMetric p F).toPseudoEMetricSpace inferInstance F.val hi

/-- Exact finite-stage principal logarithm formula for the SAME actual unit. -/
theorem rawLog_principal (u : UnitsBar p)
    (hu : ‖(u.val : PadicAlgCl p) - 1‖ < 1) :
    let F := ℚ_[p]⟮(u.val : PadicAlgCl p)⟯
    let v := finUnit F (unitEquiv p u) (IntermediateField.mem_adjoin_simple_self _ _)
    logΩ p (unitEquiv p u) = F.val (padicLog (v.val : F)) := by
  let F := ℚ_[p]⟮(u.val : PadicAlgCl p)⟯
  let v := finUnit F (unitEquiv p u) (IntermediateField.mem_adjoin_simple_self _ _)
  have hnorm : ‖(v.val : F) - 1‖ = ‖(u.val : PadicAlgCl p) - 1‖ := by
    have he := finite_norm_eq p F ((v.val : F) - 1)
    change ‖(v.val : F) - 1‖ = ‖F.val ((v.val : F) - 1)‖ at he
    rw [map_sub, map_one] at he
    exact he
  change logΩ p (unitEquiv p u) = F.val (padicLog (v.val : F))
  rw [logΩ_eq F (unitEquiv p u) (IntermediateField.mem_adjoin_simple_self _ _),
    logU_of_principal hball_auto _ (hnorm.trans_lt hu)]
  rfl

/-- Uniform small-log norm equality in the ORIGINAL ambient norm. -/
theorem rawLog_small_norm (u : UnitsBar p)
    (hu : ‖(u.val : PadicAlgCl p) - 1‖ ≤ ‖2 * (p : PadicAlgCl p)‖) :
    ‖logΩ p (unitEquiv p u)‖ = ‖(u.val : PadicAlgCl p) - 1‖ := by
  let F := ℚ_[p]⟮(u.val : PadicAlgCl p)⟯
  let v := finUnit F (unitEquiv p u) (IntermediateField.mem_adjoin_simple_self _ _)
  have hsub : ‖(v.val : F) - 1‖ = ‖(u.val : PadicAlgCl p) - 1‖ := by
    have he := finite_norm_eq p F ((v.val : F) - 1)
    change ‖(v.val : F) - 1‖ = ‖F.val ((v.val : F) - 1)‖ at he
    rw [map_sub, map_one] at he
    exact he
  have hrad : ‖2 * (p : F)‖ = ‖2 * (p : PadicAlgCl p)‖ := by
    have he := finite_norm_eq p F (2 * (p : F))
    change ‖2 * (p : F)‖ = ‖F.val (2 * (p : F))‖ at he
    simpa only [map_mul, map_ofNat, map_natCast] using he
  have ha : ‖(v.val : F) - 1‖ ≤ ‖2 * (p : F)‖ := by rw [hsub, hrad]; exact hu
  have hu1 : ‖(u.val : PadicAlgCl p) - 1‖ < 1 := by
    rw [← hsub]
    exact ha.trans_lt (norm_two_mul_lt_one (norm_p_lt_one_auto (p := p) (k := F)))
  have hlog : logΩ p (unitEquiv p u) = F.val (padicLog (v.val : F)) :=
    rawLog_principal p u hu1
  have hnormLog := finite_norm_eq p F (padicLog (v.val : F))
  change ‖padicLog (v.val : F)‖ = ‖F.val (padicLog (v.val : F))‖ at hnormLog
  have harg : (1 : F) + ((v.val : F) - 1) = (v.val : F) := by ring
  have hs := Iut.LogLink.norm_padicLog_one_add hp.out
    (norm_p_lt_one_auto (p := p) (k := F)) ha
  rw [harg] at hs
  calc
    ‖logΩ p (unitEquiv p u)‖ = ‖F.val (padicLog (v.val : F))‖ :=
      congrArg (fun x : PadicAlgCl p => ‖x‖) hlog
    _ = ‖padicLog (v.val : F)‖ := hnormLog.symm
    _ = ‖(v.val : F) - 1‖ := hs
    _ = ‖(u.val : PadicAlgCl p) - 1‖ := hsub

/-- Continuity on actual closure units, with no finite-base hypothesis. -/
theorem rawLogHom_continuous : Continuous (rawLogHom p) := by
  apply continuous_of_continuousAt_one
  have hv : Tendsto (fun u : UnitsBar p => (u.val : PadicAlgCl p))
      (𝓝 (1 : UnitsBar p)) (𝓝 (1 : PadicAlgCl p)) :=
    (Units.continuous_val.comp continuous_subtype_val).tendsto _
  have hr : 0 < ‖2 * (p : PadicAlgCl p)‖ := norm_pos_iff.mpr
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hlog : Tendsto (fun u : UnitsBar p => logΩ p (unitEquiv p u))
      (𝓝 (1 : UnitsBar p)) (𝓝 (0 : PadicAlgCl p)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he := Metric.tendsto_nhds.mp hv (min ε ‖2 * (p : PadicAlgCl p)‖)
      (lt_min hε hr)
    filter_upwards [he] with u hu
    rw [dist_eq_norm] at hu ⊢
    rw [sub_zero, rawLog_small_norm p u (hu.le.trans (min_le_right _ _))]
    exact hu.trans_le (min_le_left _ _)
  change Tendsto (rawLogHom p) (𝓝 (1 : UnitsBar p))
    (𝓝 (rawLogHom p 1))
  rw [map_one]
  exact hlog

/-- The defining native analytic series is preserved on every actual
principal unit; the summation is mapped from its true finite source field. -/
theorem analyticLog_series (u : UnitsBar p)
    (hu : ‖(u.val : PadicAlgCl p) - 1‖ < 1) :
    HasSum (nativeLogTerm p u) (analyticLog p (Additive.ofMul (quotientMap p u))) := by
  let F := ℚ_[p]⟮(u.val : PadicAlgCl p)⟯
  let v := finUnit F (unitEquiv p u) (IntermediateField.mem_adjoin_simple_self _ _)
  letI : TopologicalSpace F := (finiteMetric p F).toUniformSpace.toTopologicalSpace
  have hnorm : ‖(v.val : F) - 1‖ = ‖(u.val : PadicAlgCl p) - 1‖ := by
    have he := finite_norm_eq p F ((v.val : F) - 1)
    change ‖(v.val : F) - 1‖ = ‖F.val ((v.val : F) - 1)‖ at he
    rw [map_sub, map_one] at he
    exact he
  have hs := (hasSum_padicLog hp.out (norm_p_lt_one_auto (p := p) (k := F))
    (hnorm.trans_lt hu)).map F.val (finite_inclusion_continuous p F)
  have ht : (F.val ∘ logTerm (v.val : F)) = nativeLogTerm p u := by
    funext n
    simp only [Function.comp_apply, logTerm, nativeLogTerm, map_div₀,
      map_mul, map_pow, map_neg, map_one, map_sub, map_add, map_natCast]
    rfl
  rw [ht] at hs
  have hlog : analyticLog p (Additive.ofMul (quotientMap p u)) =
      F.val (padicLog (v.val : F)) :=
    (analyticLog_mk p u).trans (rawLog_principal p u hu)
  exact hlog.symm ▸ hs

theorem analyticLog_stage_continuous
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (E : FiniteExtension p K) :
    Continuous (fun u : StageUnits p K E =>
      analyticLog p (Additive.ofMul (quotientMap p (unitEmbedding p K E u)))) := by
  have h := continuous_toAdd.comp
    ((rawLogHom_continuous p).comp (unitEmbedding_continuous p K E))
  change Continuous (fun u : StageUnits p K E =>
    logΩ p (unitEquiv p (unitEmbedding p K E u))) at h
  simpa only [analyticLog_mk] using h

/-- The exact original analytic input is now constructed, retaining all of
its power-series, full-GK and arbitrary-intermediate-stage fields. -/
def nativeLogarithm : NativeLogarithm p where
  log := analyticLog p
  principal_series := analyticLog_series p
  galois := analyticLog_galois p
  stage_continuous := analyticLog_stage_continuous p

end Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis.rawLog_small_norm
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis.rawLogHom_continuous
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis.analyticLog_series
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeLogAnalysis.nativeLogarithm
