import FaltingsRRActualGreenPotentialL2

/-! SAME actual original-test Green uniqueness for arithmetic surfaces.
The actual smooth Poisson inverse and original L2 density are constructed
producers,not a supplied spectral/operator interface. Exact historical
analytic input scopes remain explicit;no abstract spectral Green or
coordinate metric identification is asserted by this uniqueness result. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology ContDiff InnerProductSpace
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance : MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance : BorelSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

include P A in
/-- Genuine smooth normalized Poisson solution for EVERY original smooth
zero-mean forcing. SAME positive Faltings action/area,with no PDE premise. -/
theorem actualGreenSmoothMeanZeroPoisson
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (f : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)) (hf0 : (∫ p,f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0) :
    ∃ v : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth), (complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) v = f ∧ (∫ p,v.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
  let g : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth) := ((Real.pi / 2 : ℝ) : ℂ) • f
  have hg0 : (∫ p,g.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
    change (∫ p,((Real.pi / 2 : ℝ) : ℂ) * f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0
    rw [integral_const_mul,hf0,mul_zero]
  have hgL2 : (∫ p,((complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) g) p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 :=
    (integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C.toProjectiveFlatRelativeCurve σ hSmooth P A g)).trans hg0
  obtain ⟨u,hu,_⟩ := complexFibreScalarMeanZeroInverse_existsUnique C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected ((complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) g) hgL2
  obtain ⟨v,hv⟩ := complexFibreScalarPositiveDbar_graph_exists_smooth_input C.toProjectiveFlatRelativeCurve σ hSmooth P A u g hu.1
  have hvgraph : ((complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) v,(complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) g) ∈ (complexFibreScalarPositiveDbar C.toProjectiveFlatRelativeCurve σ hSmooth P A).graph := by
    rw [hv]
    exact hu.1
  have hvL := complexFibreSmoothScalarLaplacian_eq_of_positiveGraph C.toProjectiveFlatRelativeCurve σ hSmooth P A v g hvgraph
  have hv0 : (∫ p,v.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
    calc
      _ = ∫ p,((complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) v) p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
        (integral_congr_ae (complexFibreSmoothScalarToAreaL2_ae C.toProjectiveFlatRelativeCurve σ hSmooth P A v)).symm
      _ = ∫ p,u p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by rw [hv]
      _ = 0 := hu.2
  refine ⟨v,?_,hv0⟩
  rw [complexFibreSmoothScalarFaltingsLaplacian,hvL]
  change (2 / (Real.pi : ℂ)) • (((Real.pi / 2 : ℝ) : ℂ) • f) = f
  rw [smul_smul]
  have hc : (2 / (Real.pi : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [hc,one_smul]

/-- Conjugation is constructed in the actual original smooth test carrier. -/
def actualGreenSmoothConjugate (f : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)) : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth) := by
  letI := complexFibreChartedSpace C.toProjectiveFlatRelativeCurve σ hSmooth
  exact ⟨fun p => Complex.conjCLE (f.val p),Complex.conjCLE.contDiff.contMDiff.comp f.property⟩

include P A in
/-- Full original smooth tests separate a normalized weakly harmonic L2
scalar. The Poisson surjectivity and density are PROVED actual producers. -/
theorem actualGreenWeakHarmonic_zero
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) (u : Lp ℂ 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))
    (hu0 : (∫ p,u p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0)
    (hweak : ∀ t : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth),(∫ p,u p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0) : u = 0 := by
  have huI : Integrable u (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := complexFibreScalarAreaL2_integrable C.toProjectiveFlatRelativeCurve σ hSmooth P A u
  have hV : ((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (complexFibreGlobalAreaMeasure_real_univ_ne_zero C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A q)
  have hmoment (f : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)) : (∫ p,u p * f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
    let m : ℂ := ((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ : ℝ) : ℂ)⁻¹ * ∫ p,f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)
    let f0 : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth) := f - complexFibreSmoothScalarConstant C.toProjectiveFlatRelativeCurve σ hSmooth m
    have hfI : Integrable f.val (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := complexFibreGlobalAreaMeasure_integrable C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A _
      (complexFibreSmoothScalar_continuous C.toProjectiveFlatRelativeCurve σ hSmooth f)
    have hcI : Integrable (fun _ : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ => m) (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
      letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
      exact integrable_const m
    have hf0 : (∫ p,f0.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
      change (∫ p,f.val p-m ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0
      rw [integral_sub hfI hcI,integral_const]
      change (∫ p,f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) -
        ((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ : ℝ) : ℂ) * (((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ : ℝ) : ℂ)⁻¹ * ∫ p,f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0
      rw [← mul_assoc,mul_inv_cancel₀ hV,one_mul,sub_self]
    obtain ⟨v,hv,_⟩ := actualGreenSmoothMeanZeroPoisson C σ hSmooth P A hConnected f0 hf0
    have hz : (∫ p,u p * f0.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by simpa only [hv] using hweak v
    have hprod : Integrable (fun p => u p * f.val p) (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
      (Lp.memLp u).integrable_mul (complexFibreSmoothScalar_memLp C.toProjectiveFlatRelativeCurve σ hSmooth P A f)
    have heq : (fun p => u p * f0.val p) = (fun p => u p * f.val p - m * u p) := by
      funext p
      change u p * (f.val p-m) = u p * f.val p-m*u p
      ring
    have hsub : (∫ p,u p * f0.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = (∫ p,u p * f.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))-m*(∫ p,u p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
      rw [heq,integral_sub hprod (huI.const_mul m),integral_const_mul]
    rw [hu0,mul_zero,sub_zero] at hsub
    exact hsub.symm.trans hz
  have hinner (f : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)) : ⟪(complexFibreSmoothScalarToAreaL2 C.toProjectiveFlatRelativeCurve σ hSmooth P A) f,u⟫_ℂ = 0 := by
    rw [L2.inner_def]
    calc
      _ = ∫ p,u p * (actualGreenSmoothConjugate C σ hSmooth f).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
        apply integral_congr_ae
        filter_upwards [complexFibreSmoothScalarToAreaL2_ae C.toProjectiveFlatRelativeCurve σ hSmooth P A f] with p hp
        rw [hp,RCLike.inner_apply']
        change star (f.val p) * u p = u p * star (f.val p)
        exact mul_comm _ _
      _ = 0 := hmoment _
  have hall (x : Lp ℂ 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) : ⟪x,u⟫_ℂ = 0 := by
    apply (complexFibreSmoothScalarToAreaL2_denseRange C.toProjectiveFlatRelativeCurve σ hSmooth P A).induction_on
      (p := fun x => ⟪x,u⟫_ℂ = 0) x
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    · intro f
      exact hinner f
  exact inner_self_eq_zero.mp (hall u)

include P A in
/-- Uniqueness characterizes the SAME constructed original Green potential
by its actual area,actual positive operator,full original smooth tests and
normalization. No abstract spectrum or compatibility field enters. -/
theorem actualGreenNormalizedPotential_unique
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) (v : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ → ℂ)
    (hv2 : MemLp v 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) (hv0 : (∫ p,v p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0)
    (hvweak : ∀ t : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth),
      Integrable (fun p => v p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p) (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) ∧
      (∫ p,v p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) =
        t.val q - (((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) * (∫ p,t.val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))) :
    v =ᵐ[(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)] complexFibreNormalizedLogPotential C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q := by
  let U := complexFibreNormalizedLogPotential C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q
  have hU2 : MemLp U 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := actualGreenNormalizedPotential_memLp_two C σ hSmooth P A hConnected q
  have hd2 := hv2.sub hU2
  let d : Lp ℂ 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := hd2.toLp (v-U)
  have hdae : d =ᵐ[(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)] (fun p => v p-U p) := hd2.coeFn_toLp
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
  have hvI := hv2.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hUI := hU2.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hd0 : (∫ p,d p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
    rw [integral_congr_ae hdae,integral_sub hvI hUI,hv0,
      complexFibreNormalizedLogPotential_integral C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q,sub_self]
  have hdweak (t : (complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)) : (∫ p,d p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) = 0 := by
    have htV := hvweak t
    have htU := complexFibreNormalizedLogPotential_faltings_weak_identity C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q t
    calc
      _ = ∫ p,(v p-U p) * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
        apply integral_congr_ae
        filter_upwards [hdae] with p hp
        rw [hp]
      _ = (∫ p,v p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))-(∫ p,U p * ((complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A) t).val p ∂(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) := by
        simp_rw [sub_mul]
        exact integral_sub htV.1 htU.1
      _ = 0 := by rw [htV.2,htU.2,sub_self]
  have hz : d = 0 := actualGreenWeakHarmonic_zero C σ hSmooth P A hConnected q d hd0 hdweak
  have hdz : d =ᵐ[(complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)] (fun _ => 0) := by
    rw [hz]
    exact Lp.coeFn_zero ℂ 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)
  filter_upwards [hdae,hdz] with p hp hp0
  exact sub_eq_zero.mp (hp.symm.trans hp0)

end ArithCoh.Faltings.RiemannRochConstruction
