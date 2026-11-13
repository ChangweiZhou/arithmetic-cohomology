import FaltingsLambdaT1iiFinal
import FaltingsR08RealAeNeZero

/-! # Theorem 2 without the orthonormal-basis hypotheses

`faltingsTheorem2_T1iiFinal` (`rr/FaltingsLambdaT1iiFinal.lean`) is stated for every basis `b` of
`Γ(X_σ, O(D)) = L(D)` together with two hypotheses on `b`: `hmem` (`‖1‖_{O(D)} b_j ∈ L²(μ)`) and
`hON` (`L²(μ)`-orthonormality). Here both are discharged:

* **`xSigmaUnitary_bounded`** / **`xSigmaUnitary_memLp`**: for every `f ∈ L(D)` the unitary value
  `x ↦ ‖1‖_{O(D)}(x) f(x) = Π_y G(y, x)^{D(y)} f(x)` is bounded and a.e. strongly measurable, hence
  in `L²(μ)` (indeed in every `Lᵖ`). Near `y` one has `G(y, ·) = |z − z(y)| e^{−h}` in the
  canonical unit chart at `y` (`complexFibreMultiplicativeGreen_chart_eventuallyEq`) and
  `ord_y f ≥ −D(y)`, so `|z − z(y)|^{D(y)} |f|` stays bounded; off `supp D` the function is
  continuous.
* **`xSigma_exists_L2_orthonormalBasis`**: `L(D)` has an `L²(μ)`-orthonormal basis indexed by
  `Fin (dim L(D))`. The map `f ↦ [‖1‖_{O(D)} f] ∈ L²(μ)` is linear and injective (a nonzero `f` has
  finitely many zeros, `complexFibreRRL_zeroSet_finite`, and `μ` has no atoms and positive total mass);
  the Gram–Schmidt basis `stdOrthonormalBasis` of its (finite-dimensional) image in the Hilbert
  space `L²(μ)` pulls back to `L(D)`.
* **`faltingsTheorem2_T1iiFinal_ONB`**: Theorem 2 at `G_{μ_Ar}` with no hypothesis on a basis:
  for `deg D ≥ d₀` and `Ω(D) = 0`, an `L²(μ_Ar)`-orthonormal basis of `Γ(X_σ, O(D))` **exists**,
  and for **every** such basis the Theorem-1 volume of the unit ball is `≥ exp(−ε (deg D)²)`.
  Named classical inputs are exactly those of `faltingsTheorem2_T1iiFinal`
  (`XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`).
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField MeasureTheory Module Filter Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta.LambdaLine ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ComplexConjugate

namespace ArithCoh.Faltings.Theorem2

section ONB

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsT2ONBTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance faltingsT2ONBMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance faltingsT2ONBBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance faltingsT2ONBT2 : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ
local instance faltingsT2ONBCompact : CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "Gr" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

local instance faltingsT2ONBFinite : IsFiniteMeasure μA :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth _ P A

/-- Pure linear algebra: an injective linear map `T` from a finite-dimensional `V` into an inner
product space pulls back an orthonormal basis of `range T` (Gram–Schmidt) to a basis of `V`
indexed by `Fin (dim V)`. -/
theorem faltingsT2_exists_basis_orthonormal_image {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : V →ₗ[ℂ] H) (hT : Function.Injective T) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      ∀ i j, inner ℂ (T (b i)) (T (b j)) = if i = j then (1 : ℂ) else 0 := by
  classical
  let e := LinearEquiv.ofInjective T hT
  haveI : FiniteDimensional ℂ (LinearMap.range T) := LinearEquiv.finiteDimensional e
  have hdim : finrank ℂ (LinearMap.range T) = finrank ℂ V := e.finrank_eq.symm
  let o := stdOrthonormalBasis ℂ (LinearMap.range T)
  refine ⟨(o.toBasis.map e.symm).reindex (finCongr hdim), fun i j => ?_⟩
  have key : ∀ i, T ((o.toBasis.map e.symm).reindex (finCongr hdim) i) =
      (o ((finCongr hdim).symm i) : H) := by
    intro i
    rw [Basis.reindex_apply, Basis.map_apply, OrthonormalBasis.coe_toBasis,
      ← LinearEquiv.ofInjective_apply (h := hT), LinearEquiv.apply_symm_apply]
  rw [key, key, ← Submodule.coe_inner, orthonormal_iff_ite.mp o.orthonormal]
  exact if_congr (finCongr hdim).symm.injective.eq_iff rfl rfl

/-- `|z − a|^n |f(z)|` is bounded near `a` when `ord_a f ≥ −n`. -/
theorem faltingsT2_zpow_mul_bdd {f : ℂ → ℂ} {a : ℂ} {n : ℤ} (hf : MeromorphicAt f a)
    (hord : ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f a) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ ^ n * ‖f z‖ ≤ M := by
  cases h : meromorphicOrderAt f a with
  | top =>
    have h0 := meromorphicOrderAt_eq_top_iff.mp h
    exact ⟨0, h0.mono fun z hz => by simp [hz]⟩
  | coe m =>
    obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp h
    rw [h] at hord
    have hm : -n ≤ m := by exact_mod_cast hord
    have hgc : ∀ᶠ z in 𝓝 a, ‖g z‖ ≤ ‖g a‖ + 1 :=
      (hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖g a‖))).mono fun _ h => h.le
    have hball : ∀ᶠ z in 𝓝 a, ‖z - a‖ ≤ 1 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds a one_pos) fun z hz => by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        exact hz.le
    refine ⟨‖g a‖ + 1, ?_⟩
    filter_upwards [hfg, nhdsWithin_le_nhds hgc, nhdsWithin_le_nhds hball, self_mem_nhdsWithin]
      with z hz hgz hza hne
    have hne' : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    rw [hz, norm_smul, norm_zpow, ← mul_assoc, ← zpow_add₀ hne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n + m = k := ⟨(n + m).toNat, by omega⟩
    rw [hk, zpow_natCast]
    calc ‖z - a‖ ^ k * ‖g z‖ ≤ 1 * (‖g a‖ + 1) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hza) hgz (norm_nonneg _) zero_le_one
      _ = ‖g a‖ + 1 := one_mul _

theorem faltingsT2_admWeight_split [DecidableEq (ComplexRationalPoint C σ)] (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (D : ComplexFibreAnalyticDivisor C σ) (y x : ComplexRationalPoint C σ) :
    xSigmaAdmWeight G D x = G y x ^ D y * ∏ y' ∈ D.support.erase y, G y' x ^ D y' := by
  classical
  by_cases hy : y ∈ D.support
  · exact (Finset.mul_prod_erase _ (fun y' => G y' x ^ D y') hy).symm
  · rw [Finsupp.notMem_support_iff.1 hy, zpow_zero, one_mul, Finset.erase_eq_of_notMem hy]
    rfl

/-- The product `Π_{y' ∈ T, y' ≠ x} G(y', ·)^{D(y')}` is continuous at `x` when `x ∉ T`. -/
theorem faltingsT2_weightProd_continuousAt (D : ComplexFibreAnalyticDivisor C σ)
    (T : Finset (ComplexRationalPoint C σ)) (x : ComplexRationalPoint C σ) (hx : x ∉ T) :
    ContinuousAt (fun p => ∏ y' ∈ T, Gr y' p ^ D y') x := by
  refine tendsto_finset_prod T fun y' hy' => ?_
  have hne : x ≠ y' := fun h => hx (h ▸ hy')
  exact ((complexFibreMultiplicativeGreen_continuous C σ hSmooth P A hConnected y').continuousAt.zpow₀
    (D y') (Or.inl (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected y' x hne).ne'))

/-- **Local boundedness of `‖1‖_{O(D)} f`** at every point. -/
theorem xSigmaUnitary_locally_bounded (D : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) (y : ComplexRationalPoint C σ) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 y, ‖xSigmaUnitary C σ hSmooth P A hConnected D f.val x‖ ≤ M := by
  classical
  set k := complexFibreCanonicalUnitFrameChart C σ y with hkdef
  set a : ℂ := (φ k) y with hadef
  have hy : y ∈ (φ k).source := complexFibreLineFrameChart_mem_source C σ hSmooth O k
  have haT : a ∈ (φ k).target := (φ k).map_source hy
  have hsa : (φ k).symm a = y := (φ k).left_inv hy
  -- the chart order condition
  have hmer : MeromorphicAt (f.val k) a := complexFibreRRL_meromorphicAt f haT
  have hord : ((-(D y) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (f.val k) a := by
    by_cases hD : D y = 0
    · rw [hD, neg_zero]
      exact (f.property.1 k a haT (by rw [hsa]; exact hD)).meromorphicOrderAt_nonneg
    · have h := (f.property.2.1 k a haT (by rw [hsa]; exact hD)).2.2
      rw [hsa] at h
      exact h
  obtain ⟨M1, hM1⟩ := faltingsT2_zpow_mul_bdd hmer hord
  -- the chart pulls `𝓝[≠] y` to `𝓝[≠] a`
  have hT : Tendsto (φ k) (𝓝[≠] y) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((φ k).continuousAt hy).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds ((φ k).open_source.mem_nhds hy), self_mem_nhdsWithin]
      with x hx hxy
    exact fun h => hxy ((φ k).injOn hx hy h)
  -- Green's factorization `G(y, x) = |z(x) − a| E(x)`
  set E : ComplexRationalPoint C σ → ℝ := fun p =>
    Real.exp (-((complexFibreLogRegularPart C σ hSmooth P A hConnected y).val p).re) with hEdef
  have he : ∀ᶠ p in 𝓝 y, Gr y p = ‖(φ k) p - a‖ * E p := by
    filter_upwards [(φ k).open_source.mem_nhds hy, ((φ k).continuousAt hy).eventually
      (complexFibreMultiplicativeGreen_chart_eventuallyEq C σ hSmooth P A hConnected y)] with p hp hh
    rw [← hkdef, (φ k).left_inv hp] at hh
    exact hh
  have hEc : ContinuousAt (fun p => E p ^ D y) y :=
    (Real.continuous_exp.continuousAt.comp ((Complex.continuous_re.comp
      (complexFibreLogRegularPart_continuous C σ hSmooth P A hConnected y)).continuousAt.neg)).zpow₀
      (D y) (Or.inl (Real.exp_pos _).ne')
  have hRc := faltingsT2_weightProd_continuousAt C σ hSmooth P A hConnected D (D.support.erase y) y
    (Finset.notMem_erase y D.support)
  have hEb : ∀ᶠ p in 𝓝 y, ‖E p ^ D y‖ ≤ ‖E y ^ D y‖ + 1 :=
    (hEc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hRb : ∀ᶠ p in 𝓝 y, ‖∏ y' ∈ D.support.erase y, Gr y' p ^ D y'‖ ≤
      ‖∏ y' ∈ D.support.erase y, Gr y' y ^ D y'‖ + 1 :=
    (hRc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  set B : ℝ := (‖E y ^ D y‖ + 1) * (‖∏ y' ∈ D.support.erase y, Gr y' y ^ D y'‖ + 1) * max M1 0
  refine ⟨max B ‖xSigmaUnitary C σ hSmooth P A hConnected D f.val y‖, ?_⟩
  have hpunct : ∀ᶠ x in 𝓝[≠] y, ‖xSigmaUnitary C σ hSmooth P A hConnected D f.val x‖ ≤ B := by
    filter_upwards [hT.eventually hM1, self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((φ k).open_source.mem_nhds hy), nhdsWithin_le_nhds he,
      nhdsWithin_le_nhds hEb, nhdsWithin_le_nhds hRb] with x hx hxy hxs hxe hxE hxR
    have hza : (φ k) x ≠ a := fun h => hxy ((φ k).injOn hxs hy h)
    have hpos : 0 < ‖(φ k) x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    unfold xSigmaUnitary
    rw [xSigmaEval_eq_chart C σ hSmooth f hxs, norm_mul, Complex.norm_real,
      faltingsT2_admWeight_split C σ Gr D y x, hxe, mul_zpow, norm_mul, norm_mul,
      Real.norm_of_nonneg (zpow_nonneg hpos.le _)]
    have h1 : ‖(φ k) x - a‖ ^ D y * ‖f.val k ((φ k) x)‖ ≤ max M1 0 := hx.trans (le_max_left _ _)
    have h0 : 0 ≤ ‖(φ k) x - a‖ ^ D y * ‖f.val k ((φ k) x)‖ :=
      mul_nonneg (zpow_nonneg hpos.le _) (norm_nonneg _)
    calc ‖(φ k) x - a‖ ^ D y * ‖E x ^ D y‖ * ‖∏ y' ∈ D.support.erase y, Gr y' x ^ D y'‖ *
          ‖f.val k ((φ k) x)‖
        = (‖E x ^ D y‖ * ‖∏ y' ∈ D.support.erase y, Gr y' x ^ D y'‖) *
          (‖(φ k) x - a‖ ^ D y * ‖f.val k ((φ k) x)‖) := by ring
      _ ≤ ((‖E y ^ D y‖ + 1) * (‖∏ y' ∈ D.support.erase y, Gr y' y ^ D y'‖ + 1)) * max M1 0 :=
          mul_le_mul (mul_le_mul hxE hxR (norm_nonneg _) (by positivity)) h1 h0 (by positivity)
      _ = B := rfl
  filter_upwards [eventually_nhdsWithin_iff.mp hpunct] with x hx
  by_cases hxy : x = y
  · rw [hxy]; exact le_max_right _ _
  · exact (hx hxy).trans (le_max_left _ _)

/-- **`‖1‖_{O(D)} f` is bounded** on the compact `X_σ`. -/
theorem xSigmaUnitary_bounded (D : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    ∃ M : ℝ, ∀ x, ‖xSigmaUnitary C σ hSmooth P A hConnected D f.val x‖ ≤ M := by
  classical
  choose M hM using xSigmaUnitary_locally_bounded C σ hSmooth P A hConnected D f
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {x | _ ≤ M y})
    (fun y _ => hM y)
  refine ⟨∑ y ∈ t, max (M y) 0, fun x => ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact (show _ ≤ M y from hxy).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun y => max (M y) 0) (fun _ _ => le_max_right _ _) hyt))

/-- Off `supp D`, `‖1‖_{O(D)} f` is continuous. -/
theorem xSigmaUnitary_continuousOn (D : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    ContinuousOn (xSigmaUnitary C σ hSmooth P A hConnected D f.val) (↑D.support)ᶜ := by
  classical
  intro x hx
  have hx0 : D x = 0 := by
    by_contra h
    exact hx (Finsupp.mem_support_iff.mpr h)
  set k := complexFibreCanonicalUnitFrameChart C σ x
  have hxs : x ∈ (φ k).source := complexFibreLineFrameChart_mem_source C σ hSmooth O k
  have han : AnalyticAt ℂ (f.val k) ((φ k) x) :=
    f.property.1 k _ ((φ k).map_source hxs) (by rw [(φ k).left_inv hxs]; exact hx0)
  have hW : ContinuousAt (fun p => xSigmaAdmWeight (Gr) D p) x :=
    faltingsT2_weightProd_continuousAt C σ hSmooth P A hConnected D D.support x hx
  have hF : ContinuousAt (fun p => (xSigmaAdmWeight (Gr) D p : ℂ) * f.val k ((φ k) p)) x :=
    (Complex.continuous_ofReal.continuousAt.comp hW).mul
      (han.continuousAt.comp ((φ k).continuousAt hxs))
  refine (hF.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [(φ k).open_source.mem_nhds hxs] with p hp
  unfold xSigmaUnitary
  rw [xSigmaEval_eq_chart C σ hSmooth f hp]

local instance faltingsT2ONBNoAtoms : NoAtoms μA :=
  ⟨fun p => arakelovGlobalAreaMeasure_singleton C σ hSmooth P A p⟩

/-- **`‖1‖_{O(D)} f ∈ Lᵖ(μ)`** for every `f ∈ L(D)` and every `p`. -/
theorem xSigmaUnitary_memLp (D : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) (p : ENNReal) :
    MemLp (xSigmaUnitary C σ hSmooth P A hConnected D f.val) p μA := by
  obtain ⟨M, hM⟩ := xSigmaUnitary_bounded C σ hSmooth P A hConnected D f
  have hs : MeasurableSet ((↑D.support : Set (ComplexRationalPoint C σ))ᶜ) :=
    D.support.finite_toSet.measurableSet.compl
  have hmeas := (xSigmaUnitary_continuousOn C σ hSmooth P A hConnected D f).aestronglyMeasurable
    (μ := μA) hs
  have hae : ∀ᵐ x ∂μA, x ∈ ((↑D.support : Set (ComplexRationalPoint C σ))ᶜ) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (D.support.finite_toSet.measure_zero μA)
    simpa using hx
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hmeas
  exact MemLp.of_bound hmeas M (ae_of_all _ hM)

/-- `f ↦ ‖1‖_{O(D)} f` is linear. -/
theorem xSigmaUnitary_add (D : ComplexFibreAnalyticDivisor C σ)
    (f g : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaUnitary C σ hSmooth P A hConnected D (f + g).val =
      xSigmaUnitary C σ hSmooth P A hConnected D f.val +
        xSigmaUnitary C σ hSmooth P A hConnected D g.val := by
  funext x
  simp only [xSigmaUnitary, xSigmaEval, Submodule.coe_add, Pi.add_apply]
  ring

theorem xSigmaUnitary_smul (D : ComplexFibreAnalyticDivisor C σ) (c : ℂ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaUnitary C σ hSmooth P A hConnected D (c • f).val =
      c • xSigmaUnitary C σ hSmooth P A hConnected D f.val := by
  funext x
  simp only [xSigmaUnitary, xSigmaEval, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The linear map `L(D) → L²(μ)`, `f ↦ [‖1‖_{O(D)} f]`. -/
def xSigmaL2Map (D : ComplexFibreAnalyticDivisor C σ) :
    complexFibreAnalyticLSubmodule C σ hSmooth D →ₗ[ℂ] Lp ℂ 2 μA where
  toFun f := (xSigmaUnitary_memLp C σ hSmooth P A hConnected D f 2).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
      rw [xSigmaUnitary_add C σ hSmooth P A hConnected D f g])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by
      rw [xSigmaUnitary_smul C σ hSmooth P A hConnected D c f])

theorem xSigmaL2Map_injective [ConnectedSpace (ComplexRationalPoint C σ)]
    (D : ComplexFibreAnalyticDivisor C σ) :
    Function.Injective (xSigmaL2Map C σ hSmooth P A hConnected D) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  by_contra hf0
  have h1 : xSigmaUnitary C σ hSmooth P A hConnected D f.val =ᵐ[μA] 0 :=
    ((xSigmaUnitary_memLp C σ hSmooth P A hConnected D f 2).coeFn_toLp).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hf)
  have hfin := complexFibreRRL_zeroSet_finite C σ hSmooth f hf0
  have hZ : {x | xSigmaUnitary C σ hSmooth P A hConnected D f.val x = 0} ⊆
      {x | xSigmaEval hSmooth f.val x = 0} ∪ ↑D.support := by
    intro x hx
    by_cases hD : D x = 0
    · left
      have hw := xSigmaAdmWeight_pos (xSigmaGr_pos C σ hSmooth P A hConnected) hD
      have hx' : (xSigmaAdmWeight (Gr) D x : ℂ) * xSigmaEval hSmooth f.val x = 0 := hx
      rcases mul_eq_zero.mp hx' with h | h
      · exact absurd (by exact_mod_cast h) hw.ne'
      · exact h
    · right
      exact Finsupp.mem_support_iff.mpr hD
  have hnull : μA {x | xSigmaUnitary C σ hSmooth P A hConnected D f.val x = 0} = 0 :=
    measure_mono_null hZ ((hfin.union D.support.finite_toSet).measure_zero μA)
  have h2 : μA {x | ¬ xSigmaUnitary C σ hSmooth P A hConnected D f.val x = 0} = 0 := by
    have := ae_iff.mp h1
    simpa using this
  have huniv : μA univ = 0 :=
    measure_mono_null (fun x _ => by
      by_cases h : xSigmaUnitary C σ hSmooth P A hConnected D f.val x = 0
      exacts [Or.inl h, Or.inr h]) (measure_union_null hnull h2)
  exact complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth _ P A
    (Classical.arbitrary _) (by simp [Measure.real, huniv])

theorem xSigmaL2Map_apply (D : ComplexFibreAnalyticDivisor C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaL2Map C σ hSmooth P A hConnected D f =
      (xSigmaUnitary_memLp C σ hSmooth P A hConnected D f 2).toLp _ := rfl

/-- **`L(D)` has an `L²(μ)`-orthonormal basis** (in the unitary values `‖1‖_{O(D)} f`), indexed by
`Fin (dim L(D))`: Gram–Schmidt (`stdOrthonormalBasis`) in the image of `L(D)` in `L²(μ)`. -/
theorem xSigma_exists_L2_orthonormalBasis [ConnectedSpace (ComplexRationalPoint C σ)]
    (D : ComplexFibreAnalyticDivisor C σ) :
    ∃ b : Basis (Fin (finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D))) ℂ
        (complexFibreAnalyticLSubmodule C σ hSmooth D),
      FaltingsT2Orthonormal μA fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val := by
  classical
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) D
  obtain ⟨b, hb⟩ := faltingsT2_exists_basis_orthonormal_image
    (xSigmaL2Map C σ hSmooth P A hConnected D) (xSigmaL2Map_injective C σ hSmooth P A hConnected D)
  refine ⟨b, fun i j => ?_⟩
  rw [← hb i j, xSigmaL2Map_apply, xSigmaL2Map_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(xSigmaUnitary_memLp C σ hSmooth P A hConnected D (b i) 2).coeFn_toLp,
    (xSigmaUnitary_memLp C σ hSmooth P A hConnected D (b j) 2).coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply']

end ONB

end ArithCoh.Faltings.Theorem2

namespace ArithCoh.Faltings.Noether

open ArithCoh.RelativeCanonical ArithCoh.Faltings.Theorem2

local instance faltingsT2ONBFinalTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsT2ONBFinalMeasurableSpace {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

section MuArONB

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "μAr" => arakelovMuAr C σ hSmooth hGI hg
local notation "GAr" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "μ" => complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P (arakelovMuAr C σ hSmooth hGI hg)

/-- **Faltings' Theorem 2 on `X_σ` at `G_{μ_Ar}` (p. 398), without hypotheses on the basis.**
For every Theorem-1 system `ν` and `ε > 0` there is `d₀` such that for every divisor `D` with
`deg D ≥ d₀` and `Ω(D) = 0`:
1. `Γ(X_σ, O(D)) = L(D)` has an `L²(μ_Ar)`-orthonormal basis `b` (in the unitary values
   `‖1‖_{O(D)} b_j`, which lie in `L²`), and for it
   `Vol{f : ∫ ‖f‖² dμ_Ar ≤ 1} ≥ exp(−ε (deg D)²)` (Theorem-1 volume);
2. the same bound holds for **every** `L²(μ_Ar)`-orthonormal basis of `L(D)`.
The `L²` memberships (`hmem` of `faltingsTheorem2_T1iiFinal`) are proved (`xSigmaUnitary_memLp`);
orthonormality is the definition of the basis (part 2) and its existence is proved (part 1).
Named classical inputs: those of `faltingsTheorem2_T1iiFinal` (Jacobi inversion at divisor level
`XSigmaJacobiRepresentationDiv`, Abel's theorem `XSigmaAbelPrincipal`, generation of principal
divisors by pair-shaped ones `XSigmaPrincipalPairGenerated`). -/
theorem faltingsTheorem2_T1iiFinal_ONB (p₀ : ComplexRationalPoint C₀ σ)
    (hrep : XSigmaJacobiRepresentationDiv C σ hSmooth P hGI hg hConnected p₀)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    (hpair : XSigmaPrincipalPairGenerated C σ hSmooth P hGI hg hConnected p₀)
    (ε : ℝ) (hε : 0 < ε) {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν) :
    ∃ d₀ : ℕ, ∀ (D : ComplexFibreAnalyticDivisor C₀ σ),
      (d₀ : ℤ) ≤ complexFibreAnalyticDivisorDeg D →
      ∀ (hΩ : finrank ℂ ((dAr).Ω D) = 0),
        (∃ (b : Basis (Fin (finrank ℂ ((dAr).L D))) ℂ ((dAr).L D))
          (hON : FaltingsT2Orthonormal (μ)
            fun j => xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val),
          Real.exp (-(ε * (complexFibreAnalyticDivisorDeg D : ℝ) ^ 2)) ≤
            faltingsT2Volume (μ) (GAr)
              (xSigmaT2Data C₀ σ hSmooth P (μAr) hConnected ν hν D hΩ b
                (fun j => xSigmaUnitary_memLp C₀ σ hSmooth P (μAr) hConnected D (b j) 2) hON)) ∧
        ∀ {r : ℕ} (b : Basis (Fin r) ℂ ((dAr).L D))
          (hON : FaltingsT2Orthonormal (μ)
            fun j => xSigmaUnitary C₀ σ hSmooth P (μAr) hConnected D (b j).val),
          Real.exp (-(ε * (complexFibreAnalyticDivisorDeg D : ℝ) ^ 2)) ≤
            faltingsT2Volume (μ) (GAr)
              (xSigmaT2Data C₀ σ hSmooth P (μAr) hConnected ν hν D hΩ b
                (fun j => xSigmaUnitary_memLp C₀ σ hSmooth P (μAr) hConnected D (b j) 2) hON) := by
  obtain ⟨d₀, h⟩ := faltingsTheorem2_T1iiFinal C σ hSmooth P hGI hg hConnected p₀ hrep hAbel hpair
    ε hε hν
  refine ⟨d₀, fun D hD hΩ => ⟨?_, fun b hON => h D hD hΩ b _ hON⟩⟩
  obtain ⟨b, hON⟩ := xSigma_exists_L2_orthonormalBasis C₀ σ hSmooth P (μAr) hConnected D
  exact ⟨b, hON, h D hD hΩ b _ hON⟩

end MuArONB

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Theorem2.xSigmaUnitary_bounded
#print axioms ArithCoh.Faltings.Theorem2.xSigmaUnitary_memLp
#print axioms ArithCoh.Faltings.Theorem2.xSigmaL2Map_injective
#print axioms ArithCoh.Faltings.Theorem2.xSigma_exists_L2_orthonormalBasis
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem2_T1iiFinal_ONB
