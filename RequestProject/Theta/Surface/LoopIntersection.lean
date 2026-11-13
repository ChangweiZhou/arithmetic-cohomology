module

public import RequestProject.Theta.Surface.LoopAreaAnalytic

/-!
# The intersection form `E` on the loop lattice, and `K = −E⁻¹`

Following the blueprint of jacobian-variety (`JacobianChallenge.Surface.Bf`, `Bf_mem`,
`eq_zero_of_Bf` in `Surface/PeriodDiscrete.lean`, MIT licence, https://github.com/tangentproofs/jacobian-variety),
re-done on our `holForms`, `formInner` and chart chains (not imported):

* `rieszForm φ`: the L²-dual holomorphic form of a functional, `⟨ω, rieszForm φ⟩ = φ ω`.
* `intersectionMatrix b`: `E_ts = Im (b_s (rieszForm b_t))` for a ℤ-basis `b` of `Λ`
  (`π · E` is jacobian-variety's `Bf`).
* `areaMatrix_mul_intersection : K * Eᵀ = 1` for **every** real area matrix `K` of `b` (in particular for the
  cup matrix), hence `K = −E⁻¹` and `E` is non-degenerate.
* The restated T6 inputs: **L2′** `LoopIntersectionIntegral` (`E` integral; jacobian-variety's `Bf_mem`) and
  **L3′** `LoopIntersectionUnimodular` (`det E = ±1`), and `loopArea_of_intersection`:
  `L2′ ∧ L3′ → LoopAreaIntegral ∧ LoopAreaUnimodular`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Matrix
open scoped Topology ComplexConjugate
open ArithCoh.Jorgenson.Surface

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Additivity of the area pairing -/

theorem integrableOn_formInner_density [CompactSpace M] (P : ChartPartition S) (f g : holForms S) (i : S.ι) :
    IntegrableOn (fun z => ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
      f.1 i z * conj (g.1 i z)) (S.chart i).target := by
  have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
      (S.chart i).target :=
    (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
  refine integrableOn_target_of_vanishC i
    (((continuous_ofReal.comp_continuousOn hρc).mul (f.2.1 i).continuousOn).mul
      (continuous_conj.comp_continuousOn (g.2.1 i).continuousOn))
    (isClosed_tsupport _).isCompact (P.subordinate i) fun z _ hz => ?_
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem formInner_add_left [CompactSpace M] (P : ChartPartition S) (f f' g : holForms S) :
    formInner S P (f + f') g = formInner S P f g + formInner S P f' g := by
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (integrableOn_formInner_density P f g i)
    (integrableOn_formInner_density P f' g i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ * (f.1 i z + f'.1 i z) * _ = _
  ring

theorem formInner_add_right [CompactSpace M] (P : ChartPartition S) (f g g' : holForms S) :
    formInner S P f (g + g') = formInner S P f g + formInner S P f g' := by
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (integrableOn_formInner_density P f g i)
    (integrableOn_formInner_density P f g' i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change _ * _ * conj (g.1 i z + g'.1 i z) = _
  rw [map_add]
  ring

/-! ### The L²-dual (Riesz) form -/

section Riesz

variable [CompactSpace M] [T2Space M]

/-- `ν ↦ ⟨·, ν⟩`, a real-linear map into the dual. -/
def innerDual (P : ChartPartition S) : holForms S →ₗ[ℝ] (holForms S →ₗ[ℂ] ℂ) where
  toFun ν :=
    { toFun := fun ω => formInner S P ω ν
      map_add' := fun ω ω' => formInner_add_left P ω ω' ν
      map_smul' := fun c ω => formInner_smul_left P c ω ν }
  map_add' ν ν' := LinearMap.ext fun ω => formInner_add_right P ω ν ν'
  map_smul' r ν := LinearMap.ext fun ω => by
    change formInner S P ω ((r : ℂ) • ν) = r • formInner S P ω ν
    rw [formInner_smul_right, conj_ofReal, real_smul]

set_option synthInstance.maxHeartbeats 200000 in
theorem innerDual_bijective (P : ChartPartition S) : Function.Bijective (innerDual P) := by
  haveI := holForms_finiteDimensional (S := S)
  haveI : FiniteDimensional ℝ (holForms S) := Module.Finite.trans ℂ (holForms S)
  have hinj : Function.Injective (innerDual P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ν hν
    exact eq_zero_of_formInner_self_eq_zero S P (LinearMap.congr_fun hν ν)
  refine ⟨hinj, ?_⟩
  have h : Module.finrank ℝ (holForms S) = Module.finrank ℝ (holForms S →ₗ[ℂ] ℂ) := by
    rw [finrank_real_of_complex, finrank_real_of_complex]
    exact congrArg (2 * ·) (Subspace.dual_finrank_eq (K := ℂ) (V := holForms S)).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hinj

variable (S) in
/-- A fixed chart partition. -/
def stdPartition : ChartPartition S := (exists_chartPartition S).some

/-- The L²-dual form of a functional: `⟨ω, rieszForm φ⟩ = φ ω`. -/
def rieszForm (φ : holForms S →ₗ[ℂ] ℂ) : holForms S :=
  (LinearEquiv.ofBijective _ (innerDual_bijective (stdPartition S))).symm φ

theorem formInner_rieszForm (P : ChartPartition S) (φ : holForms S →ₗ[ℂ] ℂ) (ω : holForms S) :
    formInner S P ω (rieszForm φ) = φ ω := by
  rw [formInner_indep S P (stdPartition S)]
  have h := (LinearEquiv.ofBijective _ (innerDual_bijective (stdPartition S))).apply_symm_apply φ
  exact LinearMap.congr_fun h ω

end Riesz

/-! ### The intersection matrix and `K Eᵀ = 1` -/

section Intersection

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ (loopPeriods S))

/-- The intersection matrix `E_ts = Im (b_s (rieszForm b_t))`. -/
def intersectionMatrix : Matrix (Fin n) (Fin n) ℝ :=
  fun t s => ((b s : holForms S →ₗ[ℂ] ℂ) (rieszForm (b t : holForms S →ₗ[ℂ] ℂ))).im

/-- `Im ⟨f, g⟩ = Σ K_rs Re b_r(f) Re b_s(g)` for any real area matrix. -/
theorem im_formInner_of_isRealAreaMatrix {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsRealAreaMatrix (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K) (P : ChartPartition S)
    (f g : holForms S) :
    (formInner S P f g).im = ∑ r, ∑ s, K r s * ((b r : holForms S →ₗ[ℂ] ℂ) f).re *
      ((b s : holForms S →ₗ[ℂ] ℂ) g).re := by
  obtain ⟨hβ, hα⟩ := hK
  set x := fun r => (b r : holForms S →ₗ[ℂ] ℂ) f
  set y := fun s => (b s : holForms S →ₗ[ℂ] ℂ) g
  have hdot : ∀ (u v : Fin n → ℂ), u ⬝ᵥ (K.map ((↑) : ℝ → ℂ) *ᵥ v) =
      ∑ r, ∑ s, (K r s : ℂ) * u r * v s := by
    intro u v
    simp only [dotProduct, mulVec, map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have h1 := hβ P f g
  have h2 := hα f g
  rw [hdot] at h1 h2
  -- `⟨f, g⟩ = (i/2)(Σ K x conj y + Σ K x y) = i Σ K x Re y`
  have h3 : formInner S P f g = I * ∑ r, ∑ s, (K r s : ℂ) * x r * ((y s).re : ℂ) := by
    rw [h1]
    have h4 : ∀ r s, (K r s : ℂ) * x r * ((y s).re : ℂ) =
        ((K r s : ℂ) * x r * conj (y s) + (K r s : ℂ) * x r * y s) / 2 := by
      intro r s
      rw [Complex.re_eq_add_conj]
      ring
    simp only [h4, ← Finset.sum_div, Finset.sum_add_distrib]
    change _ = I * ((∑ r, ∑ s, (K r s : ℂ) * x r * conj (y s) +
      ∑ r, ∑ s, (K r s : ℂ) * x r * y s) / 2)
    rw [h2]
    ring
  rw [h3]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- The real-period map of a basis is a bijection `holForms S ≃ ℝ^{2g}`. -/
theorem realPeriods_basis_surjective (hn : n = 2 * genus S) :
    Function.Surjective (LinearMap.pi fun r => Complex.reLm ∘ₗ
      ((b r : holForms S →ₗ[ℂ] ℂ).restrictScalars ℝ) : holForms S →ₗ[ℝ] (Fin n → ℝ)) := by
  haveI := holForms_finiteDimensional (S := S)
  haveI : FiniteDimensional ℝ (holForms S) := Module.Finite.trans ℂ (holForms S)
  set T : holForms S →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun r => Complex.reLm ∘ₗ
    ((b r : holForms S →ₗ[ℂ] ℂ).restrictScalars ℝ)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine eq_zero_of_re_loopPeriods f fun γ => ?_
    have h := loopPeriod_expand b ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩ f
    change (chainIntegral S γ f).re = 0
    rw [h, Complex.re_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr : ((b r : holForms S →ₗ[ℂ] ℂ) f).re = 0 := congrFun hf r
    simp [Complex.mul_re, hr]
  have h : Module.finrank ℝ (holForms S) = Module.finrank ℝ (Fin n → ℝ) := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun, hn, genus]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hinj

/-- **`K Eᵀ = 1`** for every real area matrix `K` of a ℤ-basis of rank `2g`. -/
theorem areaMatrix_mul_intersection (hn : n = 2 * genus S) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsRealAreaMatrix (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K) :
    K * (intersectionMatrix b)ᵀ = 1 := by
  set P := stdPartition S
  -- `Re b_t(f) = Σ_r (Σ_s K_rs E_ts) Re b_r(f)`
  have key : ∀ t f, ((b t : holForms S →ₗ[ℂ] ℂ) f).re =
      ∑ r, (∑ s, K r s * intersectionMatrix b t s) * ((b r : holForms S →ₗ[ℂ] ℂ) f).re := by
    intro t f
    have h := im_formInner_of_isRealAreaMatrix b hK P f (I • rieszForm (b t : holForms S →ₗ[ℂ] ℂ))
    rw [formInner_smul_right, formInner_rieszForm] at h
    simp only [map_smul, smul_eq_mul, conj_I, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_mul, Complex.neg_im, Complex.mul_im, zero_add] at h
    simp only [intersectionMatrix, Finset.sum_mul]
    have h' : ((b t : holForms S →ₗ[ℂ] ℂ) f).re = ∑ r, ∑ s, K r s *
        ((b r : holForms S →ₗ[ℂ] ℂ) f).re *
        ((b s : holForms S →ₗ[ℂ] ℂ) (rieszForm (b t : holForms S →ₗ[ℂ] ℂ))).im := by
      have := congrArg Neg.neg h
      simp only [neg_neg, ← Finset.sum_neg_distrib] at this
      rw [this]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [h']
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  -- compare coefficients via the surjective real-period map
  ext r t
  obtain ⟨f, hf⟩ := realPeriods_basis_surjective b hn (Pi.single r 1)
  have hf' : ∀ r', ((b r' : holForms S →ₗ[ℂ] ℂ) f).re = (Pi.single r (1 : ℝ) : Fin n → ℝ) r' :=
    fun r' => congrFun hf r'
  have := key t f
  simp only [hf'] at this
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [hr'])
    (by simp)] at this
  simp only [Pi.single_eq_same, mul_one] at this
  rw [Matrix.mul_apply]
  simp only [transpose_apply, Matrix.one_apply]
  by_cases hrt : r = t
  · subst hrt; rw [if_pos rfl, ← this]; simp
  · rw [if_neg hrt, ← this]; simp [Ne.symm hrt]

end Intersection

/-! ### The restated T6 inputs -/

section Restated

variable (S) [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- **L2′**: the intersection matrix of every ℤ-basis of `Λ` is integral (jacobian-variety's `Bf_mem`). -/
def LoopIntersectionIntegral : Prop :=
  ∀ b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S),
    ∃ E : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ,
      E.map ((↑) : ℤ → ℝ) = intersectionMatrix b

/-- **L3′**: the integral intersection matrix is unimodular (Poincaré duality over ℤ). -/
def LoopIntersectionUnimodular : Prop :=
  ∀ (b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S))
    (E : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ),
    E.map ((↑) : ℤ → ℝ) = intersectionMatrix b → IsUnit E.det

variable {S}

/-- **The restated reduction**: `L2′ ∧ L3′ → L2 ∧ L3` (under the Hodge input). -/
theorem loopArea_of_intersection (hH : HodgeDecompositionExistsSmooth S)
    (h2 : LoopIntersectionIntegral S) (h3 : LoopIntersectionUnimodular S) :
    LoopAreaIntegral S ∧ LoopAreaUnimodular S := by
  have hcast : ∀ (A B : Matrix (Fin (2 * genus S)) (Fin (2 * genus S)) ℤ),
      (A * B).map ((↑) : ℤ → ℝ) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  refine ⟨loopAreaIntegral_of_integral hH fun b => ?_, fun b K hKa hK => ?_⟩
  · obtain ⟨P⟩ := exists_smoothChartPartition S
    obtain ⟨E, hE⟩ := h2 b
    have hdet := h3 b E hE
    obtain ⟨-, hR⟩ := isRealAreaMatrix_cupMatrix hH b P
    have h1 := areaMatrix_mul_intersection b rfl hR
    set L := (Eᵀ)⁻¹
    have hL : L * Eᵀ = 1 := Matrix.nonsing_inv_mul _ (by rwa [det_transpose])
    have hLc : L.map ((↑) : ℤ → ℝ) * (intersectionMatrix b)ᵀ = 1 := by
      rw [← hE, ← Matrix.transpose_map, ← hcast, hL]
      simp
    have hcomm : (intersectionMatrix b)ᵀ * cupMatrix b P.toChartPartition = 1 :=
      mul_eq_one_comm.1 h1
    refine ⟨P, L, ?_⟩
    calc L.map ((↑) : ℤ → ℝ)
        = L.map (↑) * ((intersectionMatrix b)ᵀ * cupMatrix b P.toChartPartition) := by
          rw [hcomm, Matrix.mul_one]
      _ = cupMatrix b P.toChartPartition := by rw [← Matrix.mul_assoc, hLc, Matrix.one_mul]
  · obtain ⟨E, hE⟩ := h2 b
    have hdet := h3 b E hE
    have hR : IsRealAreaMatrix (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) (K.map ((↑) : ℤ → ℝ)) := by
      have hm : (K.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = K.map (Int.castRingHom ℂ) := by
        ext; simp
      exact ⟨fun Q f g => by rw [hm]; exact hK.1 Q f g, fun f g => by rw [hm]; exact hK.2 f g⟩
    have h1 := areaMatrix_mul_intersection b rfl hR
    rw [← hE, ← Matrix.transpose_map, ← hcast] at h1
    have h2'' : (K * Eᵀ).map ((↑) : ℤ → ℝ) = (1 : Matrix (Fin (2 * genus S))
        (Fin (2 * genus S)) ℤ).map (↑) := by
      rw [h1]; ext i j; simp [Matrix.one_apply]
    have h2' : K * Eᵀ = 1 := Matrix.map_injective Int.cast_injective h2''
    have := congrArg Matrix.det h2'
    rw [det_mul, det_one] at this
    exact isUnit_iff_exists_inv.2 ⟨_, this⟩

/-- **Non-degeneracy of `E`** (jacobian-variety's `eq_zero_of_Bf`): `det E ≠ 0`. -/
theorem intersectionMatrix_det_ne_zero (hH : HodgeDecompositionExistsSmooth S)
    (b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S)) : (intersectionMatrix b).det ≠ 0 := by
  obtain ⟨P⟩ := exists_smoothChartPartition S
  have h1 := areaMatrix_mul_intersection b rfl (isRealAreaMatrix_cupMatrix hH b P).2
  have := congrArg Matrix.det h1
  rw [det_mul, det_one, det_transpose] at this
  exact right_ne_zero_of_mul_eq_one this

/-- **T6, restated**: `card κ = genus`, L1, the Hodge input, L2′, L3′ and L6 give a symplectic marking. -/
theorem exists_symplecticMarking_of_intersection {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : Fintype.card κ = genus S) (h1 : LoopLatticeRank S) (hH : HodgeDecompositionExistsSmooth S)
    (h2 : LoopIntersectionIntegral S) (h3 : LoopIntersectionUnimodular S)
    (h6 : PrimitiveEmbeddable S) : ∃ m : SymplecticMarking S κ, GenusEqMarkingCard S m := by
  obtain ⟨hA, hU⟩ := loopArea_of_intersection hH h2 h3
  exact exists_symplecticMarking hκ h1 hA hU h6

end Restated

end ArithCoh.Theta
