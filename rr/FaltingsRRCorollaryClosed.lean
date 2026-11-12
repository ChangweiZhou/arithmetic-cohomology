import FaltingsRRCorollaryFrame
import FaltingsLambdaBridgeBase
import FaltingsTheorem2ONB
import FaltingsArakelovPrincipalGreen
import FaltingsCanonicalCartierRiemannRoch
import FaltingsLambdaT1iiFinal
import FaltingsArakelovAdmissibleOmegaFinal
import FaltingsArithmeticBaseChange

/-! # The Corollary to Theorem 3 (Faltings 1984, p. 407), closed for every number field

The R08 chain `faltingsRRCorollary_of_R08_xSigmaReal_map` (rr/FaltingsR08RealLevel.lean) reduces the
Corollary to the level inputs `FaltingsR08XSigmaRealMapLevel` (analytic divisor, orthonormal basis,
`frame`, the corrected frame-Jacobian identity `hmap` with `κ`, `section_divisor`) and the Theorem-2
lower bound `hlow`. Here every level input is CONSTRUCTED from the GAGA citation and proved.

## The frame (built from GAGA)
For `L = O(nD)` with `h¹(X_K, L) = 0` and a place `w`:
* `frcGaga Γb D' w` — the GAGA comparison `H⁰(X_w, L_w) ≃ L(E_w)`, `E_w = D' ⊗_w ℂ`
  (`Γb : FrcGagaCitation`, i.e. `FaltingsGagaCanonicalBase` at every place);
* `frcGagaBasis` — the GAGA image of the `K`-basis of `H⁰(X_K, L)` used by the Haar density;
* `frcONB` — an `L²(μ_w)`-orthonormal basis of `L(E_w)` whose transition matrix to `frcGagaBasis`
  is REAL when the Gram matrix of `frcGagaBasis` is real (`frc_exists_orthonormal_basis`, LDL);
* `frcP` — the frame matrix `exp(−D'_w) · (frcONB).toMatrix (frcGagaBasis)`;
* the frame `frcFrame frcP : H⁰ ⊗ ℝ = (K ⊗ ℝ)^rk → Π_{w real} ℝ^rk × Π_{w complex} ℂ^rk`
  (rr/FaltingsRRCorollaryFrame.lean), real parts at real places.

## Proved
* **`frc_greenNorm_volumeElement`**, **`frc_density_factor`**: the Haar density factor at `w` is
  `‖det P_w‖ · √scale_w` (λ-metric bridge `actualRRGreenLambdaNorm_gaga_scalar_base` + GAGA
  transport of the volume element, `frc_gaga_norm_detLineVector`).
* **`frc_hmap_actual`**: the corrected `hmap` for the actual frame, `κ = 2^{r₂}` (the trace
  normalisation `2^{r₂ rk}` of the reference Haar measure), via `frc_hmap`.
* **`frc_section_divisor`**: `section_divisor` for the actual frame (R06 through GAGA, Green
  normalisation `∫ log G(y, ·) dμ = 0`).
* `frcLevel` (all level fields), `frcNu0` (a `ν0`), `frcNu` (Theorem-1 systems normalised by `ν0`).
* **`faltingsRRCorollary_closed_of_lowerBound`** (any `A`), **`faltingsRRCorollary_closed`**
  (`A = μ_Ar`: `μ_w(X_w) = 1` proved, `hlow` from the Theorem-2 inputs), and
  **`faltingsTheorem5a_closed`** (Theorem 5(a) with no Corollary input).

## Named classical inputs (exactly these)
* `Γb : FrcGagaCitation` — the GAGA citation `FaltingsGagaCanonicalBase` (follow-up 41);
* `FaltingsGagaSectionDictionary Γb` — R06 + GAGA: `s ∈ H⁰(X, O(D'))` is `f · 1_{D'}` with
  `div f + D' ≥ 0`, and GAGA sends `s ⊗_w 1` to the meromorphic function `f` (`log|·| = log|f|_w`
  a.e., `log |f|_w ∈ L¹`);
* `FaltingsGagaRealGram Γb` — at a real place the `L²` Gram matrix of `K`-rational sections is real
  (`F_∞`-invariance of `μ_w`, `G_w`; the project has no complex conjugation on `X_w`, so this is
  stated directly; vacuous for totally complex `K`, where the result is closed without it);
* at `μ_Ar`: `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`
  (Theorem 2's lower bound, `xSigma_nu_lower_all`); for general `A` the lower bound `hlowSys`.
Standing structural assumptions: `hg` (genus `≥ 1` at every place: Theorem-1 systems, `μ_Ar`) and
the instance `ConnectedSpace X_w(ℂ)` (follows from `hGI` and nonemptiness).
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Module NumberField
open ArithCoh.Theta.LambdaLine ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped BigOperators TensorProduct

namespace ArithCoh.Faltings.R08

/-! ### Generic: the λ-norm of a volume element read through GAGA -/

section GagaVolume

theorem frc_volAbs_basis_change {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (b u : Basis (Fin n) ℂ V) : volAbs ⇑u = volAbs ⇑b * ‖b.det u‖ := by
  have hn : n = finrank ℂ V := basisLength_eq_finrank b
  subst hn
  exact volAbs_eq_basis b u

theorem frc_volAbs_reindex {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n m : ℕ} (b : Basis (Fin n) ℂ V) (h : n = m) :
    volAbs ⇑(b.reindex (finCongr h)) = volAbs ⇑b := by
  subst h
  simp

variable {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData X AL AΩ} {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
  [AddCommGroup H1] [Module ℂ H1]

/-- **The λ-norm of a volume element through GAGA** (`Ω(E) = 0`): for bases `t0`, `t1` of
`H⁰`, `H¹`, `N(∧t0 ⊗ (∧t1)^∨) = |det (e0 ∘ t0)| · scalar(N)` (the `H¹` factor is `1`). -/
theorem frc_gaga_norm_detLineVector (c : d.GagaAt E H0 H1) {N : CohomologyLine H0 H1 → ℝ}
    (hN : ∀ (z : ℂ) x, N (z • x) = ‖z‖ * N x) (hΩ : finrank ℂ (d.Ω E) = 0)
    (t0 : Basis (Fin (finrank ℂ H0)) ℂ H0) (t1 : Basis (Fin (finrank ℂ H1)) ℂ H1) :
    N (detLineVector t0 t1) = volAbs ⇑(t0.map c.e0) * c.scalar N := by
  have hchi : detLineVector t0 t1 = c.chi.symm (c.chi (detLineVector t0 t1)) :=
    (c.chi.symm_apply_apply _).symm
  rw [hchi, c.norm_eq hN]
  congr 1
  have h0 : finrank ℂ H0 = finrank ℂ (d.L E) := c.e0.finrank_eq
  have h1 : finrank ℂ H1 = finrank ℂ (Module.Dual ℂ (d.Ω E)) := c.e1.finrank_eq
  have hD0 : finrank ℂ (Module.Dual ℂ (d.Ω E)) = 0 := by rw [d.dualRank E, hΩ]
  -- the H⁰ factor
  have hA : topExteriorTransport c.e0 (detVector t0) =
      detVector ((t0.map c.e0).reindex (finCongr h0)) := by
    have := topExteriorTransport_topDetVector c.e0 t0
    rw [topDetVector_finrank] at this
    rw [this, ← topDetVector_reindex_finCongr (t0.map c.e0) h0, topDetVector_finrank]
  -- the H¹ factor
  set β : Basis (Fin (finrank ℂ (Module.Dual ℂ (d.Ω E)))) ℂ (Module.Dual ℂ (d.Ω E)) := d.refDual E
  have hB : (topExteriorTransport c.e1).symm (detVector β) =
      detVector ((β.map c.e1.symm).reindex (finCongr h1.symm)) := by
    rw [LinearEquiv.symm_apply_eq]
    have := topExteriorTransport_topDetVector c.e1 ((β.map c.e1.symm).reindex (finCongr h1.symm))
    rw [topDetVector_finrank] at this
    have hb : ((β.map c.e1.symm).reindex (finCongr h1.symm)).map c.e1 =
        β.reindex (finCongr h1.symm) := by
      ext i
      simp
    rw [this, hb, topDetVector_reindex_finCongr, topDetVector_finrank]
  haveI : IsEmpty (Fin (finrank ℂ H1)) := by rw [h1, hD0]; exact Fin.isEmpty'
  have hdet1 : t1.det ((β.map c.e1.symm).reindex (finCongr h1.symm)) = 1 := by
    rw [Basis.det_apply, Matrix.det_isEmpty]
  change ‖d.anCoord E (TensorProduct.congr (topExteriorTransport c.e0)
    (topExteriorTransport c.e1).symm.dualMap (detVector t0 ⊗ₜ (detCoordinate t1).toLinearMap))‖ = _
  rw [TensorProduct.congr_tmul, hA, InsertionData.anCoord, detLineCoordinate_apply_tmul,
    LinearEquiv.dualMap_apply, LinearEquiv.coe_coe, hB, detCoordinate_apply_detVector,
    detCoordinate_apply_detVector, hdet1, mul_one, ← volAbs_self, frc_volAbs_reindex]

theorem frc_refGen_ne_zero (d : InsertionData X AL AΩ) (E : X →₀ ℤ) : d.refGen E ≠ 0 := by
  intro h
  have h2 := congrArg (d.anCoord E) h
  rw [InsertionData.anCoord, InsertionData.refGen, detLineCoordinate_detLineVector,
    LinearEquiv.map_zero] at h2
  exact one_ne_zero h2

theorem frc_gaga_scalar_pos (c : d.GagaAt E H0 H1) {N : CohomologyLine H0 H1 → ℝ}
    (hN : ∀ x, x ≠ 0 → 0 < N x) : 0 < c.scalar N :=
  hN _ ((LinearEquiv.map_ne_zero_iff _).mpr (frc_refGen_ne_zero d E))

end GagaVolume

/-! ### Generic: an orthonormal basis with real transition matrix when the Gram matrix is real -/

section Orthonormal
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix
variable {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem frc_inner_sum (T : V →ₗ[ℂ] H) {r : ℕ} (u : Fin r → V) (a b : Fin r → ℂ) :
    ⟪T (∑ k, a k • u k), T (∑ l, b l • u l)⟫_ℂ =
      ∑ k, ∑ l, conj (a k) * b l * ⟪T (u k), T (u l)⟫_ℂ := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **An `L²`-orthonormal basis from a basis `u`, with real transition matrix when the Gram
matrix of `u` is real.** -/
theorem frc_exists_orthonormal_basis (T : V →ₗ[ℂ] H) (hT : Function.Injective T) {r : ℕ}
    (u : Basis (Fin r) ℂ V) :
    ∃ b : Basis (Fin r) ℂ V,
      (∀ i j, ⟪T (b i), T (b j)⟫_ℂ = if i = j then (1 : ℂ) else 0) ∧
      ((∀ k l, (⟪T (u k), T (u l)⟫_ℂ).im = 0) → ∀ i j, (b.toMatrix u i j).im = 0) := by
  classical
  have hli : LinearIndependent ℂ (T ∘ u) :=
    u.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hT)
  have hG : (Matrix.gram ℂ (T ∘ u)).PosDef := Matrix.posDef_gram_of_linearIndependent hli
  -- from a matrix `M` with `det M ≠ 0` and orthonormal rows, the basis `b_i = Σ_k M_ik u_k`
  have key : ∀ M : Matrix (Fin r) (Fin r) ℂ, M.det ≠ 0 →
      (∀ i j, ⟪T (∑ k, M i k • u k), T (∑ l, M j l • u l)⟫_ℂ = if i = j then (1 : ℂ) else 0) →
      ∃ b : Basis (Fin r) ℂ V, (∀ i j, ⟪T (b i), T (b j)⟫_ℂ = if i = j then (1 : ℂ) else 0) ∧
        b.toMatrix u * M.transpose = 1 := by
    intro M hM hon
    have hU : IsUnit M.transpose.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM
    let b := u.map (Matrix.toLinearEquiv u M.transpose hU)
    have hb : ∀ i, b i = ∑ k, M i k • u k := fun i => by
      simp only [b, Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self,
        Matrix.transpose_apply]
    refine ⟨b, fun i j => by rw [hb, hb]; exact hon i j, ?_⟩
    have hub : u.toMatrix b = M.transpose := by
      ext k i
      rw [Basis.toMatrix_apply, hb, map_sum]
      simp [Finsupp.single_apply, Matrix.transpose_apply]
    rw [← hub, Basis.toMatrix_mul_toMatrix_flip]
  by_cases hreal : ∀ k l, (⟪T (u k), T (u l)⟫_ℂ).im = 0
  · -- the Gram matrix is real: orthonormalize over `ℝ`
    set GR : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k l => (⟪T (u k), T (u l)⟫_ℂ).re with hGR
    have hGRc : ∀ k l, ((GR k l : ℝ) : ℂ) = ⟪T (u k), T (u l)⟫_ℂ := fun k l =>
      Complex.ext (by simp [GR]) (by simp [GR, hreal k l])
    have hGRpd : GR.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
      · ext k l
        simp only [Matrix.conjTranspose_apply, star_trivial, GR, Matrix.of_apply]
        rw [← inner_conj_symm, Complex.conj_re]
      · have hxc : (fun i => ((x i : ℝ) : ℂ)) ≠ 0 := by
          intro h0
          apply hx
          funext i
          have := congrFun h0 i
          simpa using this
        have hpos := hG.dotProduct_mulVec_pos hxc
        have heq : star (fun i => ((x i : ℝ) : ℂ)) ⬝ᵥ
            (Matrix.gram ℂ (T ∘ u) *ᵥ fun i => ((x i : ℝ) : ℂ)) =
            ((star x ⬝ᵥ (GR *ᵥ x) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
            Complex.star_def, Complex.conj_ofReal, Matrix.gram, Matrix.of_apply,
            Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_mul, ← hGRc]
        rw [heq] at hpos
        exact_mod_cast hpos
    obtain ⟨N, hN⟩ := frc_exists_orthonormalizer hGRpd
    have hNdet : N.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hN
      rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    set M : Matrix (Fin r) (Fin r) ℂ := N.map Complex.ofRealHom with hMdef
    have hMdet : M.det = Complex.ofRealHom N.det := by
      rw [hMdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    obtain ⟨b, hon, hbM⟩ := key M (by rw [hMdet]; exact (map_ne_zero _).mpr hNdet) fun i j => by
      rw [frc_inner_sum]
      have h1 := congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => Complex.ofRealHom (A i j)) hN
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply,
        map_sum, map_mul] at h1
      rw [apply_ite Complex.ofRealHom, map_one, map_zero] at h1
      rw [← h1]
      simp only [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← hGRc k l]
      simp only [hMdef, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
      ring
    refine ⟨b, hon, fun _ i j => ?_⟩
    -- `b.toMatrix u = (Mᵀ)⁻¹` is real
    have hNT : N.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hNdet
    set Y : Matrix (Fin r) (Fin r) ℝ := N.transpose⁻¹
    have hY : Y * N.transpose = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNT)
    have hYc : Y.map Complex.ofRealHom * M.transpose = 1 := by
      have : M.transpose = N.transpose.map Complex.ofRealHom := by
        rw [hMdef, Matrix.transpose_map]
      rw [this, ← Matrix.map_mul, hY, Matrix.map_one _ (map_zero _) (map_one _)]
    have hbu : b.toMatrix u = Y.map Complex.ofRealHom := by
      have h1 : b.toMatrix u = M.transpose⁻¹ := (Matrix.inv_eq_left_inv hbM).symm
      have h2 : Y.map Complex.ofRealHom = M.transpose⁻¹ := (Matrix.inv_eq_left_inv hYc).symm
      rw [h1, h2]
    rw [hbu, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]
  · -- complex Gram matrix
    obtain ⟨N, hN⟩ := frc_exists_orthonormalizer hG
    have hNdet : N.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hN
      rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    set M : Matrix (Fin r) (Fin r) ℂ := N.map (starRingEnd ℂ) with hMdef
    have hMdet : M.det = starRingEnd ℂ N.det := by
      rw [hMdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    obtain ⟨b, hon, -⟩ := key M (by rw [hMdet]; exact (map_ne_zero _).mpr hNdet) fun i j => by
      rw [frc_inner_sum]
      have h1 := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A i j) hN
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.gram, Matrix.of_apply, Function.comp_apply] at h1
      rw [← h1]
      simp only [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [hMdef, Matrix.map_apply, RCLike.star_def, Complex.conj_conj]
      ring
    exact ⟨b, hon, fun h => absurd h hreal⟩

end Orthonormal

/-! ### Generic: the scale of a volume datum given by its volume -/

theorem frc_scale_eq {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {G : Y → Y → ℝ} (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : ArithCoh.Faltings.Theorem2.FaltingsT2VolumeData μ G r) {a : ℝ} (ha : 0 ≤ a)
    (hv : S.vol = ENNReal.ofReal a • volume) : S.scale = a := by
  have h := S.vol_eq
  rw [hv] at h
  have h' := congrArg (fun m : Measure (EuclideanSpace ℂ (Fin r)) => m (closedBall 0 1)) h
  simp only [Measure.smul_apply, smul_eq_mul] at h'
  have hpos : volume (closedBall (0 : EuclideanSpace ℂ (Fin r)) 1) ≠ 0 :=
    (measure_closedBall_pos volume 0 one_pos).ne'
  have htop : volume (closedBall (0 : EuclideanSpace ℂ (Fin r)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have h2 := (ENNReal.mul_left_inj hpos htop).mp h'
  exact ((ENNReal.ofReal_eq_ofReal_iff ha (S.scale_pos hG).le).mp h2).symm

/-! ## The actual objects -/

open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary ArithCoh.Faltings.Noether

local macro "frcCoord%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "frcDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

section PointSection
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The image of `x ∈ K ⊗ H⁰(X, L)` in `H⁰(X_σ, L_σ)` under the base change `arithmeticPointH0`
(the map through which the Haar density of `H⁰ ⊗ ℝ` is defined). -/
def frcPointSection (σ : K →+* ℂ) (L : C.X.Modules) (hL : LocallyRankOne L)
    (x : K ⊗[𝓞 K] HR (baseHom C.f) L 0) : pointH C σ (complexLine C σ L) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  arithmeticPointH0 C σ L hL (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
    (HR (baseHom C.f) L 0) ((1 : ℂ) ⊗ₜ[K] x))

theorem frc_pointBasis_apply (σ : K →+* ℂ) (L : C.X.Modules) (hL : LocallyRankOne L)
    (i : Fin (originalHRRank C L 0)) :
    (frcDensity% originalHRPointBasis) C L hL σ 0 i =
      frcPointSection C σ L hL ((frcCoord% originalHRBasis) C L hL 0 i) := by
  rw [frcDensity% originalHRPointBasis.eq_1]
  simp only [Basis.map_apply, Basis.baseChange_apply, LinearEquiv.trans_apply]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem frcPointSection_sum (σ : K →+* ℂ) (L : C.X.Modules) (hL : LocallyRankOne L) {r : ℕ}
    (c : Fin r → K) (x : Fin r → K ⊗[𝓞 K] HR (baseHom C.f) L 0) :
    frcPointSection C σ L hL (∑ j, c j • x j) = ∑ j, σ (c j) • frcPointSection C σ L hL (x j) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold frcPointSection
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
    show (algebraMap K ℂ) (c j) = σ (c j) • (1 : ℂ) by rw [smul_eq_mul, mul_one]; rfl,
    ← TensorProduct.smul_tmul', LinearEquiv.map_smul, LinearEquiv.map_smul]

/-- The lattice points: `x = (mixedEmbedding (coordinates of 1 ⊗ s))` for `s ∈ H⁰(X, L)`. -/
theorem frc_mixedMap_apply (L : C.X.Modules) (hL : LocallyRankOne L)
    (s : HR (baseHom C.f) L 0) (j : Fin (originalHRRank C L 0)) :
    (frcCoord% originalHRMixedMap) C L hL 0 s j =
      mixedEmbedding K (((frcCoord% originalHRBasis) C L hL 0).repr ((1 : K) ⊗ₜ[𝓞 K] s) j) := by
  rw [frcCoord% originalHRMixedMap.eq_1]
  rfl

end PointSection

section Closed
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance frcClosedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance frcClosedMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance frcClosedAreaFinite (w : InfinitePlace K) :
    IsFiniteMeasure (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    _ (P w) (A w)

local notation "dGw" w => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (P w) (A w)
  (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w)
    hSmooth hGI)

variable [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

/-- **The GAGA citation** at every infinite place (`FaltingsGagaCanonicalBase`, follow-up 41: GAGA
for the fold's line bundles as an isomorphism of δ-functors compatible with Serre duality, with the
canonical analytification of the fibres of the base carriers), for the Theorem-1 data of `X_w` with
the Green function of `μ_w`. -/
abbrev FrcGagaCitation : Type _ :=
  ∀ w : InfinitePlace K,
    letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
    FaltingsGagaCanonicalBase C₀ w.embedding hSmooth (P w) (A w)
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) hregular hdim (dGw w)

variable {C hregular hdim hSmooth P A hGI}

/-- The GAGA comparison at the line `O(D')` at the place `w`. -/
def frcGaga (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI) (D' : RR.Divisor C₀)
    (w : InfinitePlace K) :=
  (Γb w).toGaga.gaga (complexLine C₀ w.embedding (RR.divisorSheaf C₀ hregular hdim D'))
    (actualRRDivisorAtPlace C₀ hregular hdim w.embedding D') (foldLine_divisor D')

/-- The GAGA image of the `K`-basis of `H⁰(X_K, O(D'))`: a basis of `L(D' ⊗_w ℂ)`. -/
def frcGagaBasis (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI) (D' : RR.Divisor C₀)
    (w : InfinitePlace K) :
    Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim D') 0)) ℂ
      ((dGw w).L (actualRRDivisorAtPlace C₀ hregular hdim w.embedding D')) :=
  ((frcDensity% originalHRPointBasis) C₀ (RR.divisorSheaf C₀ hregular hdim D')
    (RR.divisorSheaf_locallyRankOne C₀ hregular hdim D') w.embedding 0).map
    (frcGaga Γb D' w).e0

local notation "hCon" w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth hGI
local notation "LD" D' => RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim D'
local notation "hLD" D' => RR.divisorSheaf_locallyRankOne C.toProjectiveFlatRelativeCurve hregular
  hdim D'
local notation "EAt" D' "," w => actualRRDivisorAtPlace C.toProjectiveFlatRelativeCurve hregular hdim
  (InfinitePlace.embedding w) D'

variable (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI)

include Γb in
/-- `dim Ω(D' ⊗_w ℂ) = h¹(X_K, O(D'))` (GAGA + Serre duality). -/
theorem frc_finrank_omega (D' : RR.Divisor C₀) (w : InfinitePlace K) :
    finrank ℂ ((dGw w).Ω (EAt D', w)) = originalHRRank C₀ (LD D') 1 := by
  rw [← (dGw w).dualRank, ← (frcGaga Γb D' w).e1.finrank_eq]
  exact (finrank_eq_card_basis
    ((frcDensity% originalHRPointBasis) C₀ (LD D') (hLD D') w.embedding 1)).trans
    (Fintype.card_fin _)

open scoped InnerProductSpace ComplexConjugate in
/-- The `L²` inner products of unitary values. -/
theorem frc_L2_inner (D' : RR.Divisor C₀) (w : InfinitePlace K) (f g : (dGw w).L (EAt D', w)) :
    ⟪xSigmaL2Map C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) f,
      xSigmaL2Map C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) g⟫_ℂ =
      ∫ q, conj (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) f.val q) *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) g.val q
        ∂(faltingsRRCorMeasure C hSmooth P A w) := by
  rw [xSigmaL2Map_apply, xSigmaL2Map_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(xSigmaUnitary_memLp C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) f 2).coeFn_toLp,
    (xSigmaUnitary_memLp C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w) g 2).coeFn_toLp]
    with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply']

open scoped InnerProductSpace ComplexConjugate in
/-- **An `L²(μ_w)`-orthonormal basis of `Γ(X_w, O(D'))`** whose transition matrix to the GAGA
image of the `K`-basis is real when that image has a real Gram matrix. -/
theorem frc_exists_onb (D' : RR.Divisor C₀) (w : InfinitePlace K) :
    ∃ b : Basis (Fin (originalHRRank C₀ (LD D') 0)) ℂ ((dGw w).L (EAt D', w)),
      FaltingsT2Orthonormal (faltingsRRCorMeasure C hSmooth P A w)
          (fun j => xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
            (b j).val) ∧
        ((∀ k l, (∫ q, conj (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
            (frcGagaBasis Γb D' w k).val q) *
            xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
              (frcGagaBasis Γb D' w l).val q ∂(faltingsRRCorMeasure C hSmooth P A w)).im = 0) →
          ∀ i j, (b.toMatrix (frcGagaBasis Γb D' w) i j).im = 0) := by
  obtain ⟨b, hon, hre⟩ := frc_exists_orthonormal_basis
    (xSigmaL2Map C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w))
    (xSigmaL2Map_injective C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w))
    (frcGagaBasis Γb D' w)
  refine ⟨b, fun i j => ?_, fun h => hre fun k l => ?_⟩
  · have := hon i j
    rw [frc_L2_inner (hGI := hGI)] at this
    exact this
  · rw [frc_L2_inner (hGI := hGI)]; exact h k l

/-- The orthonormal basis of `frc_exists_onb`. -/
def frcONB (D' : RR.Divisor C₀) (w : InfinitePlace K) :
    Basis (Fin (originalHRRank C₀ (LD D') 0)) ℂ ((dGw w).L (EAt D', w)) :=
  (frc_exists_onb Γb D' w).choose

variable
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

/-- The normalisation of the Theorem-1 system at `O`: the GAGA scalar of `ν0` (`h0` of the bridge). -/
def frcNu0Scalar (w : InfinitePlace K) : ℝ :=
  ((Γb w).toGaga.gaga (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0
    FoldLine.unit).scalar (ν0 w)

include hν0Pos in
theorem frcNu0Scalar_pos (w : InfinitePlace K) : 0 < frcNu0Scalar Γb ν0 w := by
  exact frc_gaga_scalar_pos _ (hν0Pos w)

/-- **The λ-norm of the Haar volume element at `w`, through GAGA** (`h¹(X_K, O(D')) = 0`):
`ν_w(ε_w) = |det_{L(E)} (GAGA image of the K-basis)| · exp(−D'_w χ) · ν(D' ⊗_w ℂ)`. -/
theorem frc_greenNorm_volumeElement (D' : RR.Divisor C₀) (w : InfinitePlace K)
    {νs : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ} (hνs : (dGw w).IsSystem νs)
    (h0 : frcNu0Scalar Γb ν0 w = νs 0) (h1 : originalHRRank C₀ (LD D') 1 = 0) :
    actualRRGreenLambdaNorm C₀ hregular hdim hSmooth P A (fun w => hCon w) ν0 hν0Hom hν0Pos D' w
        ((frcDensity% originalPointVolumeElement) C₀ (LD D') (hLD D') w.embedding) =
      volAbs ⇑(frcGagaBasis Γb D' w) *
        (Real.exp (-D'.2 w * actualRRGeometricEuler C₀ hregular hdim D') * νs (EAt D', w)) := by
  have hΩ : finrank ℂ ((dGw w).Ω (EAt D', w)) = 0 := by
    rw [frc_finrank_omega Γb D' w, h1]
  rw [frcDensity% originalPointVolumeElement.eq_1]
  rw [frc_gaga_norm_detLineVector (frcGaga Γb D' w)
    (actualRRGreenLambdaNorm_smul C₀ hregular hdim hSmooth P A (fun w => hCon w) ν0 hν0Hom
      hν0Pos D' w) hΩ]
  congr 1
  · rw [frcDensity% originalHRPointTopBasis.eq_1]
    have : ((((frcDensity% originalHRPointBasis) C₀ (LD D') (hLD D') w.embedding 0).reindex
        (finCongr (by simpa using (Module.finrank_eq_card_basis
          ((frcDensity% originalHRPointBasis) C₀ (LD D') (hLD D') w.embedding 0)).symm))).map
        (frcGaga Γb D' w).e0) =
        (frcGagaBasis Γb D' w).reindex (finCongr (by simpa using (Module.finrank_eq_card_basis
          ((frcDensity% originalHRPointBasis) C₀ (LD D') (hLD D') w.embedding 0)).symm)) := by
      ext i
      simp [frcGagaBasis]
    rw [this, frc_volAbs_reindex]
  · exact actualRRGreenLambdaNorm_gaga_scalar_base C₀ hregular hdim hSmooth P A (fun w => hCon w)
      ν0 hν0Hom hν0Pos w D' (Γb w) hνs h0

/-- **The frame matrix at `w`**: `exp(−D'_w)` times the coordinates, in the orthonormal basis
`frcONB`, of the GAGA image of the `K`-basis of `H⁰(X_K, O(D'))`. -/
def frcP (D' : RR.Divisor C₀) (w : InfinitePlace K) :
    Matrix (Fin (originalHRRank C₀ (LD D') 0)) (Fin (originalHRRank C₀ (LD D') 0)) ℂ :=
  ((Real.exp (-D'.2 w) : ℝ) : ℂ) • (frcONB Γb D' w).toMatrix (frcGagaBasis Γb D' w)

theorem frcP_det (D' : RR.Divisor C₀) (w : InfinitePlace K) :
    ‖(frcP Γb D' w).det‖ = Real.exp (-D'.2 w) ^ originalHRRank C₀ (LD D') 0 *
      ‖(frcONB Γb D' w).det (frcGagaBasis Γb D' w)‖ := by
  rw [frcP, Matrix.det_smul, Fintype.card_fin, ← Basis.det_apply, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem frcP_det_ne_zero (D' : RR.Divisor C₀) (w : InfinitePlace K) : (frcP Γb D' w).det ≠ 0 := by
  intro h0
  have h := frcP_det Γb D' w
  rw [h0, norm_zero] at h
  have hu := ((frcONB Γb D' w).isUnit_det (frcGagaBasis Γb D' w)).ne_zero
  have : (0 : ℝ) < Real.exp (-D'.2 w) ^ originalHRRank C₀ (LD D') 0 *
      ‖(frcONB Γb D' w).det (frcGagaBasis Γb D' w)‖ :=
    mul_pos (pow_pos (Real.exp_pos _) _) (norm_pos_iff.mpr hu)
  linarith

/-- The Theorem-1 volume data of `O(D')` at `w` in the basis `frcONB`. -/
def frcData (D' : RR.Divisor C₀) (h1 : originalHRRank C₀ (LD D') 1 = 0) (w : InfinitePlace K)
    {νs : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ} (hνs : (dGw w).IsSystem νs) :=
  xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w) (hCon w) νs hνs (EAt D', w)
    ((frc_finrank_omega Γb D' w).trans h1) (frcONB Γb D' w)
    (fun j => xSigmaUnitary_memLp C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
      (frcONB Γb D' w j) 2)
    (frc_exists_onb Γb D' w).choose_spec.1

/-- **The Haar density factor at `w`** = `‖det P_w‖ · √scale_w`. -/
theorem frc_density_factor (D' : RR.Divisor C₀) (w : InfinitePlace K)
    {νs : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ} (hνs : (dGw w).IsSystem νs)
    (h0 : frcNu0Scalar Γb ν0 w = νs 0) (h1 : originalHRRank C₀ (LD D') 1 = 0) :
    actualRRGreenLambdaNorm C₀ hregular hdim hSmooth P A (fun w => hCon w) ν0 hν0Hom hν0Pos D' w
        ((frcDensity% originalPointVolumeElement) C₀ (LD D') (hLD D') w.embedding) =
      ‖(frcP Γb D' w).det‖ * Real.sqrt (frcData Γb D' h1 w hνs).scale := by
  have hs : (frcData Γb D' h1 w hνs).scale = (νs (EAt D', w) * volAbs ⇑(frcONB Γb D' w)) ^ 2 :=
    frc_scale_eq (fun x y hxy => xSigmaGr_pos C₀ w.embedding hSmooth (P w) (A w) (hCon w) x y hxy.symm)
      _ (sq_nonneg _) rfl
  have hνpos := hνs.pos (EAt D', w)
  rw [frc_greenNorm_volumeElement Γb ν0 hν0Hom hν0Pos D' w hνs h0 h1, hs,
    Real.sqrt_sq (mul_nonneg hνpos.le (volAbs_nonneg _)), frcP_det,
    frc_volAbs_basis_change (frcONB Γb D' w) (frcGagaBasis Γb D' w)]
  have hχ : actualRRGeometricEuler C₀ hregular hdim D' = (originalHRRank C₀ (LD D') 0 : ℝ) := by
    show (originalHRRank C₀ (LD D') 0 : ℝ) - originalHRRank C₀ (LD D') 1 = _
    rw [h1, Nat.cast_zero, sub_zero]
  rw [hχ, show -D'.2 w * (originalHRRank C₀ (LD D') 0 : ℝ) =
    (originalHRRank C₀ (LD D') 0 : ℕ) * (-D'.2 w) by ring, Real.exp_nat_mul]
  ring

open scoped Classical in
/-- **The corrected `hmap` for the actual frame** (`κ = 2^{r₂}`): the frame
`H⁰(X, O(nD)) ⊗ ℝ → Π_{w real} ℝ^rk × Π_{w complex} ℂ^rk`, `x ↦ (exp(−nD_w) · coordinates in the
orthonormal basis frcONB of the GAGA image of x)_w`, pushes the actual Haar measure (density from
the Green fold norm) to `(2^{r₂})^rk · (Π_{w real} vol_{ℝ,w} × Π_{w complex} vol_w)` for the
Theorem-1 volumes. Hypotheses: `h¹(X_K, O(nD)) = 0`, `rk > 0`, the Theorem-1 systems `νs w`
normalised by `ν0` (`h0`), and real frame matrices at real places (`hPreal`). -/
theorem frc_hmap_actual (D : RR.Divisor C₀) (n : ℕ)
    (h1 : originalHRRank C₀ (LD (n • D)) 1 = 0) (hr : 0 < originalHRRank C₀ (LD (n • D)) 0)
    (νs : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ)
    (hνs : ∀ w, (dGw w).IsSystem (νs w)) (h0 : ∀ w, frcNu0Scalar Γb ν0 w = νs w 0)
    (hPreal : ∀ w : InfinitePlace K, w.IsReal → ∀ i j, (frcP Γb (n • D) w i j).im = 0) :
    Measure.map (frcFrame fun w => frcP Γb (n • D) w)
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
      ENNReal.ofReal (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) ^
          originalHRRank C₀ (LD (n • D)) 0) •
        frrR08RealProductMeasure (μ := faltingsRRCorMeasure C hSmooth P A)
          (G := faltingsRRCorGreen C hSmooth P A hGI) fun w => frcData Γb (n • D) h1 w (hνs w) := by
  have hH : frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n =
      ENNReal.ofReal ((frcDensity% originalPointHaarDensity) C₀ (LD (n • D)) (hLD (n • D))
        (frrR08GreenNorm C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (n • D))) •
        ENNReal.ofReal ((2 : ℝ) ^ (InfinitePlace.nrComplexPlaces K *
          originalHRRank C₀ (LD (n • D)) 0)) •
          (volume : Measure (Fin (originalHRRank C₀ (LD (n • D)) 0) →
            mixedEmbedding.mixedSpace K)) := by
    show (frcDensity% originalHRZeroHaar) C₀ (LD (n • D)) (hLD (n • D))
      (frrR08GreenNorm C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI (n • D)) = _
    rw [frcDensity% originalHRZeroHaar.eq_1, frcDensity% originalHRReferenceHaar.eq_1]
  rw [hH]
  refine frc_hmap (fun w => faltingsRRCorGreen_pos C hSmooth P A hGI w) hr _ _
    (frcP_det_ne_zero Γb (n • D)) hPreal ?_
  rw [frcDensity% originalPointHaarDensity.eq_1]
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  exact frc_density_factor Γb ν0 hν0Hom hν0Pos (n • D) w (hνs w) (h0 w) h1

theorem frcGagaBasis_apply (D' : RR.Divisor C₀) (w : InfinitePlace K)
    (k : Fin (originalHRRank C₀ (LD D') 0)) :
    frcGagaBasis Γb D' w k = (frcGaga Γb D' w).e0 (frcPointSection C₀ w.embedding (LD D') (hLD D')
      ((frcCoord% originalHRBasis) C₀ (LD D') (hLD D') 0 k)) := by
  rw [frcGagaBasis, Basis.map_apply, frcDensity% originalHRPointBasis.eq_1]
  simp only [Basis.map_apply, Basis.baseChange_apply, LinearEquiv.trans_apply]
  rfl

open scoped ComplexConjugate in
/-- **Named classical input (real places): the `L²` Gram matrix of `K`-rational sections is
real.** At a real place `w` (`σ_w = conj σ_w`), for `x, y ∈ H⁰(X_K, O(D'))`, the `L²(μ_w)` inner
product of the unitary values of the GAGA images of `x ⊗ 1`, `y ⊗ 1` is real. Classically: the
sections are `F_∞`-equivariant (`f(q̄) = conj f(q)`), and `μ_w`, the Green function and the divisor
`D' ⊗_w ℂ` are invariant under complex conjugation `F_∞` of `X_w` (true for `μ = μ_Ar`; not for an
arbitrary area density). The project has no antiholomorphic involution of `X_w`, so this is stated
directly. Vacuous for totally complex `K`. -/
def FaltingsGagaRealGram : Prop :=
  ∀ (D' : RR.Divisor C₀) (w : InfinitePlace K), w.IsReal →
    ∀ x y : K ⊗[𝓞 K] HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D') 0,
      (∫ q, conj (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
          ((frcGaga Γb D' w).e0 (frcPointSection C₀ w.embedding (LD D') (hLD D') x)).val q) *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
          ((frcGaga Γb D' w).e0 (frcPointSection C₀ w.embedding (LD D') (hLD D') y)).val q
        ∂(faltingsRRCorMeasure C hSmooth P A w)).im = 0

theorem FaltingsGagaRealGram.frcP_real (hreal : FaltingsGagaRealGram Γb) (D' : RR.Divisor C₀)
    (w : InfinitePlace K) (hw : w.IsReal) (i j : Fin (originalHRRank C₀ (LD D') 0)) :
    (frcP Γb D' w i j).im = 0 := by
  have h := (frc_exists_onb Γb D' w).choose_spec.2 (fun k l => by
    rw [frcGagaBasis_apply, frcGagaBasis_apply]
    exact hreal D' w hw _ _) i j
  have h' : ((frcONB Γb D' w).toMatrix (frcGagaBasis Γb D' w) i j).im = 0 := h
  rw [frcP, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    h', zero_mul, mul_zero, add_zero]

/-- `f ↦ ‖1‖_{O(D)} f` is linear (finite sums). -/
theorem frc_unitary_sum (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding)
    {r : ℕ} (c : Fin r → ℂ) (g : Fin r → (dGw w).L E) (y : ComplexRationalPoint C₀ w.embedding) :
    xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E (∑ k, c k • g k).val y =
      ∑ k, c k * xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E (g k).val y := by
  simp only [xSigmaUnitary, xSigmaEval, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The frame coordinates at `w`, contracted with the orthonormal basis**: for a section with
`K`-coordinates `c`, `Σ_i (frame x)_{w,i} φ_i = exp(−D'_w) · ‖1‖_{O(E)} · (GAGA image of Σ c_j e_j)`. -/
theorem frc_frame_contract (D' : RR.Divisor C₀) (w : InfinitePlace K)
    (hPreal : ∀ v : InfinitePlace K, v.IsReal → ∀ i j, (frcP Γb D' v i j).im = 0)
    (c : Fin (originalHRRank C₀ (LD D') 0) → K)
    (y : ComplexRationalPoint C₀ w.embedding) :
    ∑ i, frrR08RealCoeff (frcFrame (fun v => frcP Γb D' v) (fun j => mixedEmbedding K (c j))) w i *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
          (frcONB Γb D' w i).val y =
      ((Real.exp (-D'.2 w) : ℝ) : ℂ) *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt D', w)
          ((frcGaga Γb D' w).e0 (frcPointSection C₀ w.embedding (LD D') (hLD D')
            (∑ j, c j • (frcCoord% originalHRBasis) C₀ (LD D') (hLD D') 0 j))).val y := by
  have hcoef : ∀ i, frrR08RealCoeff (frcFrame (fun v => frcP Γb D' v)
      (fun j => mixedEmbedding K (c j))) w i = ∑ j, frcP Γb D' w i j * w.embedding (c j) := by
    intro i
    unfold frrR08RealCoeff
    split_ifs with hw
    · rw [faltingsT2Complexify_apply, frcFrame_fst]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mixedEmbedding.mixedEmbedding_apply_isReal, InfinitePlace.embedding_of_isReal_apply]
      congr 1
      exact Complex.ext rfl (by rw [Complex.ofReal_im, hPreal w hw i j])
    · rw [frcFrame_snd]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
  simp only [hcoef]
  rw [frcPointSection_sum, map_sum]
  simp only [map_smul, ← frcGagaBasis_apply]
  rw [frc_unitary_sum (hGI := hGI), Finset.mul_sum]
  have hu : ∀ j, frcGagaBasis Γb D' w j =
      ∑ i, (frcONB Γb D' w).toMatrix (frcGagaBasis Γb D' w) i j • frcONB Γb D' w i := fun j =>
    ((frcONB Γb D' w).sum_toMatrix_smul_self (frcGagaBasis Γb D' w) j).symm
  simp only [frcP, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hu j, frc_unitary_sum (hGI := hGI), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Named classical input: the dictionary `s ↦ s / 1_{D'}` read through GAGA** (R06 + GAGA).
For every Arakelov divisor `D'` and every `s ∈ H⁰(X, O(D'))` with `s ⊗ 1 ≠ 0` in
`H⁰(X_K, O(D'))` there is `f ∈ K(X)ˣ` (`f = s / 1_{D'}`) with
* `div f + D' ≥ 0` at every prime of `X` (`s` is a regular section), and
* at every infinite place `w`: `log |f|_w` is `μ_w`-integrable, and the GAGA image of `s ⊗_w 1`
  in `L(D' ⊗_w ℂ)` (MDol's chart functions) has `log |·| = log |f|_w` a.e., i.e. GAGA sends the
  section `s = f · 1_{D'}` to the meromorphic function `f` (the canonical analytification, `1 ↦ 1`).
Classically true for the canonical GAGA isomorphism; the tree has neither the realisation of
`O(D')` as a subsheaf of the function field (`O(p)` is a cocycle `invG`) nor the identification of
algebraic sections with MDol chart functions (follow-ups 36, 40). -/
def FaltingsGagaSectionDictionary : Prop :=
  ∀ (D' : RR.Divisor C₀) (s : HR (baseHom C.toProjectiveFlatRelativeCurve.f) (LD D') 0),
    (1 : K) ⊗ₜ[𝓞 K] s ≠ 0 →
    ∃ f : C.X.functionFieldˣ,
      (∀ p, 0 ≤ (D' + RR.arakelovPrincipal C₀ hregular hSmooth P A f).1 p) ∧
      ∀ w : InfinitePlace K,
        Integrable (RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField))
            (faltingsRRCorMeasure C hSmooth P A w) ∧
          (fun y => Real.log ‖xSigmaEval hSmooth ((frcGaga Γb D' w).e0
              (frcPointSection C₀ w.embedding (LD D') (hLD D') ((1 : K) ⊗ₜ[𝓞 K] s))).val y‖)
            =ᵐ[faltingsRRCorMeasure C hSmooth P A w]
            RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField)

/-- `log ‖1‖_{O(E)} = Σ_y E(y) log G(y, ·)` off `supp E`. -/
theorem frc_log_admWeight (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding)
    (y : ComplexRationalPoint C₀ w.embedding) (hy : E y = 0) :
    Real.log (xSigmaAdmWeight (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
        (hCon w)) E y) =
      arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hCon w) E y := by
  unfold xSigmaAdmWeight arakelovGreenLogNorm
  rw [Real.log_prod]
  · simp only [Real.log_zpow]
    rfl
  · intro p hp
    have hpy : y ≠ p := by
      intro h; rw [h] at hy; exact (Finsupp.mem_support_iff.mp hp) hy
    exact (zpow_pos (xSigmaGr_pos C₀ w.embedding hSmooth (P w) (A w) (hCon w) p y hpy) _).ne'

set_option synthInstance.maxHeartbeats 400000 in
/-- **`section_divisor` for the actual frame** (R06 through GAGA): a nonzero lattice point whose
frame coordinates satisfy `∫ log ‖Σ_j x_{w,j} φ_j‖ dμ_w ≤ 0` at every place gives `f` with
`nD + div̂ f` positive. Inputs: the dictionary `hdict`, `μ_w(X_w) = 1`, real frame matrices. -/
theorem frc_section_divisor (hdict : FaltingsGagaSectionDictionary Γb)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1) (D : RR.Divisor C₀) (n : ℕ)
    (hPreal : ∀ v : InfinitePlace K, v.IsReal → ∀ i j, (frcP Γb (n • D) v i j).im = 0) :
    ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
      (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j,
          frrR08RealCoeff (frcFrame (fun v => frcP Γb (n • D) v) x) w j *
          xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt (n • D), w)
            (frcONB Γb (n • D) w j).val y‖ ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
      ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
        RR.arakelovPrincipal C₀ hregular hSmooth P A f) := by
  intro x hx hx0 hint
  change x ∈ (frcCoord% originalHRMixedLattice) C₀ (LD (n • D)) (hLD (n • D)) 0 at hx
  rw [frcCoord% originalHRMixedLattice.eq_1] at hx
  obtain ⟨s, rfl⟩ := hx
  set B := (frcCoord% originalHRBasis) C₀ (LD (n • D)) (hLD (n • D)) 0 with hB
  set c : Fin (originalHRRank C₀ (LD (n • D)) 0) → K := fun j => B.repr ((1 : K) ⊗ₜ[𝓞 K] s) j
    with hc
  have hxc : (frcCoord% originalHRMixedMap) C₀ (LD (n • D)) (hLD (n • D)) 0 s =
      fun j => mixedEmbedding K (c j) :=
    funext fun j => frc_mixedMap_apply C₀ (LD (n • D)) (hLD (n • D)) s j
  have hsum : ∑ j, c j • B j = (1 : K) ⊗ₜ[𝓞 K] s := B.sum_repr _
  have h1s : (1 : K) ⊗ₜ[𝓞 K] s ≠ 0 := by
    intro h0
    apply hx0
    rw [hxc]
    funext j
    simp [hc, h0]
  obtain ⟨f, hfin, hw⟩ := hdict (n • D) s h1s
  refine ⟨f, fun p => hfin p, fun w => ?_⟩
  obtain ⟨hfint, hfae⟩ := hw w
  haveI : IsProbabilityMeasure (faltingsRRCorMeasure C hSmooth P A w) := ⟨hμ1 w⟩
  haveI : NoAtoms (faltingsRRCorMeasure C hSmooth P A w) :=
    ⟨arakelovGlobalAreaMeasure_singleton C₀ w.embedding hSmooth (P w) (A w)⟩
  set E := EAt (n • D), w with hE
  set v : (dGw w).L E := (frcGaga Γb (n • D) w).e0
    (frcPointSection C₀ w.embedding (LD (n • D)) (hLD (n • D)) ((1 : K) ⊗ₜ[𝓞 K] s)) with hv
  -- `v ≠ 0`
  have hv0 : v ≠ 0 := by
    have hvs : v = ∑ j, w.embedding (c j) • frcGagaBasis Γb (n • D) w j := by
      rw [hv, ← hsum, frcPointSection_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearEquiv.map_smul, frcGagaBasis_apply]
    intro h0
    rw [hvs] at h0
    have hcz := Fintype.linearIndependent_iff.mp (frcGagaBasis Γb (n • D) w).linearIndependent _ h0
    apply h1s
    rw [← hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(map_eq_zero_iff _ w.embedding.injective).mp (hcz j), zero_smul]
  -- the contracted integrand
  have hcon : ∀ y, ∑ j, frrR08RealCoeff (frcFrame (fun v => frcP Γb (n • D) v)
      ((frcCoord% originalHRMixedMap) C₀ (LD (n • D)) (hLD (n • D)) 0 s)) w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E (frcONB Γb (n • D) w j).val y =
      ((Real.exp (-(n • D).2 w) : ℝ) : ℂ) *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E v.val y := by
    intro y
    rw [hxc, frc_frame_contract Γb (n • D) w hPreal c y, hsum]
  -- a.e. identity of the logarithms
  have hsupp : ∀ᵐ y ∂(faltingsRRCorMeasure C hSmooth P A w), E y = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (E.support.finite_toSet.measure_zero _)
    exact Finsupp.mem_support_iff.mpr hy
  have hzero : ∀ᵐ y ∂(faltingsRRCorMeasure C hSmooth P A w), xSigmaEval hSmooth v.val y ≠ 0 := by
    haveI : PreconnectedSpace (ComplexRationalPoint C₀ w.embedding) := hCon w
    rw [ae_iff]
    simp only [not_not]
    exact (complexFibreRRL_zeroSet_finite C₀ w.embedding hSmooth v hv0).measure_zero _
  have hlog : (fun y => Real.log ‖∑ j, frrR08RealCoeff (frcFrame (fun v => frcP Γb (n • D) v)
      ((frcCoord% originalHRMixedMap) C₀ (LD (n • D)) (hLD (n • D)) 0 s)) w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E (frcONB Γb (n • D) w j).val y‖)
      =ᵐ[faltingsRRCorMeasure C hSmooth P A w] fun y => -(n • D).2 w +
        arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hCon w) E y +
        RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField) y := by
    filter_upwards [hsupp, hzero, hfae] with y hy hz hf
    rw [hcon y, xSigmaUnitary, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (xSigmaAdmWeight_pos (xSigmaGr_pos C₀ w.embedding hSmooth (P w) (A w)
        (hCon w)) hy).le,
      Real.log_mul (Real.exp_pos _).ne' (mul_ne_zero (xSigmaAdmWeight_pos (xSigmaGr_pos C₀
        w.embedding hSmooth (P w) (A w) (hCon w)) hy).ne' (norm_ne_zero_iff.mpr hz)),
      Real.log_mul (xSigmaAdmWeight_pos (xSigmaGr_pos C₀ w.embedding hSmooth (P w) (A w)
        (hCon w)) hy).ne' (norm_ne_zero_iff.mpr hz),
      Real.log_exp, frc_log_admWeight (hGI := hGI) w E y hy, ← hf, hv]
    ring
  have hG := RR.arakelovGreenLogNorm_integrable_and_integral C₀ w.embedding hSmooth (P w) (A w)
    (hCon w) E
  have hI : (∫ y, Real.log ‖∑ j, frrR08RealCoeff (frcFrame (fun v => frcP Γb (n • D) v)
      ((frcCoord% originalHRMixedMap) C₀ (LD (n • D)) (hLD (n • D)) 0 s)) w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w) (hCon w) E (frcONB Γb (n • D) w j).val y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) =
      -(n • D).2 w + ∫ y, RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField) y
        ∂(faltingsRRCorMeasure C hSmooth P A w) := by
    have hG1 : Integrable (arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hCon w) E)
        (faltingsRRCorMeasure C hSmooth P A w) := hG.1
    have hG2 : ∫ y, arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hCon w) E y
        ∂(faltingsRRCorMeasure C hSmooth P A w) = 0 := hG.2
    have h1 : Integrable (fun y => -(n • D).2 w +
        arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hCon w) E y)
        (faltingsRRCorMeasure C hSmooth P A w) := (integrable_const _).add hG1
    rw [integral_congr_ae hlog, integral_add h1 hfint,
      integral_add (integrable_const (-(n • D).2 w)) hG1, hG2, integral_const, probReal_univ,
      one_smul, add_zero]
  have h := hint w
  rw [hI] at h
  have hμr : Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ = 1 := by
    have := hμ1 w
    simp [Measure.real, faltingsRRCorMeasure] at this ⊢
    simp [this]
  show 0 ≤ (n • D).2 w + RR.arakelovPrincipalFibreCoeff C₀ hSmooth P A f w
  rw [RR.arakelovPrincipalFibreCoeff, hμr, inv_one, one_mul]
  change 0 ≤ (n • D).2 w + -∫ y, RR.arakelovLogAbs C₀ w.embedding (f : C.X.functionField) y
    ∂(faltingsRRCorMeasure C hSmooth P A w)
  linarith

/-- A homogeneous positive metric on `λ(RΓ(X_w, O))` (a coordinate norm; any such `ν0` works: the
conclusion of the Corollary does not depend on it). Finite dimensionality from the GAGA citation. -/
def frcNu0 (w : InfinitePlace K) :
    pointLambda C₀ w.embedding (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) →
      ℝ :=
  letI : FiniteDimensional ℂ (pointH C₀ w.embedding
      (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0) :=
    LinearEquiv.finiteDimensional ((Γb w).toGaga.gaga
      (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0 FoldLine.unit).e0.symm
  letI : FiniteDimensional ℂ (pointH C₀ w.embedding
      (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 1) :=
    LinearEquiv.finiteDimensional ((Γb w).toGaga.gaga
      (complexLine C₀ w.embedding (SheafOfModules.unit C.X.ringCatSheaf)) 0 FoldLine.unit).e1.symm
  fun x => ‖detLineCoordinate (Module.finBasis ℂ _) (Module.finBasis ℂ _) x‖

theorem frcNu0_hom (w : InfinitePlace K) (c : ℂ) (x) : frcNu0 Γb w (c • x) = ‖c‖ * frcNu0 Γb w x := by
  unfold frcNu0
  rw [LinearEquiv.map_smul, norm_smul]

theorem frcNu0_pos (w : InfinitePlace K) (x) (hx : x ≠ 0) : 0 < frcNu0 Γb w x := by
  unfold frcNu0
  exact norm_pos_iff.mpr ((LinearEquiv.map_ne_zero_iff _).mpr hx)

/-- **The Theorem-1 system at `w`**, normalised at `O` by the GAGA scalar of `ν0` (`h0` of the
λ-metric bridge); exists for genus `≥ 1` (`xSigmaGreen_exists_system`). -/
def frcNu (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (w : InfinitePlace K) : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ :=
  (xSigmaGreen_exists_system C₀ w.embedding hSmooth (P w) (A w) (hCon w) (hg w)
    (frcNu0Scalar_pos Γb ν0 hν0Pos w)).choose

theorem frcNu_isSystem (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (w : InfinitePlace K) : (dGw w).IsSystem (frcNu Γb ν0 hν0Pos hg w) :=
  (xSigmaGreen_exists_system C₀ w.embedding hSmooth (P w) (A w) (hCon w) (hg w)
    (frcNu0Scalar_pos Γb ν0 hν0Pos w)).choose_spec.1

theorem frcNu_zero (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (w : InfinitePlace K) : frcNu0Scalar Γb ν0 w = frcNu Γb ν0 hν0Pos hg w 0 :=
  (xSigmaGreen_exists_system C₀ w.embedding hSmooth (P w) (A w) (hCon w) (hg w)
    (frcNu0Scalar_pos Γb ν0 hν0Pos w)).choose_spec.2.symm

/-- **The level-`n` input of the Corollary, built** (`h¹(X_K, O(nD)) = 0`, `rk > 0`): analytic
divisor `nD ⊗_w ℂ`, the orthonormal basis `frcONB`, the actual frame `frcFrame`, the corrected
`hmap` with `κ = 2^{r₂}` (`frc_hmap_actual`) and `section_divisor` (`frc_section_divisor`). -/
def frcLevel (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1) (D : RR.Divisor C₀) (n : ℕ)
    (h1 : originalHRRank C₀ (LD (n • D)) 1 = 0) (hr : 0 < originalHRRank C₀ (LD (n • D)) 0) :
    FaltingsR08XSigmaRealMapLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
      (frcNu Γb ν0 hν0Pos hg) (frcNu_isSystem Γb ν0 hν0Pos hg)
      ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) D n where
  E w := EAt (n • D), w
  hΩ w := (frc_finrank_omega Γb (n • D) w).trans h1
  b w := frcONB Γb (n • D) w
  hmem w j := xSigmaUnitary_memLp C₀ w.embedding hSmooth (P w) (A w) (hCon w) (EAt (n • D), w)
    (frcONB Γb (n • D) w j) 2
  hON w := (frc_exists_onb Γb (n • D) w).choose_spec.1
  frame := frcFrame fun w => frcP Γb (n • D) w
  hmap := frc_hmap_actual Γb ν0 hν0Hom hν0Pos D n h1 hr (frcNu Γb ν0 hν0Pos hg)
    (frcNu_isSystem Γb ν0 hν0Pos hg) (frcNu_zero Γb ν0 hν0Pos hg)
    (fun w hw i j => hreal.frcP_real Γb (n • D) w hw i j)
  section_divisor := frc_section_divisor Γb hdict hμ1 D n
    (fun w hw i j => hreal.frcP_real Γb (n • D) w hw i j)

/-- **The Corollary to Theorem 3 (Faltings 1984, p. 407) for every number field, closed up to the
GAGA citation, the R06/GAGA dictionary, real-place Gram reality and the Theorem-1 lower bound.**

For an Arakelov divisor `D` with `deg D_K > 0` (`hDdeg`) and `(D, D) > 0` (`hD`), probability
measures `μ_w` (`hμ1`), genus `≥ 1` at every place (`hg`, needed for the Theorem-1 systems):
`nD ~ positive` for `n ≫ 0`. Named inputs: the GAGA citation `Γb` (`FaltingsGagaCanonicalBase`
at every place), `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram` (vacuous if `K` is
totally complex) and `hlowSys` (`ν ≥ c > 0` on divisors without sections and forms, for every
Theorem-1 system; at `μ_Ar` this is `xSigma_nu_lower_all`). The level inputs (`E`, `b`, `frame`,
`hmap` with `κ = 2^{r₂}`, `section_divisor`) are constructed (`frcLevel`); `omega_rel`, `ν0` and
the systems `ν` are constructed. -/
theorem faltingsRRCorollary_closed_of_lowerBound (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (actualRRIntersection C₀ hregular hdim hSmooth P A (fun w => hCon w)).pair D D)
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor C₀ w.embedding → ℝ),
      (dGw w).IsSystem ν → ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor C₀ w.embedding,
        finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν E) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D := by
  classical
  obtain ⟨omega_rel, -, ⟨eOmega⟩⟩ :=
    ArithCoh.Faltings.CanonicalCartier.frrCanonical_omegaCartier C hregular hdim
  set ν0 := frcNu0 Γb with hν0
  have hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x := frcNu0_hom Γb
  have hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x := frcNu0_pos Γb
  set ν := frcNu Γb ν0 hν0Pos hg with hνdef
  have hν := frcNu_isSystem Γb ν0 hν0Pos hg
  -- the lower bound, uniform over the places
  choose cw hcw using fun w => hlowSys w (ν w) (hν w)
  set c : ℝ := Finset.univ.inf' ⟨Classical.arbitrary (InfinitePlace K), Finset.mem_univ _⟩ cw
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun w _ => (hcw w).1
  have hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding),
      finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E :=
    fun w E hL hΩ => (Finset.inf'_le _ (Finset.mem_univ w)).trans ((hcw w).2 E hL hΩ)
  -- the start: `h¹ = 0` and `rk > 0`
  have hF := frrZetaFacts_closed C₀ hregular hdim (Classical.arbitrary (InfinitePlace K)).embedding
    hSmooth hGI
  obtain ⟨n₁, hn₁⟩ := frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg
  refine faltingsRRCorollary_of_R08_xSigmaReal_map C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
    omega_rel eOmega ν hν D hDdeg hμ1 hD hc hlow (κ := (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K)
    (by positivity) (max (frrR08Start C₀ hregular hdim hF D hDdeg) n₁) fun n hn => ?_
  exact frcLevel Γb ν0 hν0Hom hν0Pos hg hdict hreal hμ1 D n
    (frrR08Start_spec C₀ hregular hdim hF D hDdeg n (le_trans (le_max_left _ _) hn)).1
    (hn₁ n (le_trans (le_max_right _ _) hn)).1

end Closed

end ArithCoh.Faltings.R08

namespace ArithCoh.Faltings.R08

open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary ArithCoh.Faltings.Noether

section MuAr
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance frcMuArTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance frcMuArMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth)

local notation "μAr" => fun (w : InfinitePlace K) => arakelovMuAr C (InfinitePlace.embedding w)
  hSmooth hGI (hg w)
local notation "hCon" w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth hGI

variable [∀ w : InfinitePlace K,
  ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

/-- `μ_Ar` is a probability measure at every place. -/
theorem frc_muAr_univ (w : InfinitePlace K) :
    faltingsRRCorMeasure C hSmooth P (μAr) w univ = 1 := by
  haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := inferInstance
  have h := arakelovArakelovArea_real_univ C w.embedding hSmooth (P w)
    (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C₀ w.embedding hSmooth hGI (hg w))
  have hfin : faltingsRRCorMeasure C hSmooth P (μAr) w univ ≠ ⊤ := measure_ne_top _ _
  rw [Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

/-- **The Corollary to Theorem 3 (Faltings 1984, p. 407) at `μ = μ_Ar`, for every number field.**
For an Arakelov divisor `D` with `deg D_K > 0` and `(D, D) > 0` (the hypotheses of the paper), the
Arakelov measures `μ_Ar` (genus `≥ 1` at every place, `hg`), for `n ≫ 0` the divisor `nD` is
linearly equivalent to a positive Arakelov divisor.

Named classical inputs (and nothing else):
* `Γb`: the GAGA citation `FaltingsGagaCanonicalBase` at every infinite place;
* `hdict`: `FaltingsGagaSectionDictionary` (R06 dictionary `s ↦ s/1_{D}` through GAGA);
* `hreal`: `FaltingsGagaRealGram` (real places only; vacuous for totally complex `K`);
* per place, with a base point `p₀ w`: Jacobi inversion at divisor level
  (`XSigmaJacobiRepresentationDiv`), Abel's theorem (`XSigmaAbelPrincipal`) and the generation of
  principal divisors by pair-shaped ones (`XSigmaPrincipalPairGenerated`) — the inputs of
  Theorem 2's lower bound `xSigma_nu_lower_all`.
`μ_w(X_w) = 1` is proved (`frc_muAr_univ`); the instance `ConnectedSpace X_w(ℂ)` is a standing
assumption of the Theorem-1 data (it follows from `hGI` and `p₀`). -/
theorem faltingsRRCorollary_closed (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hD : 0 < (actualRRIntersection C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w)).pair D D)
    (Γb : FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaJacobiRepresentationDiv C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal C w.embedding hSmooth (P w) (hg w) (hCon w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w)) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P (μAr) D := by
  refine faltingsRRCorollary_closed_of_lowerBound Γb D hDdeg (frc_muAr_univ C hSmooth P hGI hg) hD
    hg hdict hreal fun w ν hν => ?_
  haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := ⟨p₀ w⟩
  exact xSigma_nu_lower_all C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w)
    (xSigmaJacobiRepresentation_of_div C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w)
      (hrep w))
    (xSigmaT1iiGeneral_of_pairGenerated C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w)
      (hAbel w) (hpair w)) hν

/-- **Totally complex `K`**: the real-place input is vacuous. -/
theorem faltingsGagaRealGram_of_totallyComplex (htc : ∀ w : InfinitePlace K, w.IsComplex)
    (Γb : FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI) : FaltingsGagaRealGram Γb :=
  fun _ w hw => absurd hw (InfinitePlace.not_isReal_iff_isComplex.mpr (htc w))

/-- **The Corollary to Theorem 3 at `μ_Ar` for totally complex `K`**: as
`faltingsRRCorollary_closed`, without the real-place input. -/
theorem faltingsRRCorollary_closed_totallyComplex (htc : ∀ w : InfinitePlace K, w.IsComplex)
    (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hD : 0 < (actualRRIntersection C₀ hregular hdim hSmooth P (μAr) (fun w => hCon w)).pair D D)
    (Γb : FrcGagaCitation C hregular hdim hSmooth P (μAr) hGI)
    (hdict : FaltingsGagaSectionDictionary Γb)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaJacobiRepresentationDiv C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal C w.embedding hSmooth (P w) (hg w) (hCon w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI (hg w) (hCon w) (p₀ w)) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P (μAr) D :=
  faltingsRRCorollary_closed C hregular hdim hSmooth P hGI hg D hDdeg hD Γb hdict
    (faltingsGagaRealGram_of_totallyComplex C hregular hdim hSmooth P hGI hg htc Γb) p₀ hrep hAbel
    hpair

end MuAr

end ArithCoh.Faltings.R08

/-! ## Theorem 5(a) from the closed Corollary -/

namespace ArithCoh.Faltings.HodgeIndex

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08
open scoped Classical

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsTheorem5ClosedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding
local instance faltingsTheorem5ClosedMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  borel (ComplexRationalPoint X.C₀ w.embedding)

set_option maxHeartbeats 4000000 in
/-- **C06 — Theorem 5(a)** (p. 410): `(ω̂, ω̂) ≥ 0` for `g ≥ 2`, with the Corollary to Theorem 3
supplied by `faltingsRRCorollary_closed_of_lowerBound` (no Corollary input left).
Inputs: those of 5(b) with the one base-change citation (`hmin`, `hgen`, `slot`, `hBC`, `hX'`),
M5b (`hM5b`), `μ_w(X_w) = 1` (`hμ1`), genus `≥ 1` at every place (`hgw`), and the named inputs of
the closed Corollary for `A = N.A K X`: the GAGA citation `Γb`, `hdict`, `hreal`, `hlowSys`. -/
theorem faltingsTheorem5a_closed (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (hgw : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]
    (Γb : FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (N.A K X) X.geomIrred)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor X.C₀ w.embedding → ℝ),
      (xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w) (N.A K X w)
        (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).IsSystem ν →
      ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor X.C₀ w.embedding,
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w)
          (N.A K X w) (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth
            X.geomIrred)).L E) = 0 →
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (N.P K X w)
          (N.A K X w) (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth
            X.geomIrred)).Ω E) = 0 → c ≤ ν E)
    (w₀ : InfinitePlace K) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) := by
  refine faltingsTheorem5a_of_conclusion_arithmeticBaseChange N X hg hmin hgen slot hBC hX' hM5b w₀
    fun r hr => ?_
  have hdeg : 0 < Zeta.faltingsZetaDegree X.C₀ X.regular X.dim
      (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r).1 := by
    change 0 < faltingsHodgeDeg X (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
    have hdegF : faltingsHodgeDeg X (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) = 0 := by
      simp [faltingsHodgeDeg, finiteGenericDegree, infiniteFibre, includeInfinite]
    rw [faltingsHodgeDeg_add, hdegF, faltingsTheorem5_omega_degree N X slot hgen]
    have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  exact faltingsRRCorollary_closed_of_lowerBound Γb _ hdeg hμ1 hr hgw hdict hreal hlowSys

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.R08.frc_gaga_norm_detLineVector
#print axioms ArithCoh.Faltings.R08.frc_exists_orthonormal_basis
#print axioms ArithCoh.Faltings.R08.frc_scale_eq
#print axioms ArithCoh.Faltings.R08.frcPointSection_sum
#print axioms ArithCoh.Faltings.R08.frc_exists_onb
#print axioms ArithCoh.Faltings.R08.frc_greenNorm_volumeElement
#print axioms ArithCoh.Faltings.R08.frc_density_factor
#print axioms ArithCoh.Faltings.R08.frc_hmap_actual
#print axioms ArithCoh.Faltings.R08.FaltingsGagaRealGram.frcP_real
#print axioms ArithCoh.Faltings.R08.frc_frame_contract
#print axioms ArithCoh.Faltings.R08.frc_section_divisor
#print axioms ArithCoh.Faltings.R08.frcLevel
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_closed_of_lowerBound
#print axioms ArithCoh.Faltings.R08.frc_muAr_univ
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_closed
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_closed_totallyComplex
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_closed
