import FaltingsRRCorollaryFrame
import FaltingsLambdaBridgeBase
import FaltingsTheorem2ONB
import FaltingsArakelovPrincipalGreen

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

end Closed

end ArithCoh.Faltings.R08
