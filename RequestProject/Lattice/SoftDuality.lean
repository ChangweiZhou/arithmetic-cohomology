module

public import RequestProject.Lattice.Soft
public import RequestProject.Lattice.Gaussian

/-!
# The exact soft Poisson complement (D.09)

The soft Gaussian `exp(-π t ‖v‖² - π ε⁻¹ dist(v, L)²)` is the standard Gaussian of `S v`, where
`S = √t P_L + √(t + ε⁻¹) P_{L^⊥}`.  Poisson summation for the lattice `S Λ` (whose dual is
`S⁻¹ Λ^#`) gives the complementary identity.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Block

variable (L : Submodule ℝ V)

/-- The block-scalar map `a P_L + b P_{L^⊥}`. -/
def blockMap (a b : ℝ) : V →L[ℝ] V :=
  a • L.starProjection + b • (ContinuousLinearMap.id ℝ V - L.starProjection)

lemma blockMap_apply (a b : ℝ) (v : V) :
    blockMap L a b v = a • L.starProjection v + b • (v - L.starProjection v) := by
  simp [blockMap]

lemma starProjection_starProjection' (v : V) :
    L.starProjection (L.starProjection v) = L.starProjection v :=
  starProjection_eq_self_iff.2 (L.starProjection_apply_mem v)

lemma starProjection_sub_starProjection (v : V) :
    L.starProjection (v - L.starProjection v) = 0 := by
  rw [map_sub, starProjection_starProjection', sub_self]

lemma starProjection_blockMap (a b : ℝ) (v : V) :
    L.starProjection (blockMap L a b v) = a • L.starProjection v := by
  rw [blockMap_apply, map_add, map_smul, map_smul, starProjection_starProjection',
    starProjection_sub_starProjection, smul_zero, add_zero]

lemma inner_starProjection_sub (v w : V) :
    inner ℝ (L.starProjection v) (w - L.starProjection w) = 0 := by
  rw [inner_starProjection_left_eq_right, starProjection_sub_starProjection, inner_zero_right]

lemma norm_sq_eq_proj (v : V) :
    ‖v‖ ^ 2 = ‖L.starProjection v‖ ^ 2 + ‖v - L.starProjection v‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (L.starProjection v)
    (v - L.starProjection v) (inner_starProjection_sub L v v)
  rw [add_sub_cancel] at h
  rw [← sq, ← sq, ← sq] at h
  exact h

lemma norm_blockMap_sq (a b : ℝ) (v : V) :
    ‖blockMap L a b v‖ ^ 2 = a ^ 2 * ‖L.starProjection v‖ ^ 2 +
      b ^ 2 * ‖v - L.starProjection v‖ ^ 2 := by
  rw [blockMap_apply]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • L.starProjection v)
    (b • (v - L.starProjection v)) (by
      rw [inner_smul_left, inner_smul_right, inner_starProjection_sub]; simp)
  rw [← sq, ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs] at h
  exact h

lemma blockMap_blockMap (a b a' b' : ℝ) (v : V) :
    blockMap L a b (blockMap L a' b' v) = blockMap L (a * a') (b * b') v := by
  rw [blockMap_apply L a b, starProjection_blockMap, blockMap_apply, blockMap_apply]
  simp only [smul_smul, smul_sub, smul_add]
  module

lemma blockMap_one (v : V) : blockMap L 1 1 v = v := by
  rw [blockMap_apply]; simp

lemma inner_blockMap_left (a b : ℝ) (v w : V) :
    inner ℝ (blockMap L a b v) w = inner ℝ v (blockMap L a b w) := by
  rw [blockMap_apply, blockMap_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, inner_starProjection_left_eq_right]
  simp only [conj_trivial]

/-- The block-scalar linear equivalence for `a, b ≠ 0`. -/
def blockEquiv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.equivOfInverse (blockMap L a b) (blockMap L a⁻¹ b⁻¹)
    (fun v => by rw [blockMap_blockMap, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, blockMap_one])
    (fun v => by rw [blockMap_blockMap, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, blockMap_one])

@[simp] lemma blockEquiv_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : V) :
    blockEquiv L ha hb v = blockMap L a b v := rfl

@[simp] lemma blockEquiv_symm_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (v : V) :
    (blockEquiv L ha hb).symm v = blockMap L a⁻¹ b⁻¹ v := rfl

lemma det_blockMap (a b : ℝ) :
    LinearMap.det (blockMap L a b : V →ₗ[ℝ] V) = a ^ finrank ℝ L * b ^ finrank ℝ Lᗮ := by
  let e := Submodule.prodEquivOfIsCompl L Lᗮ (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection)
  let f : Module.End ℝ (L × Lᗮ) := LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)
  have hconj : (blockMap L a b : V →ₗ[ℝ] V) = (e : (L × Lᗮ) →ₗ[ℝ] V) ∘ₗ f ∘ₗ e.symm := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    obtain ⟨x, y⟩ := x
    simp only [e, Submodule.coe_prodEquivOfIsCompl', f, LinearMap.prodMap_apply,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, SetLike.val_smul, ContinuousLinearMap.coe_coe]
    rw [blockMap_apply]
    have hx : L.starProjection (x : V) = x := starProjection_eq_self_iff.2 x.2
    have hy : L.starProjection (y : V) = 0 :=
      (L.starProjection_apply_eq_zero_iff).2 y.2
    rw [map_add, hx, hy, add_zero, add_sub_cancel_left]
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, mul_one, mul_one]

lemma infDist_eq_norm_sub (v : V) :
    Metric.infDist v L = ‖v - L.starProjection v‖ := by
  rw [Metric.infDist_eq_iInf, starProjection_minimal]
  simp_rw [dist_eq_norm]
  rfl

lemma infDist_orthogonal (v : V) :
    Metric.infDist v Lᗮ = ‖L.starProjection v‖ := by
  rw [infDist_eq_norm_sub, starProjection_orthogonal_val, sub_sub_cancel]

end Block

section Covolume

variable [MeasurableSpace V] [BorelSpace V]

lemma covolume_comap_equiv (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (e : V ≃L[ℝ] V) :
    ZLattice.covolume (ZLattice.comap ℝ Λ e.toLinearMap) =
      |LinearMap.det (e.toLinearMap : V →ₗ[ℝ] V)|⁻¹ * ZLattice.covolume Λ := by
  classical
  let b := Free.chooseBasis ℤ Λ
  let b' := b.ofZLatticeComap ℝ Λ e.toLinearEquiv
  let b₀ := b.ofZLatticeBasis ℝ Λ
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume b' b₀,
    ZLattice.covolume_eq_det_mul_measureReal _ volume b b₀]
  have : (Subtype.val ∘ b') = e.symm.toLinearMap ∘ (Subtype.val ∘ b) := by
    ext i; simp [b']
  rw [this, Basis.det_comp, abs_mul]
  have hd : LinearMap.det (e.symm.toLinearMap : V →ₗ[ℝ] V) =
      (LinearMap.det (e.toLinearMap : V →ₗ[ℝ] V))⁻¹ :=
    LinearEquiv.det_coe_symm e.toLinearEquiv
  rw [hd, abs_inv]; ring

end Covolume

/-- Tsum over the image lattice `e(Λ) = comap e⁻¹ Λ`. -/
lemma tsum_comap_symm (Λ : Submodule ℤ V) (e : V ≃L[ℝ] V) (F : V → ℝ) :
    ∑' w : ZLattice.comap ℝ Λ e.symm.toLinearMap, F w = ∑' v : Λ, F (e v) := by
  let φ : Λ ≃ ZLattice.comap ℝ Λ e.symm.toLinearMap :=
    { toFun := fun v => ⟨e v, by
        show e.symm (e v) ∈ Λ
        simp⟩
      invFun := fun w => ⟨e.symm w, w.2⟩
      left_inv := fun v => by ext; simp
      right_inv := fun w => by ext; simp }
  rw [← φ.tsum_eq]
  rfl

lemma dualLattice_comap_symm (Λ : Submodule ℤ V) (e : V ≃L[ℝ] V)
    (he : ∀ v w, inner ℝ (e v) w = inner ℝ v (e w)) :
    dualLattice (ZLattice.comap ℝ Λ e.symm.toLinearMap) =
      ZLattice.comap ℝ (dualLattice Λ) e.toLinearMap := by
  ext y
  simp only [mem_dualLattice]
  show (∀ x, e.symm x ∈ Λ → ∃ n : ℤ, inner ℝ x y = n) ↔ e y ∈ dualLattice Λ
  rw [mem_dualLattice]
  constructor
  · intro h v hv
    obtain ⟨n, hn⟩ := h (e v) (by simpa using hv)
    exact ⟨n, by rw [← he]; exact hn⟩
  · intro h x hx
    obtain ⟨n, hn⟩ := h _ hx
    refine ⟨n, ?_⟩
    rw [← hn, ← he, ContinuousLinearEquiv.apply_symm_apply]

lemma tsum_comap (e : V ≃L[ℝ] V) (M : Submodule ℤ V) (F : V → ℝ) :
    ∑' w : ZLattice.comap ℝ M e.toLinearMap, F w = ∑' v : M, F (e.symm v) := by
  have := tsum_comap_symm M e.symm F
  simpa using this

variable [MeasurableSpace V] [BorelSpace V]
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The transformed parameters `t^∨ = (t + ε⁻¹)⁻¹`, `ε^∨ = t (1 + ε t)`. -/
def softDualT (t ε : ℝ) : ℝ := (t + ε⁻¹)⁻¹

/-- The transformed parameters `t^∨ = (t + ε⁻¹)⁻¹`, `ε^∨ = t (1 + ε t)`. -/
def softDualEps (t ε : ℝ) : ℝ := t * (1 + ε * t)

lemma softDual_involution {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    softDualT (softDualT t ε) (softDualEps t ε) = t ∧
      softDualEps (softDualT t ε) (softDualEps t ε) = ε := by
  unfold softDualT softDualEps
  constructor <;> field_simp <;> ring

/-- Poisson formula for a single soft sum:
`Z^Λ_L(t, ε) = t^{-ℓ/2} (t + ε⁻¹)^{-(r-ℓ)/2} covol(Λ)⁻¹ Z^{Λ^#}_{L^⊥}(t^∨, ε^∨)`. -/
lemma softZ_poisson {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (L : Submodule ℝ V) :
    softZ Λ L t ε = (√t ^ finrank ℝ L * √(t + ε⁻¹) ^ finrank ℝ Lᗮ)⁻¹ *
      (ZLattice.covolume Λ)⁻¹ * softZ (dualLattice Λ) Lᗮ (softDualT t ε) (softDualEps t ε) := by
  have hs : 0 < t + ε⁻¹ := by positivity
  have ha : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hb : √(t + ε⁻¹) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  set S := blockEquiv L ha hb with hS
  have hself : ∀ v w, inner ℝ (S v) w = inner ℝ v (S w) := fun v w => inner_blockMap_left L _ _ v w
  -- the soft sum is the theta function of `S Λ`
  have h1 : softZ Λ L t ε = theta (ZLattice.comap ℝ Λ S.symm.toLinearMap) 1 := by
    rw [theta, tsum_comap_symm Λ S (fun w => Real.exp (-π * 1 * ‖w‖ ^ 2)), softZ]
    refine tsum_congr fun v => ?_
    congr 1
    rw [hS, blockEquiv_apply, norm_blockMap_sq, Real.sq_sqrt ht.le, Real.sq_sqrt hs.le,
      infDist_eq_norm_sub, norm_sq_eq_proj L v]
    ring
  have h2 : theta (dualLattice (ZLattice.comap ℝ Λ S.symm.toLinearMap)) 1 =
      softZ (dualLattice Λ) Lᗮ (softDualT t ε) (softDualEps t ε) := by
    rw [dualLattice_comap_symm Λ S hself, theta,
      tsum_comap S (dualLattice Λ) (fun w => Real.exp (-π * 1 * ‖w‖ ^ 2)), softZ]
    refine tsum_congr fun w => ?_
    congr 1
    rw [hS, blockEquiv_symm_apply, norm_blockMap_sq, inv_pow, inv_pow, Real.sq_sqrt ht.le,
      Real.sq_sqrt hs.le, infDist_orthogonal, norm_sq_eq_proj L w]
    unfold softDualT softDualEps
    field_simp
    ring
  have hcov : ZLattice.covolume (ZLattice.comap ℝ Λ S.symm.toLinearMap) =
      (√t ^ finrank ℝ L * √(t + ε⁻¹) ^ finrank ℝ Lᗮ) * ZLattice.covolume Λ := by
    rw [covolume_comap_equiv]
    congr 1
    have : (S.symm.toLinearMap : V →ₗ[ℝ] V) = (blockMap L (√t)⁻¹ (√(t + ε⁻¹))⁻¹ : V →ₗ[ℝ] V) := rfl
    rw [this, det_blockMap, abs_mul, abs_pow, abs_pow, abs_inv, abs_inv,
      abs_of_pos (Real.sqrt_pos.2 ht), abs_of_pos (Real.sqrt_pos.2 hs), inv_pow, inv_pow,
      mul_inv, inv_inv, inv_inv]
  rw [h1, theta_poisson (ZLattice.comap ℝ Λ S.symm.toLinearMap) one_pos, Real.one_rpow, one_mul, inv_one, h2, hcov, mul_inv]

/-- **D.09 (exact soft Poisson complement).** With `t^∨ = (t + ε⁻¹)⁻¹` and `ε^∨ = t(1 + εt)`
(an involution), for real subspaces `K ⊂ A`,
`D_Λ(A/K; t, ε) + D_{Λ^#}(K^⊥/A^⊥; t^∨, ε^∨) = (dim A - dim K)/2 · log(1 + 1/(tε))`,
and each summand lies between `0` and the right-hand side. -/
theorem soft_duality {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {K A : Submodule ℝ V} (hKA : K ≤ A) :
    (softDualT (softDualT t ε) (softDualEps t ε) = t ∧
      softDualEps (softDualT t ε) (softDualEps t ε) = ε) ∧
    softDim Λ A K t ε + softDim (dualLattice Λ) Kᗮ Aᗮ (softDualT t ε) (softDualEps t ε) =
      ((finrank ℝ A : ℝ) - finrank ℝ K) / 2 * Real.log (1 + 1 / (t * ε)) ∧
    (0 ≤ softDim Λ A K t ε ∧
      softDim Λ A K t ε ≤ ((finrank ℝ A : ℝ) - finrank ℝ K) / 2 * Real.log (1 + 1 / (t * ε))) ∧
    (0 ≤ softDim (dualLattice Λ) Kᗮ Aᗮ (softDualT t ε) (softDualEps t ε) ∧
      softDim (dualLattice Λ) Kᗮ Aᗮ (softDualT t ε) (softDualEps t ε) ≤
        ((finrank ℝ A : ℝ) - finrank ℝ K) / 2 * Real.log (1 + 1 / (t * ε))) := by
  have hs : 0 < t + ε⁻¹ := by positivity
  have htv : 0 < softDualT t ε := inv_pos.2 hs
  have hεv : 0 < softDualEps t ε := by unfold softDualEps; positivity
  have hcov := ZLattice.covolume_pos Λ volume
  have key : ∀ L : Submodule ℝ V, Real.log (softZ Λ L t ε) =
      -(finrank ℝ L / 2 * Real.log t) - (finrank ℝ Lᗮ / 2 * Real.log (t + ε⁻¹)) -
        Real.log (ZLattice.covolume Λ) +
        Real.log (softZ (dualLattice Λ) Lᗮ (softDualT t ε) (softDualEps t ε)) := by
    intro L
    have hZ := one_le_softZ (dualLattice Λ) htv hεv.le Lᗮ
    rw [softZ_poisson Λ ht hε L, Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_sqrt ht.le, Real.log_sqrt hs.le]
    ring
  have hdimA := finrank_add_finrank_orthogonal A
  have hdimK := finrank_add_finrank_orthogonal K
  have hsum : softDim Λ A K t ε + softDim (dualLattice Λ) Kᗮ Aᗮ (softDualT t ε) (softDualEps t ε) =
      ((finrank ℝ A : ℝ) - finrank ℝ K) / 2 * Real.log (1 + 1 / (t * ε)) := by
    have hlog : Real.log (1 + 1 / (t * ε)) = Real.log (t + ε⁻¹) - Real.log t := by
      rw [← Real.log_div hs.ne' ht.ne']
      congr 1
      field_simp
    rw [softDim, softDim, key A, key K, hlog]
    have hA' : (finrank ℝ Aᗮ : ℝ) = finrank ℝ V - finrank ℝ A := by
      rw [← hdimA]; push_cast; ring
    have hK' : (finrank ℝ Kᗮ : ℝ) = finrank ℝ V - finrank ℝ K := by
      rw [← hdimK]; push_cast; ring
    rw [hA', hK']
    ring
  have hord1 := (soft_order Λ ht hε (B := A) hKA).1
  have hord2 := (soft_order (dualLattice Λ) htv hεv (B := Kᗮ)
    (Submodule.orthogonal_le hKA)).1
  refine ⟨softDual_involution ht hε, hsum, ⟨hord1.1, by linarith [hord2.1]⟩,
    ⟨hord2.1, by linarith [hord1.1]⟩⟩

end ArithCoh
