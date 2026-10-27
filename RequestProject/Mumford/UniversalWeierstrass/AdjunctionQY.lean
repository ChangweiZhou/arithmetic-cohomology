import RequestProject.Mumford.UniversalWeierstrass.AdjunctionQ
import RequestProject.Mumford.UniversalWeierstrass.PointGeneral

/-!
# Adjunction at a smooth affine section `Q = (x₀, y₀)`: `ω|_Q ≅ m_Q/m_Q²`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

The general-`y₀` version of `AdjunctionQ.lean`, in the namespace `PtY`. Put
`u = −F_y(Q) = 2y₀ + a₁x₀ + a₃`, assumed to be a unit.
* `derivQ : dx ↦ [x − x₀]`, `dy ↦ [y − y₀]`. It kills `d[F]`, by `Fx_Fy_identity`.
* `adjQ : O_Q ⊗ ω → ψ_Q` is defined as before. `adjQ_ηZ`: `η_Z|_Q ↦ u⁻¹ [x − x₀]`.
* `tanQ` is the tangent vector `x ↦ x₀ + ε`, `y ↦ y₀ + u⁻¹ F_x(Q) ε`. `ψQ_eq_smul`: `ψ_Q` is free
  on `[x − x₀]`.
-/

open Polynomial Module TensorProduct
open DualNumber TrivSqZeroExt

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass.PtY

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
  (x₀ y₀ : k) (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

/-! ### The conormal line `ψ_Q` and the derivative at `Q` -/

/-- `ψ_Q = m_Q/m_Q²`. -/
abbrev ψQ := (mQ W x₀ y₀ hQ).Cotangent

lemma xsub_mem : xZ W - cZ W x₀ ∈ mQ W x₀ y₀ hQ := by
  rw [mQ_eq_span]; exact Ideal.subset_span (by simp)

lemma y_mem : yZ W - cZ W y₀ ∈ mQ W x₀ y₀ hQ := by
  rw [mQ_eq_span]; exact Ideal.subset_span (by simp)

/-- `[x − x₀] ∈ ψ_Q`. -/
def xCot : ψQ W x₀ y₀ hQ := (mQ W x₀ y₀ hQ).toCotangent ⟨_, xsub_mem W x₀ y₀ hQ⟩

/-- `[y − y₀] ∈ ψ_Q`. -/
def yCot : ψQ W x₀ y₀ hQ := (mQ W x₀ y₀ hQ).toCotangent ⟨_, y_mem W x₀ y₀ hQ⟩

/-- **The derivative at `Q`**, `dx ↦ [x − x₀]`, `dy ↦ [y − y₀]`. -/
def derivQ : (PZ W).toExtension.CotangentSpace →ₗ[ZRing W] ψQ W x₀ y₀ hQ :=
  (PZ W).cotangentSpaceBasis.constr (ZRing W) fun i => Option.elim i (xCot W x₀ y₀ hQ) fun _ => yCot W x₀ y₀ hQ

lemma derivQ_none : derivQ W x₀ y₀ hQ ((PZ W).cotangentSpaceBasis none) = xCot W x₀ y₀ hQ := by
  simp [derivQ]

lemma derivQ_some : derivQ W x₀ y₀ hQ ((PZ W).cotangentSpaceBasis (some ())) = yCot W x₀ y₀ hQ := by
  simp [derivQ]

lemma PZ_val_none : (PZ W).val none = xZ W := rfl
lemma PZ_val_some : (PZ W).val (some ()) = yZ W := rfl

lemma pderivQ_none_Fmv : MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv none (Fmv W)) =
    3 * xZ W ^ 2 + 2 * cZ W W.a₂ * xZ W + cZ W W.a₄ - cZ W W.a₁ * yZ W := by
  simp [Fmv, MvPolynomial.pderiv_X, PZ_val_none, PZ_val_some, cZ]
  ring

lemma pderivQ_some_Fmv : MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv (some ()) (Fmv W)) =
    -(cZ W W.a₁ * xZ W) - 2 * yZ W - cZ W W.a₃ := by
  simp [Fmv, MvPolynomial.pderiv_X, PZ_val_none, PZ_val_some, cZ]
  ring

include hQ in
/-- **`F_x·(x − x₀) + F_y·(y − y₀) ∈ m_Q²`**, explicitly. -/
lemma Fx_Fy_identity :
    (3 * xZ W ^ 2 + 2 * cZ W W.a₂ * xZ W + cZ W W.a₄ - cZ W W.a₁ * yZ W) * (xZ W - cZ W x₀) +
      (-(cZ W W.a₁ * xZ W) - 2 * yZ W - cZ W W.a₃) * (yZ W - cZ W y₀) =
    (xZ W - cZ W x₀) ^ 2 * (cZ W (3 * x₀ + W.a₂) + 2 * (xZ W - cZ W x₀)) -
      cZ W W.a₁ * (xZ W - cZ W x₀) * (yZ W - cZ W y₀) - (yZ W - cZ W y₀) ^ 2 := by
  have hw := weqZ W
  have hc : cZ W W.a₆ = cZ W y₀ ^ 2 + cZ W W.a₁ * cZ W x₀ * cZ W y₀ + cZ W W.a₃ * cZ W y₀ -
      (cZ W x₀ ^ 3 + cZ W W.a₂ * cZ W x₀ ^ 2 + cZ W W.a₄ * cZ W x₀) := by
    simp only [cZ, ← map_pow, ← map_mul, ← map_add, ← map_sub]
    congr 1; linear_combination -hQ
  simp only [cZ, map_add, map_mul, map_ofNat, map_sub] at hc hw ⊢
  linear_combination -hw - hc

/-- The class of the equation `[F] ∈ I/I²`. -/
abbrev Fcls : (PZ W).toExtension.Cotangent :=
  eqnCls (PZ W) (eqnMv (zPoly W)) (adjoinRootPres_ker (zPoly W))

lemma cotangentComplex_Fcls :
    (PZ W).toExtension.cotangentComplex (Fcls W) =
      MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv none (Fmv W)) •
          (PZ W).cotangentSpaceBasis none +
        MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv (some ()) (Fmv W)) •
          (PZ W).cotangentSpaceBasis (some ()) := by
  conv_lhs => rw [← (PZ W).cotangentSpaceBasis.sum_repr ((PZ W).toExtension.cotangentComplex _)]
  rw [Fintype.sum_option, Fintype.sum_unique]
  simp only [Fcls, eqnCls, Algebra.Extension.cotangentComplex_mk,
    Algebra.Generators.cotangentSpaceBasis_repr_one_tmul, eqnMv_zPoly]

include hQ in
/-- **The derivative at `Q` kills `d(I/I²)`.** -/
theorem derivQ_cotangentComplex :
    derivQ W x₀ y₀ hQ ∘ₗ (PZ W).toExtension.cotangentComplex = 0 := by
  refine (ebZ W).ext fun i => ?_
  rw [ebZ_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  change derivQ W x₀ y₀ hQ ((PZ W).toExtension.cotangentComplex (Fcls W)) = 0
  rw [cotangentComplex_Fcls, map_add, map_smul, map_smul, derivQ_none, derivQ_some, xCot, yCot,
    ← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq_zero]
  change (MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv none (Fmv W))) * (xZ W - cZ W x₀) +
    (MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv (some ()) (Fmv W))) * (yZ W - cZ W y₀) ∈
      mQ W x₀ y₀ hQ ^ 2
  rw [pderivQ_none_Fmv, pderivQ_some_Fmv, Fx_Fy_identity W x₀ y₀ hQ]
  have hX := xsub_mem W x₀ y₀ hQ
  have hY := y_mem W x₀ y₀ hQ
  refine sub_mem (sub_mem ?_ ?_) ?_
  · rw [sq, pow_two]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hX hX)
  · rw [pow_two, mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX hY)
  · rw [sq, pow_two]; exact Ideal.mul_mem_mul hY hY

/-! ### Base change to `Q` -/

/-- `O_Q = O(D₊Z)/m_Q`. -/
abbrev RQZ := ZRing W ⧸ mQ W x₀ y₀ hQ

lemma mQ_ne_top : mQ W x₀ y₀ hQ ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]; exact one_ne_zero

instance : Nontrivial (RQZ W x₀ y₀ hQ) := Ideal.Quotient.nontrivial_iff.mpr (mQ_ne_top W x₀ y₀ hQ)

/-- `O_Q ⊗ M` is spanned by `1 ⊗ M`. -/
def splitQ (M : Type*) [AddCommGroup M] [Module (ZRing W) M] :
    SplitBC (RQZ W x₀ y₀ hQ) (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) M 1) 0 where
  ℓ := Fin.elim0
  π := 0
  π_u _ := rfl
  π_ℓ j := j.elim0
  ker x hx0 := by
    clear hx0
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul c m =>
      have : c ⊗ₜ[ZRing W] m = c • ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ[ZRing W] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  indep b := by
    have := (b.baseChange (RQZ W x₀ y₀ hQ)).linearIndependent
    convert this using 1
    funext i
    simp [Basis.baseChange_apply]

/-- The base-changed complex `O_Q ⊗ (I/I² → Ω_P ⊗ O)`. -/
def dQZ : (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent) →ₗ[RQZ W x₀ y₀ hQ]
    (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  LinearMap.baseChange (RQZ W x₀ y₀ hQ) (PZ W).toExtension.cotangentComplex

/-- The complement datum for base change to `Q`. -/
def complementQ : ComplementBC (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) _ 1)
    (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) _ 1) (dQZ W x₀ y₀ hQ) 0 where
  sE := splitQ W x₀ y₀ hQ _
  sF := splitQ W x₀ y₀ hQ _
  ℓ_eq j := j.elim0
  π_d _ := rfl

lemma hasComplementQ : HasComplementBC (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ)
    (PZ W).toExtension.Cotangent 1) (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) _ 1) (dQZ W x₀ y₀ hQ) :=
  ⟨0, ⟨complementQ W x₀ y₀ hQ⟩⟩

/-- **`O_Q ⊗ ω ≅ det(O_Q ⊗ Ω_P) ⊗ det(O_Q ⊗ I/I²)^∨`** (base change of `det`, I1). -/
def iotaQ : RQZ W x₀ y₀ hQ ⊗[ZRing W] cotangentDetLine (PZ W) ≃ₗ[RQZ W x₀ y₀ hQ]
    DetLine (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent)
      (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  iotaBCEquiv (hasComplementQ W x₀ y₀ hQ)

lemma finrank_EQ : finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent) = 1 := by
  rw [Module.finrank_baseChange, finrank_cotZ]

lemma finrank_FQ :
    finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) = 2 := by
  rw [Module.finrank_baseChange, finrank_cspZ]

/-- The derivative at `Q`, base-changed. -/
def pQ : (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) →ₗ[RQZ W x₀ y₀ hQ] ψQ W x₀ y₀ hQ :=
  LinearMap.liftBaseChange (RQZ W x₀ y₀ hQ) (derivQ W x₀ y₀ hQ)

lemma pQ_dQZ : pQ W x₀ y₀ hQ ∘ₗ dQZ W x₀ y₀ hQ = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    rw [LinearMap.comp_apply, dQZ, LinearMap.baseChange_tmul, pQ, LinearMap.liftBaseChange_tmul,
      show derivQ W x₀ y₀ hQ ((PZ W).toExtension.cotangentComplex m) = 0 from
        LinearMap.congr_fun (derivQ_cotangentComplex W x₀ y₀ hQ) m, smul_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, hx, hy]; simp

/-! ### The adapted bases at `Q` -/

lemma topZ_apply_zero {N M : Type*} [AddCommGroup N] [Module (ZRing W) N] [AddCommGroup M]
    [Module (RQZ W x₀ y₀ hQ) M] [Module (ZRing W) M] [IsScalarTower (ZRing W) (RQZ W x₀ y₀ hQ) M]
    {u : N →ₗ[ZRing W] M} (s : SplitBC (RQZ W x₀ y₀ hQ) u 0)
    (b : Basis (Fin (finrank (ZRing W) N)) (ZRing W) N) (i : Fin (finrank (RQZ W x₀ y₀ hQ) M)) :
    s.top b i = u (b (Fin.cast (by have := s.finrank_eq b; omega) i)) := by
  rw [SplitBC.top_apply, Fin.append_right_nil _ _ rfl]
  rfl

/-- The basis `1 ⊗ [F]` of `O_Q ⊗ I/I²`. -/
def eAQ : Basis (Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent)))
    (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent) :=
  (complementQ W x₀ y₀ hQ).sE.top (ebZ W)

/-- The basis `(1 ⊗ dx, 1 ⊗ dy)` of `O_Q ⊗ Ω_P`. -/
def fb0Q : Basis (Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace)))
    (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  (complementQ W x₀ y₀ hQ).sF.top (fbZ W)

lemma eAQ_apply (i) : eAQ W x₀ y₀ hQ i = (1 : RQZ W x₀ y₀ hQ) ⊗ₜ Fcls W := by
  rw [eAQ, topZ_apply_zero, ebZ_apply]; rfl

lemma fb0Q_zero : fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) =
    (1 : RQZ W x₀ y₀ hQ) ⊗ₜ (PZ W).cotangentSpaceBasis none := by
  rw [fb0Q, topZ_apply_zero]
  show (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) _ 1) (fbZ W (Fin.cast (finrank_cspZ W).symm 0)) = _
  rw [fbZ_zero]; rfl

lemma fb0Q_one : fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) =
    (1 : RQZ W x₀ y₀ hQ) ⊗ₜ (PZ W).cotangentSpaceBasis (some ()) := by
  rw [fb0Q, topZ_apply_zero]
  show (TensorProduct.mk (ZRing W) (RQZ W x₀ y₀ hQ) _ 1) (fbZ W (Fin.cast (finrank_cspZ W).symm 1)) = _
  rw [fbZ_one]; rfl

lemma iF0_ne_iF1Q : iF0 (finrank_FQ W x₀ y₀ hQ) ≠ iF1 (finrank_FQ W x₀ y₀ hQ) := by
  intro h; have := congrArg Fin.val h; simp [iF0, iF1] at this

/-- `F_x(Q)` in `O_Q`. -/
abbrev aQ : RQZ W x₀ y₀ hQ := Ideal.Quotient.mk _ (MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv none (Fmv W)))
/-- `F_y(Q)` in `O_Q`. -/
abbrev cQ : RQZ W x₀ y₀ hQ :=
  Ideal.Quotient.mk _ (MvPolynomial.aeval (PZ W).val (MvPolynomial.pderiv (some ()) (Fmv W)))

/-- **`F_y(Q) = −(a₁x₀ + a₃)`.** -/
lemma cQ_eq : cQ W x₀ y₀ hQ = -Ideal.Quotient.mk _ (cZ W (2 * y₀ + W.a₁ * x₀ + W.a₃)) := by
  rw [cQ, ← map_neg, Ideal.Quotient.eq, RingHom.mem_ker, pderivQ_some_Fmv]
  have h2 : evQ W x₀ y₀ hQ 2 = 2 := map_ofNat _ 2
  simp only [cZ, map_sub, map_neg, map_mul, map_add, evQ_algebraMap W x₀ y₀ hQ, evQ_xZ W x₀ y₀ hQ,
    evQ_yZ W x₀ y₀ hQ, h2]
  ring

lemma cQ_isUnit (hu : IsUnit (2 * y₀ + W.a₁ * x₀ + W.a₃)) : IsUnit (cQ W x₀ y₀ hQ) := by
  rw [cQ_eq]; exact ((hu.map (algebraMap k (ZRing W))).map (Ideal.Quotient.mk (mQ W x₀ y₀ hQ))).neg

lemma dQZ_eAQ (i) : dQZ W x₀ y₀ hQ (eAQ W x₀ y₀ hQ i) =
    aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) +
      cQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) := by
  rw [eAQ_apply, dQZ, LinearMap.baseChange_tmul, cotangentComplex_Fcls, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul, fb0Q_zero, fb0Q_one]
  rfl

variable (hu : IsUnit (2 * y₀ + W.a₁ * x₀ + W.a₃))

/-- The change of basis `(b₀, b₁) ↦ (a b₀ + c b₁, b₀)`. -/
def adaptA : (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) →ₗ[RQZ W x₀ y₀ hQ]
    (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  (fb0Q W x₀ y₀ hQ).constr (RQZ W x₀ y₀ hQ) fun i => if i = iF0 (finrank_FQ W x₀ y₀ hQ) then
    aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) +
      cQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) else fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ))

/-- Its inverse. -/
def adaptB : (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) →ₗ[RQZ W x₀ y₀ hQ]
    (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  (fb0Q W x₀ y₀ hQ).constr (RQZ W x₀ y₀ hQ) fun i => if i = iF0 (finrank_FQ W x₀ y₀ hQ) then
    fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) else
    ((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) • (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) -
      aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)))

lemma fin_two_cases (i : Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace))) :
    i = iF0 (finrank_FQ W x₀ y₀ hQ) ∨ i = iF1 (finrank_FQ W x₀ y₀ hQ) := by
  have h2 := finrank_FQ W x₀ y₀ hQ
  rcases i with ⟨i, hi⟩
  simp only [iF0, iF1, Fin.ext_iff, Fin.val_cast]
  omega

lemma adaptA_zero : adaptA W x₀ y₀ hQ (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ))) =
    aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) +
      cQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) := by
  rw [adaptA, Basis.constr_basis, if_pos rfl]

lemma adaptA_one : adaptA W x₀ y₀ hQ (fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ))) =
    fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) := by
  rw [adaptA, Basis.constr_basis, if_neg (iF0_ne_iF1Q W x₀ y₀ hQ).symm]

lemma adaptB_zero : adaptB W x₀ y₀ hQ hu (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ))) =
    fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) := by
  rw [adaptB, Basis.constr_basis, if_pos rfl]

lemma adaptB_one : adaptB W x₀ y₀ hQ hu (fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ))) =
    ((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) • (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) -
      aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ))) := by
  rw [adaptB, Basis.constr_basis, if_neg (iF0_ne_iF1Q W x₀ y₀ hQ).symm]

/-- The automorphism `(b₀, b₁) ↦ (a b₀ + c b₁, b₀)`. -/
def adaptEquiv : (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) ≃ₗ[RQZ W x₀ y₀ hQ]
    (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  LinearEquiv.ofLinear (adaptA W x₀ y₀ hQ) (adaptB W x₀ y₀ hQ hu)
    ((fb0Q W x₀ y₀ hQ).ext fun i => by
      rcases fin_two_cases W x₀ y₀ hQ i with rfl | rfl
      · rw [LinearMap.comp_apply, adaptB_zero, adaptA_one, LinearMap.id_apply]
      · rw [LinearMap.comp_apply, adaptB_one, Units.smul_def, map_smul, map_sub, map_smul, adaptA_zero,
          adaptA_one, LinearMap.id_apply, add_sub_cancel_left, smul_smul, IsUnit.val_inv_mul,
          one_smul])
    ((fb0Q W x₀ y₀ hQ).ext fun i => by
      rcases fin_two_cases W x₀ y₀ hQ i with rfl | rfl
      · rw [LinearMap.comp_apply, adaptA_zero, map_add, map_smul, map_smul, adaptB_zero, adaptB_one,
          LinearMap.id_apply, Units.smul_def, smul_smul, IsUnit.mul_val_inv, one_smul,
          add_sub_cancel]
      · rw [LinearMap.comp_apply, adaptA_one, adaptB_zero, LinearMap.id_apply])

/-- **The adapted basis** `(d(1 ⊗ [F]), 1 ⊗ dx)`. -/
def fbAQ : Basis (Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace)))
    (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace) :=
  (fb0Q W x₀ y₀ hQ).map (adaptEquiv W x₀ y₀ hQ hu)

lemma adapted_AQ : fbAQ W x₀ y₀ hQ hu (iF0 (finrank_FQ W x₀ y₀ hQ)) =
    dQZ W x₀ y₀ hQ (eAQ W x₀ y₀ hQ (iE (finrank_EQ W x₀ y₀ hQ))) := by
  rw [fbAQ, Basis.map_apply, dQZ_eAQ]
  exact adaptA_zero W x₀ y₀ hQ

lemma fbAQ_one : fbAQ W x₀ y₀ hQ hu (iF1 (finrank_FQ W x₀ y₀ hQ)) = fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) := by
  rw [fbAQ, Basis.map_apply]
  exact adaptA_one W x₀ y₀ hQ

/-- `det_{fbA}(fb0) = −F_y(Q)⁻¹`. -/
lemma fbAQ_det_fb0Q : (fbAQ W x₀ y₀ hQ hu).det (fb0Q W x₀ y₀ hQ) =
    -(((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) : RQZ W x₀ y₀ hQ) := by
  rw [det_rank_two (finrank_FQ W x₀ y₀ hQ)]
  simp only [show Fin.cast (finrank_FQ W x₀ y₀ hQ).symm 0 = iF0 (finrank_FQ W x₀ y₀ hQ) from rfl,
    show Fin.cast (finrank_FQ W x₀ y₀ hQ).symm 1 = iF1 (finrank_FQ W x₀ y₀ hQ) from rfl]
  simp only [fbAQ, Basis.map_repr, LinearEquiv.trans_apply]
  have h0 : (adaptEquiv W x₀ y₀ hQ hu).symm (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ))) =
      fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ)) := adaptB_zero W x₀ y₀ hQ hu
  have h1 : (adaptEquiv W x₀ y₀ hQ hu).symm (fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ))) =
      ((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) • (fb0Q W x₀ y₀ hQ (iF0 (finrank_FQ W x₀ y₀ hQ)) -
        aQ W x₀ y₀ hQ • fb0Q W x₀ y₀ hQ (iF1 (finrank_FQ W x₀ y₀ hQ))) := adaptB_one W x₀ y₀ hQ hu
  rw [h0, h1]
  simp [iF0_ne_iF1Q, (iF0_ne_iF1Q W x₀ y₀ hQ).symm, Units.smul_def]

/-! ### The adjunction map at `Q` -/

/-- **Adjunction at `Q`**: `O_Q ⊗ ω → ψ_Q`. -/
def adjQ : RQZ W x₀ y₀ hQ ⊗[ZRing W] cotangentDetLine (PZ W) →ₗ[RQZ W x₀ y₀ hQ] ψQ W x₀ y₀ hQ :=
  detCoker (pQ W x₀ y₀ hQ) (finrank_FQ W x₀ y₀ hQ) (eAQ W x₀ y₀ hQ) (fbAQ W x₀ y₀ hQ hu) ∘ₗ
    (iotaQ W x₀ y₀ hQ).toLinearMap

/-- `adjQ` is independent of the adapted bases. -/
theorem adjQ_gen
    (e₂ : Basis (Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent)))
      (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.Cotangent))
    (fb₂ : Basis (Fin (finrank (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace)))
      (RQZ W x₀ y₀ hQ) (RQZ W x₀ y₀ hQ ⊗[ZRing W] (PZ W).toExtension.CotangentSpace))
    (ha₂ : fb₂ (iF0 (finrank_FQ W x₀ y₀ hQ)) = dQZ W x₀ y₀ hQ (e₂ (iE (finrank_EQ W x₀ y₀ hQ)))) :
    detCoker (pQ W x₀ y₀ hQ) (finrank_FQ W x₀ y₀ hQ) (eAQ W x₀ y₀ hQ) (fbAQ W x₀ y₀ hQ hu) (gen e₂ fb₂) =
      pQ W x₀ y₀ hQ (fb₂ (iF1 (finrank_FQ W x₀ y₀ hQ))) :=
  detCoker_gen (dQZ W x₀ y₀ hQ) (pQ W x₀ y₀ hQ) (pQ_dQZ W x₀ y₀ hQ) (finrank_EQ W x₀ y₀ hQ) (finrank_FQ W x₀ y₀ hQ)
    (eAQ W x₀ y₀ hQ) (fbAQ W x₀ y₀ hQ hu) (adapted_AQ W x₀ y₀ hQ hu) e₂ fb₂ ha₂

/-- **`adjQ(η_Z|_Q) = −F_y(Q)⁻¹ [x − x₀] = (a₁x₀ + a₃)⁻¹ [x − x₀]`.** -/
theorem adjQ_ηZ : adjQ W x₀ y₀ hQ hu ((1 : RQZ W x₀ y₀ hQ) ⊗ₜ ηZ W) =
    (-(((cQ_isUnit W x₀ y₀ hQ hu).unit⁻¹ : (RQZ W x₀ y₀ hQ)ˣ) : RQZ W x₀ y₀ hQ)) • xCot W x₀ y₀ hQ := by
  rw [adjQ, LinearMap.comp_apply, LinearEquiv.coe_coe, iotaQ,
    show ηZ W = gen (ebZ W) (fbZ W) from rfl,
    iotaBCEquiv_tmul (hasComplementQ W x₀ y₀ hQ) (complementQ W x₀ y₀ hQ) (ebZ W) (fbZ W)]
  rw [show (complementQ W x₀ y₀ hQ).sE.top (ebZ W) = eAQ W x₀ y₀ hQ from rfl,
    show (complementQ W x₀ y₀ hQ).sF.top (fbZ W) = fb0Q W x₀ y₀ hQ from rfl,
    gen_change (eAQ W x₀ y₀ hQ) (eAQ W x₀ y₀ hQ) (fbAQ W x₀ y₀ hQ hu) (fb0Q W x₀ y₀ hQ), map_smul, Basis.det_self,
    mul_one, fbAQ_det_fb0Q, adjQ_gen W x₀ y₀ hQ hu (eAQ W x₀ y₀ hQ) (fbAQ W x₀ y₀ hQ hu) (adapted_AQ W x₀ y₀ hQ hu),
    fbAQ_one, fb0Q_zero, pQ, LinearMap.liftBaseChange_tmul, one_smul, derivQ_none]

/-! ### The tangent vector at `Q` and the coordinate of `ψ_Q` -/

/-- `F_x(Q) = 3x₀² + 2a₂x₀ + a₄ − a₁y₀`. -/
abbrev gx0 : k := 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀

/-- The slope `dy/dx = u⁻¹ g(x₀)` at `Q`. -/
def slopeQ : k := (hu.unit⁻¹ : kˣ) * gx0 W x₀ y₀

lemma slopeQ_mul : slopeQ W x₀ y₀ hu * (2 * y₀ + W.a₁ * x₀ + W.a₃) = gx0 W x₀ y₀ := by
  rw [slopeQ, mul_comm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

include hQ in
lemma tan_eval : (zPoly W).eval₂
    (eval₂RingHom (algebraMap k k[ε]) (algebraMap k k[ε] y₀ + slopeQ W x₀ y₀ hu • ε))
    (algebraMap k k[ε] x₀ + ε) = 0 := by
  set A := algebraMap k k[ε]
  set c := slopeQ W x₀ y₀ hu
  have hs := slopeQ_mul W x₀ y₀ hu
  simp only [zPoly, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom, eval₂_sub]
  rw [Algebra.smul_def]
  have h1 : A x₀ ^ 3 + A W.a₂ * A x₀ ^ 2 + A W.a₄ * A x₀ + A W.a₆ - A y₀ ^ 2 -
      A W.a₁ * A x₀ * A y₀ - A W.a₃ * A y₀ = 0 := by
    have := congrArg A hQ
    simp only [map_add, map_mul, map_pow] at this
    linear_combination -this
  have h2 : A c * (2 * A y₀ + A W.a₁ * A x₀ + A W.a₃) =
      3 * A x₀ ^ 2 + 2 * A W.a₂ * A x₀ + A W.a₄ - A W.a₁ * A y₀ := by
    have := congrArg A hs
    simp only [map_add, map_mul, map_pow, map_ofNat, map_sub] at this
    exact this
  have he : (ε * ε : k[ε]) = 0 := eps_mul_eps
  linear_combination h1 - ε * h2 +
    (3 * A x₀ + ε + A W.a₂ - A W.a₁ * A c - A c ^ 2) * he

/-- **The tangent vector at `Q`**: `x ↦ x₀ + ε`, `y ↦ y₀ + u⁻¹ F_x(Q) ε`. -/
def tanQ : ZRing W →+* k[ε] :=
  AdjoinRoot.lift (eval₂RingHom (algebraMap k k[ε]) (algebraMap k k[ε] y₀ + slopeQ W x₀ y₀ hu • ε))
    (algebraMap k k[ε] x₀ + ε) (tan_eval W x₀ y₀ hQ hu)

lemma tanQ_x : tanQ W x₀ y₀ hQ hu (xZ W) = algebraMap k k[ε] x₀ + ε := AdjoinRoot.lift_root _
lemma tanQ_y : tanQ W x₀ y₀ hQ hu (yZ W) = algebraMap k k[ε] y₀ + slopeQ W x₀ y₀ hu • ε := by
  rw [tanQ, show yZ W = AdjoinRoot.of (zPoly W) X from rfl, AdjoinRoot.lift_of]; simp
lemma tanQ_c (c : k) : tanQ W x₀ y₀ hQ hu (cZ W c) = algebraMap k k[ε] c := by
  rw [tanQ, show cZ W c = AdjoinRoot.of (zPoly W) (C c) from rfl, AdjoinRoot.lift_of]; simp

/-- `fst ∘ tanQ = evQ`. -/
lemma fst_tanQ (f : ZRing W) : (tanQ W x₀ y₀ hQ hu f).fst = evQ W x₀ y₀ hQ f := by
  have key : (fstHom k k k).toRingHom.comp (tanQ W x₀ y₀ hQ hu) = evQ W x₀ y₀ hQ := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        have h1 := tanQ_c W x₀ y₀ hQ hu c
        have h2 := evQ_algebraMap W x₀ y₀ hQ c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show AdjoinRoot.of (zPoly W) (C c) = cZ W c from rfl, h1,
          show cZ W c = algebraMap k (ZRing W) c from rfl, h2]
        rfl
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show AdjoinRoot.of (zPoly W) X = yZ W from rfl, tanQ_y, evQ_yZ]
        simp [algebraMap_eq_inl]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show AdjoinRoot.root (zPoly W) = xZ W from rfl, tanQ_x, evQ_xZ]
      simp [algebraMap_eq_inl]
  exact congrArg (fun φ => φ f) key

/-- The `ε`-coefficient on `m_Q`. -/
def ψcoordRawQ : (mQ W x₀ y₀ hQ).restrictScalars k →ₗ[k] k where
  toFun f := (tanQ W x₀ y₀ hQ hu (f : ZRing W)).snd
  map_add' a b := by simp
  map_smul' c a := by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul]
    rw [Algebra.smul_def, map_mul, show algebraMap k (ZRing W) c = cZ W c from rfl, tanQ_c,
      DualNumber.snd_mul]
    simp [fst_tanQ, show evQ W x₀ y₀ hQ (a : ZRing W) = 0 from a.2, algebraMap_eq_inl]

lemma ψcoordRawQ_sq (f : ZRing W) (hf : f ∈ mQ W x₀ y₀ hQ ^ 2) :
    (tanQ W x₀ y₀ hQ hu f).snd = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [map_mul, DualNumber.snd_mul, fst_tanQ, fst_tanQ, show evQ W x₀ y₀ hQ a = 0 from ha,
      show evQ W x₀ y₀ hQ b = 0 from hb]; simp
  · rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]

/-- **The coordinate `ψ_Q → k`**, the `ε`-coefficient of the tangent vector. -/
def ψcoordQ : ψQ W x₀ y₀ hQ →ₗ[k] k :=
  (Submodule.liftQ (((mQ W x₀ y₀ hQ) • ⊤ : Submodule (ZRing W) (mQ W x₀ y₀ hQ)).restrictScalars k)
    (ψcoordRawQ W x₀ y₀ hQ hu) (by
      intro g hg
      rw [Submodule.restrictScalars_mem] at hg
      have : (mQ W x₀ y₀ hQ).toCotangent g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
      rw [Ideal.toCotangent_eq_zero] at this
      exact ψcoordRawQ_sq W x₀ y₀ hQ hu g this)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

lemma ψcoordQ_mk (g : mQ W x₀ y₀ hQ) :
    ψcoordQ W x₀ y₀ hQ hu ((mQ W x₀ y₀ hQ).toCotangent g) = (tanQ W x₀ y₀ hQ hu (g : ZRing W)).snd := rfl

lemma ψcoordQ_xCot : ψcoordQ W x₀ y₀ hQ hu (xCot W x₀ y₀ hQ) = 1 := by
  rw [xCot, ψcoordQ_mk]
  simp only [map_sub, tanQ_x, tanQ_c, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add]
  simp [algebraMap_eq_inl]

/-! ### `ψ_Q` is free of rank one on `[x − x₀]` -/

lemma sub_ev_mem (r : ZRing W) : r - cZ W (evQ W x₀ y₀ hQ r) ∈ mQ W x₀ y₀ hQ := by
  show evQ W x₀ y₀ hQ _ = 0
  rw [map_sub, evQ_algebraMap, sub_self]

lemma evQ_gQ : evQ W x₀ y₀ hQ (gQ W x₀ y₀) = gx0 W x₀ y₀ := by
  simp only [gQ, map_add, map_mul, map_pow, evQ_xZ W x₀ y₀ hQ, cZ, evQ_algebraMap W x₀ y₀ hQ]
  ring

lemma evQ_V : evQ W x₀ y₀ hQ (yZ W + cZ W y₀ + cZ W W.a₁ * xZ W + cZ W W.a₃) =
    2 * y₀ + W.a₁ * x₀ + W.a₃ := by
  simp only [map_add, map_mul, evQ_yZ W x₀ y₀ hQ, evQ_xZ W x₀ y₀ hQ, cZ, evQ_algebraMap W x₀ y₀ hQ]
  ring

/-- **`(y − y₀) − s·(x − x₀) ∈ m_Q²`** with `s = u⁻¹ F_x(Q)`: the slope of `Q`. -/
lemma y_sub_slope_mem : yZ W - cZ W y₀ - cZ W (slopeQ W x₀ y₀ hu) * (xZ W - cZ W x₀) ∈
    mQ W x₀ y₀ hQ ^ 2 := by
  have hX := xsub_mem W x₀ y₀ hQ
  have hY := y_mem W x₀ y₀ hQ
  set V := yZ W + cZ W y₀ + cZ W W.a₁ * xZ W + cZ W W.a₃
  have hV := sub_ev_mem W x₀ y₀ hQ V
  have hG := sub_ev_mem W x₀ y₀ hQ (gQ W x₀ y₀)
  rw [evQ_V] at hV
  rw [evQ_gQ] at hG
  have key : cZ W (2 * y₀ + W.a₁ * x₀ + W.a₃) * (yZ W - cZ W y₀) -
      cZ W (gx0 W x₀ y₀) * (xZ W - cZ W x₀) =
      (xZ W - cZ W x₀) * (gQ W x₀ y₀ - cZ W (gx0 W x₀ y₀)) -
        (yZ W - cZ W y₀) * (V - cZ W (2 * y₀ + W.a₁ * x₀ + W.a₃)) := by
    have := y_mul_eq W x₀ y₀ hQ
    linear_combination this
  have hmem : cZ W (2 * y₀ + W.a₁ * x₀ + W.a₃) * (yZ W - cZ W y₀) -
      cZ W (gx0 W x₀ y₀) * (xZ W - cZ W x₀) ∈ mQ W x₀ y₀ hQ ^ 2 := by
    rw [key, pow_two]
    exact sub_mem (Ideal.mul_mem_mul hX hG) (Ideal.mul_mem_mul hY hV)
  have := Ideal.mul_mem_left _ (cZ W (hu.unit⁻¹ : kˣ)) hmem
  convert this using 1
  have hs : cZ W (slopeQ W x₀ y₀ hu) = cZ W (hu.unit⁻¹ : kˣ) * cZ W (gx0 W x₀ y₀) := by
    rw [slopeQ, cZ, map_mul]
  have h1 : cZ W (hu.unit⁻¹ : kˣ) * cZ W (2 * y₀ + W.a₁ * x₀ + W.a₃) = 1 := by
    rw [cZ, cZ, ← map_mul, IsUnit.val_inv_mul, map_one]
  rw [hs]
  linear_combination (-(yZ W - cZ W y₀)) * h1

/-- **Every element of `ψ_Q` is `ψcoordQ(w) · [x − x₀]`.** -/
theorem ψQ_eq_smul (w : ψQ W x₀ y₀ hQ) : w = cZ W (ψcoordQ W x₀ y₀ hQ hu w) • xCot W x₀ y₀ hQ := by
  obtain ⟨g, rfl⟩ := Ideal.toCotangent_surjective _ w
  have hg : (g : ZRing W) ∈ Ideal.span {xZ W - cZ W x₀, yZ W - cZ W y₀} := by
    rw [← mQ_eq_span W x₀ y₀ hQ]; exact g.2
  rw [Ideal.mem_span_pair] at hg
  obtain ⟨a, b, hab⟩ := hg
  rw [xCot, ← map_smul, Ideal.toCotangent_eq, ψcoordQ_mk]
  have hsnd : (tanQ W x₀ y₀ hQ hu (g : ZRing W)).snd =
      evQ W x₀ y₀ hQ a + evQ W x₀ y₀ hQ b * slopeQ W x₀ y₀ hu := by
    have hX' : tanQ W x₀ y₀ hQ hu (xZ W - cZ W x₀) = ε := by
      rw [map_sub, tanQ_x, tanQ_c]; ring
    have hY' : tanQ W x₀ y₀ hQ hu (yZ W - cZ W y₀) = slopeQ W x₀ y₀ hu • ε := by
      rw [map_sub, tanQ_y, tanQ_c]; ring
    rw [← hab, map_add, map_mul, map_mul, hX', hY', TrivSqZeroExt.snd_add, DualNumber.snd_mul,
      DualNumber.snd_mul, fst_tanQ, fst_tanQ]
    simp
  rw [hsnd]
  simp only [Submodule.coe_smul, smul_eq_mul]
  have hX := xsub_mem W x₀ y₀ hQ
  have hY := y_mem W x₀ y₀ hQ
  have hA := sub_ev_mem W x₀ y₀ hQ a
  have hB := sub_ev_mem W x₀ y₀ hQ b
  have hS := y_sub_slope_mem W x₀ y₀ hQ hu
  have e : (g : ZRing W) - cZ W (evQ W x₀ y₀ hQ a + evQ W x₀ y₀ hQ b * slopeQ W x₀ y₀ hu) *
      (xZ W - cZ W x₀) =
      (a - cZ W (evQ W x₀ y₀ hQ a)) * (xZ W - cZ W x₀) +
        (b - cZ W (evQ W x₀ y₀ hQ b)) * (yZ W - cZ W y₀) +
        cZ W (evQ W x₀ y₀ hQ b) * (yZ W - cZ W y₀ - cZ W (slopeQ W x₀ y₀ hu) * (xZ W - cZ W x₀)) := by
    rw [← hab]; simp only [cZ, map_add, map_mul]; ring
  rw [e, pow_two]
  refine add_mem (add_mem (Ideal.mul_mem_mul hA hX) (Ideal.mul_mem_mul hB hY)) ?_
  rw [← pow_two]
  exact Ideal.mul_mem_left _ _ hS

end ArithCoh.UniversalWeierstrass.PtY
