import RequestProject.Mumford.UniversalWeierstrass.Var2
import RequestProject.Infrastructure.DetSES
import RequestProject.Infrastructure.DetLineBC

/-!
# Adjunction at the zero section: `ω|_O ≅ I_O/I_O²`, and the generator `t₀` of `𝒪(O)|_O`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

Write `ψ_O = I_O/I_O²` for the conormal line of `O`.
* `derivO : Ω_P ⊗ O → ψ_O`, `dX_i ↦ [X_i − X_i(O)]`, is the derivative at `O`.
  `derivO_cotangentComplex`: it kills `d(I/I²)`.
* `adjO : O_O ⊗ ω ⟶ ψ_O` composes two maps:
  - the base-change isomorphism of determinant lines (`iotaBCEquiv`, I1);
  - the determinant of the conormal sequence `0 → O_O ⊗ I/I² → O_O ⊗ Ω_P → ψ_O → 0`
    (`detCoker`, which is independent of the adapted bases).
  `adjO_ηY : adjO(η_Y|_O) = [x']`.
* `opair : 𝒪(O)|_O × ψ_O → k`, `([h], [g]) ↦ (h·g)(O)` (`opair_mk`).
* **`t₀_dual`**: `opair(t₀, adjO(η_Y|_O)) = 1`. So `t₀ = [x²/y]`, the element used in `fibreIso`,
  is the dual of `η_Y|_O` under adjunction.
-/

open Polynomial Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The conormal line `ψ_O = I_O/I_O²` -/

/-- `ψ_O = I_O/I_O²`. -/
abbrev ψO := (IO W).Cotangent

/-- `[x'] ∈ ψ_O`. -/
def xpCot : ψO W := (IO W).toCotangent ⟨xp W, xp_mem_IO W⟩

/-- `[z] ∈ ψ_O`. -/
def zCot : ψO W := (IO W).toCotangent ⟨zY W, zY_mem_IO W⟩

lemma zCot_eq_zero : zCot W = 0 := by
  rw [zCot, Ideal.toCotangent_eq_zero]
  exact Ideal.pow_le_pow_right (by norm_num) (zY_mem_IO_pow_three W)

/-! ### The derivative at `O` -/

/-- **The derivative at `O`**, `dX_i ↦ [X_i − X_i(O)]`. -/
def derivO : (PY W).toExtension.CotangentSpace →ₗ[YRing W] ψO W :=
  (PY W).cotangentSpaceBasis.constr (YRing W) fun i => Option.elim i (xpCot W) fun _ => zCot W

lemma derivO_none : derivO W ((PY W).cotangentSpaceBasis none) = xpCot W := by
  simp [derivO, Basis.constr_basis]

lemma derivO_some : derivO W ((PY W).cotangentSpaceBasis (some ())) = 0 := by
  simp [derivO, Basis.constr_basis, zCot_eq_zero]

lemma PY_val_none : (PY W).val none = xp W := rfl
lemma PY_val_some : (PY W).val (some ()) = zY W := rfl

lemma aeval_Gmv : MvPolynomial.aeval (PY W).val (Gmv W) = 0 := by
  have h := ArithCoh.Infrastructure.eqn_mem_ker (PY W) (eqnMv (yPoly W)) (adjoinRootPres_ker _)
  rw [eqnMv_yPoly] at h
  exact h

lemma pderiv_none_Gmv : MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv none (Gmv W)) =
    3 * xp W ^ 2 + 2 * algebraMap k _ W.a₂ * zY W * xp W + algebraMap k _ W.a₄ * zY W ^ 2 -
      algebraMap k _ W.a₁ * zY W := by
  simp [Gmv, MvPolynomial.pderiv_X, PY_val_none, PY_val_some]
  ring

lemma pderiv_some_Gmv : MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W)) =
    algebraMap k _ W.a₂ * xp W ^ 2 + 2 * algebraMap k _ W.a₄ * zY W * xp W -
      algebraMap k _ W.a₁ * xp W + 3 * algebraMap k _ W.a₆ * zY W ^ 2 -
      2 * algebraMap k _ W.a₃ * zY W - 1 := by
  simp [Gmv, MvPolynomial.pderiv_X, PY_val_none, PY_val_some]
  ring

/-- The class of the equation `[G] ∈ I/I²`. -/
abbrev Gcls : (PY W).toExtension.Cotangent :=
  eqnCls (PY W) (eqnMv (yPoly W)) (adjoinRootPres_ker (yPoly W))

lemma cotangentComplex_Gcls :
    (PY W).toExtension.cotangentComplex (Gcls W) =
      MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv none (Gmv W)) •
          (PY W).cotangentSpaceBasis none +
        MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W)) •
          (PY W).cotangentSpaceBasis (some ()) := by
  conv_lhs => rw [← (PY W).cotangentSpaceBasis.sum_repr ((PY W).toExtension.cotangentComplex _)]
  rw [Fintype.sum_option, Fintype.sum_unique]
  simp only [Gcls, eqnCls, Algebra.Extension.cotangentComplex_mk,
    Algebra.Generators.cotangentSpaceBasis_repr_one_tmul, eqnMv_yPoly]

/-- **The derivative at `O` kills `d(I/I²)`**: the conormal sequence is a complex. -/
theorem derivO_cotangentComplex :
    derivO W ∘ₗ (PY W).toExtension.cotangentComplex = 0 := by
  refine (ebY W).ext fun i => ?_
  rw [ebY_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  change derivO W ((PY W).toExtension.cotangentComplex (Gcls W)) = 0
  rw [cotangentComplex_Gcls, map_add, map_smul, map_smul, derivO_none, derivO_some, smul_zero,
    add_zero, xpCot, ← map_smul, Ideal.toCotangent_eq_zero]
  -- `x' · ∂G/∂x' ≡ −z · ∂G/∂z + z(a₁x' + a₃z + 2) ≡ 0 mod I_O²`
  have hG := aeval_Gmv W
  simp only [Gmv, map_add, map_mul, map_pow, map_sub, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, PY_val_none, PY_val_some] at hG
  have hz2 : zY W ∈ IO W ^ 2 := Ideal.pow_le_pow_right (by norm_num) (zY_mem_IO_pow_three W)
  have key : (MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv none (Gmv W))) * xp W =
      zY W * (algebraMap k _ W.a₁ * xp W + algebraMap k _ W.a₃ * zY W + 2) -
        zY W * MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W)) := by
    rw [pderiv_none_Gmv, pderiv_some_Gmv]
    linear_combination 3 * hG
  change (MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv none (Gmv W))) * xp W ∈ IO W ^ 2
  rw [key]
  exact sub_mem (Ideal.mul_mem_right _ _ hz2) (Ideal.mul_mem_right _ _ hz2)

/-! ### Base change to `O` -/

/-- `O_O = O(D₊Y)/I_O`. -/
abbrev RO := YRing W ⧸ IO W

lemma IO_ne_top : IO W ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, IO, RingHom.mem_ker, map_one]; exact one_ne_zero

instance : Nontrivial (RO W) := Ideal.Quotient.nontrivial_iff.mpr (IO_ne_top W)

/-- The splitting of `M → O_O ⊗ M` with no complement: `O_O ⊗ M` is spanned by `1 ⊗ M`. -/
def splitO (M : Type*) [AddCommGroup M] [Module (YRing W) M] :
    SplitBC (RO W) (TensorProduct.mk (YRing W) (RO W) M 1) 0 where
  ℓ := Fin.elim0
  π := 0
  π_u _ := rfl
  π_ℓ j := j.elim0
  ker x hx0 := by
    clear hx0
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul c m =>
      have : c ⊗ₜ[YRing W] m = c • ((1 : RO W) ⊗ₜ[YRing W] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  indep b := by
    have := (b.baseChange (RO W)).linearIndependent
    convert this using 1
    funext i
    simp [Basis.baseChange_apply]

/-- The base-changed complex `O_O ⊗ (I/I² → Ω_P ⊗ O)`. -/
def dO : (RO W ⊗[YRing W] (PY W).toExtension.Cotangent) →ₗ[RO W]
    (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) :=
  LinearMap.baseChange (RO W) (PY W).toExtension.cotangentComplex

/-- The complement datum for base change to `O` (no complement needed). -/
def complementO : ComplementBC (TensorProduct.mk (YRing W) (RO W) _ 1)
    (TensorProduct.mk (YRing W) (RO W) _ 1) (dO W) 0 where
  sE := splitO W _
  sF := splitO W _
  ℓ_eq j := j.elim0
  π_d _ := rfl

lemma hasComplementO : HasComplementBC (TensorProduct.mk (YRing W) (RO W)
    (PY W).toExtension.Cotangent 1) (TensorProduct.mk (YRing W) (RO W) _ 1) (dO W) :=
  ⟨0, ⟨complementO W⟩⟩

/-- **`O_O ⊗ ω ≅ det(O_O ⊗ Ω_P) ⊗ det(O_O ⊗ I/I²)^∨`** (base change of `det`, I1). -/
def iotaO : RO W ⊗[YRing W] ωY W ≃ₗ[RO W]
    DetLine (RO W) (RO W ⊗[YRing W] (PY W).toExtension.Cotangent)
      (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) :=
  iotaBCEquiv (hasComplementO W)

lemma finrank_EO : finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.Cotangent) = 1 := by
  rw [Module.finrank_baseChange, finrank_cotY]

lemma finrank_FO : finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) = 2 := by
  rw [Module.finrank_baseChange, finrank_cspY]

/-- The derivative at `O`, base-changed. -/
def pO : (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) →ₗ[RO W] ψO W :=
  LinearMap.liftBaseChange (RO W) (derivO W)

lemma pO_dO : pO W ∘ₗ dO W = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    rw [LinearMap.comp_apply, dO, LinearMap.baseChange_tmul, pO, LinearMap.liftBaseChange_tmul,
      show derivO W ((PY W).toExtension.cotangentComplex m) = 0 from
        LinearMap.congr_fun (derivO_cotangentComplex W) m, smul_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, hx, hy]; simp

/-! ### The adapted bases at `O` -/

lemma top_apply_zero {N M : Type*} [AddCommGroup N] [Module (YRing W) N] [AddCommGroup M]
    [Module (RO W) M] [Module (YRing W) M] [IsScalarTower (YRing W) (RO W) M]
    {u : N →ₗ[YRing W] M} (s : SplitBC (RO W) u 0)
    (b : Basis (Fin (finrank (YRing W) N)) (YRing W) N) (i : Fin (finrank (RO W) M)) :
    s.top b i = u (b (Fin.cast (by have := s.finrank_eq b; omega) i)) := by
  rw [SplitBC.top_apply, Fin.append_right_nil _ _ rfl]
  rfl

/-- The basis `1 ⊗ [G]` of `O_O ⊗ I/I²`. -/
def eA : Basis (Fin (finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.Cotangent))) (RO W)
    (RO W ⊗[YRing W] (PY W).toExtension.Cotangent) := (complementO W).sE.top (ebY W)

/-- The basis `(1 ⊗ dx', 1 ⊗ dz)` of `O_O ⊗ Ω_P`. -/
def fb0 : Basis (Fin (finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace))) (RO W)
    (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) := (complementO W).sF.top (fbY W)

lemma eA_apply (i) : eA W i = (1 : RO W) ⊗ₜ Gcls W := by
  rw [eA, top_apply_zero, ebY_apply]; rfl

lemma fb0_zero : fb0 W (iF0 (finrank_FO W)) = (1 : RO W) ⊗ₜ (PY W).cotangentSpaceBasis none := by
  rw [fb0, top_apply_zero]
  show (TensorProduct.mk (YRing W) (RO W) _ 1) (fbY W (Fin.cast (finrank_cspY W).symm 0)) = _
  rw [fbY_zero]; rfl

lemma fb0_one : fb0 W (iF1 (finrank_FO W)) =
    (1 : RO W) ⊗ₜ (PY W).cotangentSpaceBasis (some ()) := by
  rw [fb0, top_apply_zero]
  show (TensorProduct.mk (YRing W) (RO W) _ 1) (fbY W (Fin.cast (finrank_cspY W).symm 1)) = _
  rw [fbY_one]; rfl

lemma iF0_ne_iF1 : iF0 (finrank_FO W) ≠ iF1 (finrank_FO W) := by
  intro h; have := congrArg Fin.val h; simp [iF0, iF1] at this

/-- The adapted basis `(d(1 ⊗ [G]), 1 ⊗ dx') = (−1 ⊗ dz, 1 ⊗ dx')`. -/
def fbA : Basis (Fin (finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace))) (RO W)
    (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace) :=
  ((fb0 W).reindex (Equiv.swap (iF0 (finrank_FO W)) (iF1 (finrank_FO W)))).unitsSMul
    fun i => if i = iF0 (finrank_FO W) then -1 else 1

lemma fbA_zero : fbA W (iF0 (finrank_FO W)) = -fb0 W (iF1 (finrank_FO W)) := by
  rw [fbA, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    if_pos rfl]
  simp

lemma fbA_one : fbA W (iF1 (finrank_FO W)) = fb0 W (iF0 (finrank_FO W)) := by
  rw [fbA, Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
    if_neg (iF0_ne_iF1 W).symm]
  simp

lemma mk_pderiv_none : Ideal.Quotient.mk (IO W)
    (MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv none (Gmv W))) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, IO, RingHom.mem_ker, pderiv_none_Gmv]
  simp [zeroSectionHom_xp, zeroSectionHom_zY]

lemma mk_pderiv_some : Ideal.Quotient.mk (IO W)
    (MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W))) = -1 := by
  rw [← map_one (Ideal.Quotient.mk (IO W)), ← map_neg, Ideal.Quotient.eq, IO, RingHom.mem_ker,
    pderiv_some_Gmv]
  simp [zeroSectionHom_xp, zeroSectionHom_zY]

/-- **The adapted pair**: `fbA₀ = d(eA₀)`. -/
lemma adapted_A : fbA W (iF0 (finrank_FO W)) = dO W (eA W (iE (finrank_EO W))) := by
  rw [fbA_zero, fb0_one, eA_apply, dO, LinearMap.baseChange_tmul, cotangentComplex_Gcls,
    TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have hs : ∀ (a : YRing W) (x : (PY W).toExtension.CotangentSpace),
      a • ((1 : RO W) ⊗ₜ[YRing W] x) = Ideal.Quotient.mk (IO W) a • ((1 : RO W) ⊗ₜ[YRing W] x) :=
    fun a x => rfl
  rw [hs, hs, mk_pderiv_none, mk_pderiv_some]
  simp

/-! ### The adjunction map -/

/-- **Adjunction at `O`**: `O_O ⊗ ω → ψ_O`. It is the base change of `det` followed by the
determinant of the conormal sequence `0 → O_O ⊗ I/I² → O_O ⊗ Ω_P → ψ_O → 0`. -/
def adjO : RO W ⊗[YRing W] ωY W →ₗ[RO W] ψO W :=
  detCoker (pO W) (finrank_FO W) (eA W) (fbA W) ∘ₗ (iotaO W).toLinearMap

/-- `adjO` is independent of the adapted bases (`detCoker_gen`, `iotaBCEquiv_tmul`). -/
theorem adjO_gen (e₂ : Basis (Fin (finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.Cotangent)))
      (RO W) (RO W ⊗[YRing W] (PY W).toExtension.Cotangent))
    (fb₂ : Basis (Fin (finrank (RO W) (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace)))
      (RO W) (RO W ⊗[YRing W] (PY W).toExtension.CotangentSpace))
    (ha₂ : fb₂ (iF0 (finrank_FO W)) = dO W (e₂ (iE (finrank_EO W)))) :
    detCoker (pO W) (finrank_FO W) (eA W) (fbA W) (gen e₂ fb₂) = pO W (fb₂ (iF1 (finrank_FO W))) :=
  detCoker_gen (dO W) (pO W) (pO_dO W) (finrank_EO W) (finrank_FO W) (eA W) (fbA W) (adapted_A W)
    e₂ fb₂ ha₂

lemma fbA_det_fb0 : (fbA W).det (fb0 W) = 1 := by
  rw [det_rank_two (finrank_FO W)]
  simp only [show Fin.cast (finrank_FO W).symm 0 = iF0 (finrank_FO W) from rfl,
    show Fin.cast (finrank_FO W).symm 1 = iF1 (finrank_FO W) from rfl]
  have h0 : fb0 W (iF0 (finrank_FO W)) = fbA W (iF1 (finrank_FO W)) := (fbA_one W).symm
  have h1 : fb0 W (iF1 (finrank_FO W)) = -fbA W (iF0 (finrank_FO W)) := by
    rw [fbA_zero, neg_neg]
  rw [h0, h1, map_neg, Basis.repr_self, Basis.repr_self]
  simp [Finsupp.single_apply, iF0_ne_iF1, (iF0_ne_iF1 W).symm]

/-- **`adjO(η_Y|_O) = [x']`.** -/
theorem adjO_ηY : adjO W ((1 : RO W) ⊗ₜ ηY W) = xpCot W := by
  rw [adjO, LinearMap.comp_apply, LinearEquiv.coe_coe, iotaO,
    show ηY W = gen (ebY W) (fbY W) from rfl, iotaBCEquiv_tmul (hasComplementO W) (complementO W) (ebY W) (fbY W)]
  rw [show (complementO W).sE.top (ebY W) = eA W from rfl,
    show (complementO W).sF.top (fbY W) = fb0 W from rfl,
    gen_change (eA W) (eA W) (fbA W) (fb0 W), map_smul, Basis.det_self, mul_one, fbA_det_fb0,
    one_smul, adjO_gen W (eA W) (fbA W) (adapted_A W), fbA_one, fb0_zero, pO,
    LinearMap.liftBaseChange_tmul, one_smul, derivO_none]

/-! ### The pairing `𝒪(O)|_O × ψ_O → k` and the dual of `η_Y|_O` -/

/-- The coefficient of weight `−1`. -/
def ψcoordRaw : IO W →ₗ[k] k where
  toFun g := (ovBasis W).repr (resY W g) (wtIdx (-1))
  map_add' a b := by simp
  map_smul' c a := by simp

lemma ψcoordRaw_eq_zero (g : IO W) (hg : (g : YRing W) ∈ IO W ^ 2) : ψcoordRaw W g = 0 :=
  mem_Fil.mp ((mem_IO_pow_iff W 2 g).mp hg) _ (by rw [wt_wtIdx]; norm_num)

/-- The coordinate of `ψ_O` (coefficient of `x'`). -/
def ψcoord : ψO W →ₗ[k] k :=
  (Submodule.liftQ (((IO W) • ⊤ : Submodule (YRing W) (IO W)).restrictScalars k) (ψcoordRaw W)
    (by
      intro g hg
      rw [Submodule.restrictScalars_mem] at hg
      have : (IO W).toCotangent g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
      rw [Ideal.toCotangent_eq_zero] at this
      exact ψcoordRaw_eq_zero W g this)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.toLinearMap

lemma ψcoord_mk (g : IO W) : ψcoord W ((IO W).toCotangent g) = ψcoordRaw W g := rfl

/-- **The pairing** `𝒪(O)|_O × ψ_O → k`. -/
def opair (t : TO W) (w : ψO W) : k := qCoeff W 0 t * ψcoord W w

/-- **The pairing is "multiply and evaluate at `O`"**: `([h], [g]) ↦ (h · g)(O)` for all local
sections `h` of `𝒪(O)` and `g` of `I_O`. -/
theorem opair_mk (h : Mtw W 1) (g : IO W) :
    opair W (Submodule.Quotient.mk h) ((IO W).toCotangent g) = lc W 0 (h * resY W g) := by
  rw [opair, qCoeff_mk, ψcoord_mk]
  have hF : (h : OvRing W) ∈ Fil W ((1 : ℕ) : ℤ) := (Mtw_eq_Fil (W := W) 1) ▸ h.2
  have hG := resY_mem_Fil_neg_one (W := W) g.2
  have := lc_mul hF hG
  rw [show ((1 : ℕ) : ℤ) + -1 = 0 by norm_num] at this
  rw [this]
  push_cast
  rfl

/-- **`t₀ = [x²/y]` is dual to `η_Y|_O`** under adjunction and the pairing. -/
theorem t₀_dual : opair W (t₀ W) (adjO W ((1 : RO W) ⊗ₜ ηY W)) = 1 := by
  rw [adjO_ηY, t₀, qGen, xpCot, opair_mk, resY_xp]
  have h1 := basis_mem_Fil (W := W) (wtIdx ((0 : ℕ) + 1 : ℤ)) le_rfl
  have h2 := basis_mem_Fil (W := W) ((-1 : ℤ), (1 : Fin 3)) le_rfl
  rw [wt_wtIdx] at h1
  have := lc_mul h1 h2
  rw [show ((0 : ℕ) : ℤ) + 1 + wt ((-1 : ℤ), (1 : Fin 3)) = 0 by simp [wt]] at this
  simp only [Submodule.coe_mk]
  rw [this, lc_basis, show lc W ((0 : ℕ) + 1 : ℤ) (ovBasis W (wtIdx ((0 : ℕ) + 1 : ℤ))) = 1 by
    have := lc_basis (W := W) (wtIdx ((0 : ℕ) + 1 : ℤ)); rwa [wt_wtIdx] at this, one_mul]

end ArithCoh.UniversalWeierstrass
