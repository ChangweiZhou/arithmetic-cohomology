import RequestProject.Mumford.UniversalWeierstrass.Omega
import RequestProject.Infrastructure.CotangentDetMap

/-!
# Equivariance of the invariant differential under changes of variables

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §18 and the committed receipt.

Let `C = (u, r, s, t)` be a change of variables and `W' = C • W` (Mathlib's convention
`x = u²x' + r`, `y = u³y' + u²s x' + t`). On the affine chart `O(D₊Z)_{W'}` there are two
presentations:
* `PZ W'`, by the coordinates `(x', y')` of `W'`, with equation `F_{W'}`;
* `PC C W`, by the coordinates `(x, y) = (u²x' + r, u³y' + u²s x' + t)` of `W`, with equation
  `F_W` (`PC_ker`: its kernel is exactly `(F_W)`).

`ηC = dx ∧ dy ⊗ F_W^∨` is the generator of `ω` written in the coordinates of `W`, the same
formula as `ηZ W`. **`eta_change`**: under the presentation-independent identification
`canonicalIso` of `ω`,

  `ηC ↦ u⁻¹ • ηZ W'`.

The proof applies `canonicalIso_map` to the substitution `σ : (x, y) ↦ (u²x' + r, u³y' + u²s x' + t)`:
* on `I/I²`, `σ(F_W) = u⁶ F_{W'}` (`σ_Fmv`);
* on `Ω ⊗ O`, the Jacobian determinant is `u⁵`.

So the factor is `u⁵ · u⁻⁶ = u⁻¹`. That is, `η` has weight one.
-/

noncomputable section

open Module MvPolynomial Algebra

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (C : WeierstrassCurve.VariableChange k)
  (W : WeierstrassCurve k)

/-! ### The substitution -/

/-- The coordinates of `W` in terms of those of `W' = C • W`. -/
def σval : Option Unit → MvPolynomial (Option Unit) k
  | none => MvPolynomial.C ((C.u : k) ^ 2) * X none + MvPolynomial.C C.r
  | some _ => MvPolynomial.C ((C.u : k) ^ 3) * X (some ()) +
      MvPolynomial.C (C.s * (C.u : k) ^ 2) * X none + MvPolynomial.C C.t

/-- The inverse substitution. -/
def σinvVal : Option Unit → MvPolynomial (Option Unit) k
  | none => MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 2) * (X none - MvPolynomial.C C.r)
  | some _ => MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 3) *
      (X (some ()) - MvPolynomial.C C.s * (X none - MvPolynomial.C C.r) - MvPolynomial.C C.t)

/-- **The substitution `σ`**, an automorphism of `k[x, y]`. -/
def σEquiv : MvPolynomial (Option Unit) k ≃ₐ[k] MvPolynomial (Option Unit) k :=
  AlgEquiv.ofAlgHom (aeval (σval C)) (aeval (σinvVal C))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have h : (C.u : k) * ((C.u⁻¹ : kˣ) : k) = 1 := Units.mul_inv C.u
      have hC : MvPolynomial.C (σ := Option Unit) (C.u : k) *
          MvPolynomial.C ((C.u⁻¹ : kˣ) : k) = 1 := by rw [← map_mul, h, map_one]
      rcases i with _ | ⟨⟨⟩⟩
      · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, σinvVal, map_mul, map_sub,
          algHom_C, σval, AlgHom.coe_id, id_eq, map_pow, map_add]
        simp only [MvPolynomial.algebraMap_eq]
        linear_combination (X none * (MvPolynomial.C (C.u : k) *
          MvPolynomial.C ((C.u⁻¹ : kˣ) : k) + 1)) * hC
      · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, σinvVal, map_mul, map_sub,
          algHom_C, σval, AlgHom.coe_id, id_eq, map_pow, map_add]
        simp only [MvPolynomial.algebraMap_eq]
        linear_combination (X (some ()) * ((MvPolynomial.C (C.u : k) *
          MvPolynomial.C ((C.u⁻¹ : kˣ) : k)) ^ 2 + MvPolynomial.C (C.u : k) *
          MvPolynomial.C ((C.u⁻¹ : kˣ) : k) + 1)) * hC)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      have h : ((C.u⁻¹ : kˣ) : k) * (C.u : k) = 1 := Units.inv_mul C.u
      have hC : MvPolynomial.C (σ := Option Unit) ((C.u⁻¹ : kˣ) : k) *
          MvPolynomial.C (C.u : k) = 1 := by rw [← map_mul, h, map_one]
      rcases i with _ | ⟨⟨⟩⟩
      · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, σinvVal, map_mul, map_sub,
          algHom_C, σval, AlgHom.coe_id, id_eq, map_pow, map_add]
        simp only [MvPolynomial.algebraMap_eq]
        linear_combination ((X none - MvPolynomial.C C.r) * (MvPolynomial.C ((C.u⁻¹ : kˣ) : k) *
          MvPolynomial.C (C.u : k) + 1)) * hC
      · simp only [AlgHom.coe_comp, Function.comp_apply, aeval_X, σinvVal, map_mul, map_sub,
          algHom_C, σval, AlgHom.coe_id, id_eq, map_pow, map_add]
        simp only [MvPolynomial.algebraMap_eq]
        linear_combination ((X (some ()) - MvPolynomial.C C.t) *
          ((MvPolynomial.C ((C.u⁻¹ : kˣ) : k) * MvPolynomial.C (C.u : k)) ^ 2 +
            MvPolynomial.C ((C.u⁻¹ : kˣ) : k) * MvPolynomial.C (C.u : k) + 1) -
          MvPolynomial.C C.s * (X none - MvPolynomial.C C.r) *
            (MvPolynomial.C ((C.u⁻¹ : kˣ) : k) * MvPolynomial.C (C.u : k)) ^ 2) * hC)

lemma σEquiv_apply (p : MvPolynomial (Option Unit) k) : σEquiv C p = aeval (σval C) p := rfl

/-- **`σ(F_W) = u⁶ F_{C • W}`.** -/
theorem σ_Fmv : σEquiv C (Fmv W) = MvPolynomial.C ((C.u : k) ^ 6) * Fmv (C • W) := by
  have e : ∀ (n : ℕ) (e : k), (C.u : k) ^ n * (((C.u⁻¹ : kˣ) : k) ^ n * e) = e := by
    intro n e
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have h1 := congrArg (MvPolynomial.C (σ := Option Unit))
    (show (C.u : k) * (C • W).a₁ = W.a₁ + 2 * C.s by
      have := e 1 (W.a₁ + 2 * C.s); simpa [WeierstrassCurve.variableChange_def] using this)
  have h2 := congrArg (MvPolynomial.C (σ := Option Unit))
    (show (C.u : k) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 from
      e 2 _)
  have h3 := congrArg (MvPolynomial.C (σ := Option Unit))
    (show (C.u : k) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t from e 3 _)
  have h4 := congrArg (MvPolynomial.C (σ := Option Unit))
    (show (C.u : k) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
      (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t from e 4 _)
  have h6 := congrArg (MvPolynomial.C (σ := Option Unit))
    (show (C.u : k) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
      C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ from e 6 _)
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat] at h1 h2 h3 h4 h6
  rw [σEquiv_apply]
  simp only [Fmv, map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, σval,
    MvPolynomial.algebraMap_eq]
  linear_combination
    (-(MvPolynomial.C (C.u : k) ^ 4 * X none ^ 2)) * h2 -
      MvPolynomial.C (C.u : k) ^ 2 * X none * h4 +
      MvPolynomial.C (C.u : k) ^ 5 * X none * X (some ()) * h1 - h6 +
      MvPolynomial.C (C.u : k) ^ 3 * X (some ()) * h3

/-! ### The presentation by the coordinates of `W` -/

lemma PC_surjective : Function.Surjective
    (aeval (R := k) fun i => aeval (PZ (C • W)).val (σval C i)) := by
  have : (aeval (R := k) fun i => aeval (PZ (C • W)).val (σval C i)) =
      (aeval (PZ (C • W)).val).comp (σEquiv C).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i; simp [σEquiv_apply]
  rw [this]
  exact (Generators.aeval_val_surjective (PZ (C • W))).comp (σEquiv C).surjective

/-- **The presentation of `O(D₊Z)_{C•W}` by the coordinates `(x, y)` of `W`.** -/
def PC : Generators k (ZRing (C • W)) (Option Unit) :=
  Generators.ofSurjective _ (PC_surjective C W)

lemma PC_aeval : aeval (R := k) (PC C W).val = (aeval (PZ (C • W)).val).comp (σEquiv C).toAlgHom := by
  apply MvPolynomial.algHom_ext; intro i; simp [PC, σEquiv_apply]

lemma PZ_ker' : RingHom.ker (aeval (R := k) (PZ (C • W)).val) = Ideal.span {Fmv (C • W)} := by
  have := adjoinRootPres_ker (zPoly (C • W))
  rw [eqnMv_zPoly] at this
  exact this

/-- **The kernel of `PC` is `(F_W)`.** -/
theorem PC_ker : (PC C W).toExtension.ker = Ideal.span {Fmv W} := by
  change RingHom.ker (aeval (R := k) (PC C W).val) = _
  have hcomp : ∀ p, aeval (R := k) (PC C W).val p = aeval (PZ (C • W)).val (σEquiv C p) := by
    intro p; rw [PC_aeval]; rfl
  ext p
  rw [RingHom.mem_ker, hcomp, ← RingHom.mem_ker, PZ_ker',
    Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  have hu : MvPolynomial.C (σ := Option Unit) ((C.u : k) ^ 6) *
      MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 6) = 1 := by
    rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(σEquiv C).symm a * MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 6), ?_⟩
    apply (σEquiv C).injective
    rw [← ha, map_mul, map_mul, AlgEquiv.apply_symm_apply, σ_Fmv,
      show σEquiv C (MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 6)) =
        MvPolynomial.C (((C.u⁻¹ : kˣ) : k) ^ 6) from AlgEquiv.commutes _ _]
    linear_combination (a * Fmv (C • W)) * hu
  · rintro ⟨a, rfl⟩
    refine ⟨σEquiv C a * MvPolynomial.C ((C.u : k) ^ 6), ?_⟩
    rw [map_mul, σ_Fmv]
    ring

lemma Fmv_mem_nonZeroDivisors : Fmv W ∈ nonZeroDivisors (MvPolynomial (Option Unit) k) := by
  have := eqnMv_mem_nonZeroDivisors (zPoly W) (zPoly_monic W)
  rwa [eqnMv_zPoly] at this

instance freePC : Module.Free (ZRing (C • W)) (PC C W).toExtension.Cotangent :=
  hypersurface_free (PC C W) (Fmv W) (PC_ker C W) (Fmv_mem_nonZeroDivisors W)
instance finitePC : Module.Finite (ZRing (C • W)) (PC C W).toExtension.Cotangent :=
  hypersurface_finite (PC C W) (Fmv W) (PC_ker C W) (Fmv_mem_nonZeroDivisors W)

lemma finrank_cotPC : finrank (ZRing (C • W)) (PC C W).toExtension.Cotangent = 1 := by
  rw [Module.finrank_eq_card_basis
    (hypersurfaceBasis (PC C W) (Fmv W) (PC_ker C W) (Fmv_mem_nonZeroDivisors W)),
    Fintype.card_fin]
lemma finrank_cspPC : finrank (ZRing (C • W)) (PC C W).toExtension.CotangentSpace = 2 := by
  rw [Module.finrank_eq_card_basis (PC C W).cotangentSpaceBasis]; rfl

/-- The basis `[F_W]` of `I/I²` of `PC`. -/
def ebC : Basis (Fin (finrank (ZRing (C • W)) (PC C W).toExtension.Cotangent)) (ZRing (C • W))
    (PC C W).toExtension.Cotangent :=
  (hypersurfaceBasis (PC C W) (Fmv W) (PC_ker C W) (Fmv_mem_nonZeroDivisors W)).reindex
    (finCongr (finrank_cotPC C W).symm)

/-- The basis `(dx, dy)` of `Ω ⊗ O` of `PC`. -/
def fbC : Basis (Fin (finrank (ZRing (C • W)) (PC C W).toExtension.CotangentSpace))
    (ZRing (C • W)) (PC C W).toExtension.CotangentSpace :=
  (PC C W).cotangentSpaceBasis.reindex (optFin.trans (finCongr (finrank_cspPC C W).symm))

/-- **`η` in the coordinates of `W`**: `dx ∧ dy ⊗ F_W^∨` on `O(D₊Z)_{C•W}`. -/
def ηC : cotangentDetLine (PC C W) := gen (ebC C W) (fbC C W)

/-! ### The morphism of presentations and its determinants -/

/-- `σ` as a morphism of presentations `PC → PZ (C • W)`. -/
def σhom : (PC C W).Hom (PZ (C • W)) where
  val := σval C
  aeval_val i := by simp [PC]; rfl

lemma ebC_apply (j) : ebC C W j = eqnCls (PC C W) (Fmv W) (PC_ker C W) := by
  simp [ebC]

lemma fbC_zero : fbC C W (Fin.cast (finrank_cspPC C W).symm 0) = (PC C W).cotangentSpaceBasis none := by
  simp [fbC, optFin]
lemma fbC_one : fbC C W (Fin.cast (finrank_cspPC C W).symm 1) =
    (PC C W).cotangentSpaceBasis (some ()) := by
  simp [fbC, optFin]

lemma ebZ'_eq (j) : ebZ (C • W) j = eqnCls (PZ (C • W)) (Fmv (C • W))
    (by rw [← eqnMv_zPoly]; exact adjoinRootPres_ker _) := by
  rw [ebZ_apply]
  congr 1 <;> simp [eqnMv_zPoly]

lemma mapU_eqnCls : mapU (PC C W) (PZ (C • W)) (σhom C W) (eqnCls (PC C W) (Fmv W) (PC_ker C W)) =
    ((C.u : k) ^ 6) • eqnCls (PZ (C • W)) (Fmv (C • W))
      (by rw [← eqnMv_zPoly]; exact adjoinRootPres_ker _) := by
  rw [eqnCls, eqnCls, mapU, Algebra.Extension.Cotangent.map_mk]
  have hm : (Fmv (C • W)) ∈ (PZ (C • W)).toExtension.ker := by
    rw [← eqnMv_zPoly, adjoinRootPres_ker]; exact Ideal.subset_span rfl
  have hval : (σhom C W).toExtensionHom.toAlgHom (Fmv W) =
      MvPolynomial.C ((C.u : k) ^ 6) * Fmv (C • W) + 0 * Fmv (C • W) := by
    rw [zero_mul, add_zero, ← σ_Fmv]
    rfl
  have key : ∀ (v w : (PZ (C • W)).toExtension.Ring) (hv : v ∈ (PZ (C • W)).toExtension.ker)
      (hw : w ∈ (PZ (C • W)).toExtension.ker), v = w →
      Algebra.Extension.Cotangent.mk (P := (PZ (C • W)).toExtension) ⟨v, hv⟩ =
        Algebra.Extension.Cotangent.mk ⟨w, hw⟩ := by
    rintro v w hv hw rfl; rfl
  rw [key _ _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hm)) hval,
    mk_mul_add (PZ (C • W)) _ _ _ _ hm hm, map_zero, zero_smul, add_zero]
  rw [Algebra.Generators.algebraMap_eq]
  erw [aeval_C]
  rw [algebraMap_smul]

lemma hEEC : finrank (ZRing (C • W)) (PZ (C • W)).toExtension.Cotangent =
    finrank (ZRing (C • W)) (PC C W).toExtension.Cotangent :=
  (finrank_cotZ (C • W)).trans (finrank_cotPC C W).symm

lemma hFFC : finrank (ZRing (C • W)) (PZ (C • W)).toExtension.CotangentSpace =
    finrank (ZRing (C • W)) (PC C W).toExtension.CotangentSpace :=
  (finrank_cspZ (C • W)).trans (finrank_cspPC C W).symm

lemma u_isUnit : IsUnit (algebraMap k (ZRing (C • W)) (C.u : k)) := C.u.isUnit.map _

/-- `σ(ebC)`, indexed like `ebZ`. -/
def vEC : Fin (finrank (ZRing (C • W)) (PZ (C • W)).toExtension.Cotangent) →
    (PZ (C • W)).toExtension.Cotangent :=
  fun j => mapU (PC C W) (PZ (C • W)) (σhom C W) (ebC C W (Fin.cast (hEEC C W) j))

lemma vEC_eq (j) : vEC C W j = (algebraMap k (ZRing (C • W)) ((C.u : k) ^ 6)) • ebZ (C • W) j := by
  rw [vEC, ebC_apply, mapU_eqnCls, ebZ'_eq, algebraMap_smul]

lemma det_vEC : (ebZ (C • W)).det (vEC C W) = algebraMap k _ ((C.u : k) ^ 6) := by
  have hc : finrank (ZRing (C • W)) (PZ (C • W)).toExtension.Cotangent = 1 := finrank_cotZ _
  have hv : vEC C W = (algebraMap k (ZRing (C • W)) ((C.u : k) ^ 6)) • ⇑(ebZ (C • W)) := by
    funext j; rw [vEC_eq]; rfl
  haveI : Unique (Fin (finrank (ZRing (C • W)) (PZ (C • W)).toExtension.Cotangent)) :=
    (finCongr hc).unique
  rw [hv, Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, Pi.smul_apply, map_smul,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

lemma mapV_x : mapV (PC C W) (PZ (C • W)) (σhom C W) ((PC C W).cotangentSpaceBasis none) =
    algebraMap k (ZRing (C • W)) ((C.u : k) ^ 2) • (PZ (C • W)).cotangentSpaceBasis none +
      (0 : ZRing (C • W)) • (PZ (C • W)).cotangentSpaceBasis (some ()) := by
  refine (PZ (C • W)).cotangentSpaceBasis.ext_elem fun r => ?_
  rw [Algebra.Generators.repr_CotangentSpaceMap]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self]
  rcases r with _ | ⟨⟨⟩⟩
  · simp [σhom, σval, MvPolynomial.pderiv_X, Algebra.smul_def]
  · simp [σhom, σval, MvPolynomial.pderiv_X, Algebra.smul_def]

lemma mapV_y : mapV (PC C W) (PZ (C • W)) (σhom C W) ((PC C W).cotangentSpaceBasis (some ())) =
    algebraMap k (ZRing (C • W)) (C.s * (C.u : k) ^ 2) • (PZ (C • W)).cotangentSpaceBasis none +
      algebraMap k (ZRing (C • W)) ((C.u : k) ^ 3) • (PZ (C • W)).cotangentSpaceBasis (some ()) := by
  refine (PZ (C • W)).cotangentSpaceBasis.ext_elem fun r => ?_
  rw [Algebra.Generators.repr_CotangentSpaceMap]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self]
  rcases r with _ | ⟨⟨⟩⟩
  · simp [σhom, σval, MvPolynomial.pderiv_X, Algebra.smul_def]
  · simp [σhom, σval, MvPolynomial.pderiv_X, Algebra.smul_def]

/-- `σ(fbC)`, indexed like `fbZ`. -/
def vFC : Fin (finrank (ZRing (C • W)) (PZ (C • W)).toExtension.CotangentSpace) →
    (PZ (C • W)).toExtension.CotangentSpace :=
  fun j => mapV (PC C W) (PZ (C • W)) (σhom C W) (fbC C W (Fin.cast (hFFC C W) j))

lemma det_vFC : (fbZ (C • W)).det (vFC C W) = algebraMap k _ ((C.u : k) ^ 5) := by
  let e : Fin (finrank (ZRing (C • W)) (PZ (C • W)).toExtension.CotangentSpace) ≃ Fin 2 :=
    finCongr (finrank_cspZ (C • W))
  have i0 : e.symm 0 = Fin.cast (finrank_cspZ (C • W)).symm 0 := rfl
  have i1 : e.symm 1 = Fin.cast (finrank_cspZ (C • W)).symm 1 := rfl
  have h0 : vFC C W (e.symm 0) =
      algebraMap k (ZRing (C • W)) ((C.u : k) ^ 2) • fbZ (C • W) (e.symm 0) +
        (0 : ZRing (C • W)) • fbZ (C • W) (e.symm 1) := by
    rw [vFC, show Fin.cast (hFFC C W) (e.symm 0) = Fin.cast (finrank_cspPC C W).symm 0 from
      Fin.ext rfl, fbC_zero, mapV_x, i0, i1, fbZ_zero, fbZ_one]
  have h1 : vFC C W (e.symm 1) =
      algebraMap k (ZRing (C • W)) (C.s * (C.u : k) ^ 2) • fbZ (C • W) (e.symm 0) +
        algebraMap k (ZRing (C • W)) ((C.u : k) ^ 3) • fbZ (C • W) (e.symm 1) := by
    rw [vFC, show Fin.cast (hFFC C W) (e.symm 1) = Fin.cast (finrank_cspPC C W).symm 1 from
      Fin.ext rfl, fbC_one, mapV_y, i0, i1, fbZ_zero, fbZ_one]
  rw [det_two_of (fbZ (C • W)) e (vFC C W) _ _ _ _ h0 h1]
  simp only [map_pow, map_mul, zero_mul, sub_zero]
  ring

lemma bijective_of_det {M N : Type*} [AddCommGroup M] [Module (ZRing (C • W)) M]
    [AddCommGroup N] [Module (ZRing (C • W)) N] (f : M →ₗ[ZRing (C • W)] N)
    (bM : Basis (Fin (finrank (ZRing (C • W)) N)) (ZRing (C • W)) M)
    (bN : Basis (Fin (finrank (ZRing (C • W)) N)) (ZRing (C • W)) N)
    (h : IsUnit (bN.det (f ∘ bM))) : Function.Bijective f := by
  have hb := (Basis.is_basis_iff_det bN (v := f ∘ bM)).mpr h
  constructor
  · exact injective_of_basis_linearIndependent bM f hb.1
  · intro y
    have hy : y ∈ Submodule.span (ZRing (C • W)) (Set.range (f ∘ bM)) := by rw [hb.2]; trivial
    have hle : Submodule.span (ZRing (C • W)) (Set.range (f ∘ bM)) ≤ LinearMap.range f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    exact hle hy

lemma mapU_bijectiveC : Function.Bijective (mapU (PC C W) (PZ (C • W)) (σhom C W)) := by
  refine bijective_of_det C W _ ((ebC C W).reindex (finCongr (hEEC C W).symm)) (ebZ (C • W)) ?_
  have : ⇑(mapU (PC C W) (PZ (C • W)) (σhom C W)) ∘
      ⇑((ebC C W).reindex (finCongr (hEEC C W).symm)) = vEC C W := by
    funext j
    simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, Equiv.symm_symm,
      finCongr_apply, vEC]
  rw [this, det_vEC]
  exact (C.u.isUnit.pow 6).map _

lemma mapV_bijectiveC : Function.Bijective (mapV (PC C W) (PZ (C • W)) (σhom C W)) := by
  refine bijective_of_det C W _ ((fbC C W).reindex (finCongr (hFFC C W).symm)) (fbZ (C • W)) ?_
  have : ⇑(mapV (PC C W) (PZ (C • W)) (σhom C W)) ∘
      ⇑((fbC C W).reindex (finCongr (hFFC C W).symm)) = vFC C W := by
    funext j
    simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, Equiv.symm_symm,
      finCongr_apply, vFC]
  rw [this, det_vFC]
  exact (C.u.isUnit.pow 5).map _

/-- **Equivariance of `η` (weight one).** Under the presentation-independent identification of
`ω` on `O(D₊Z)_{C•W}`, the generator `dx ∧ dy ⊗ F_W^∨` written in the coordinates of `W` is
`u⁻¹` times the generator `dx' ∧ dy' ⊗ F_{C•W}^∨` written in the coordinates of `C • W`. -/
theorem eta_change :
    canonicalIso (PC C W) (PZ (C • W)) (ηC C W) =
      algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k) • ηZ (C • W) := by
  rw [ηC, canonicalIso_map (PC C W) (PZ (C • W)) (σhom C W) (mapU_bijectiveC C W)
    (mapV_bijectiveC C W)]
  set uE := LinearEquiv.ofBijective _ (mapU_bijectiveC C W)
  set vE' := LinearEquiv.ofBijective _ (mapV_bijectiveC C W)
  have hU : ⇑(mapBasis uE (ebC C W)) = vEC C W := by
    funext j; rw [mapBasis_apply]; rfl
  have hV : ⇑(mapBasis vE' (fbC C W)) = vFC C W := by
    funext j; rw [mapBasis_apply]; rfl
  have dU : (ebZ (C • W)).det (mapBasis uE (ebC C W)) = algebraMap k _ ((C.u : k) ^ 6) := by
    rw [hU, det_vEC]
  have dV : (fbZ (C • W)).det (mapBasis vE' (fbC C W)) = algebraMap k _ ((C.u : k) ^ 5) := by
    rw [hV, det_vFC]
  have hst : algebraMap k (ZRing (C • W)) (C.u : k) *
      algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have dU' : (mapBasis uE (ebC C W)).det (ebZ (C • W)) =
      algebraMap k _ (((C.u⁻¹ : kˣ) : k) ^ 6) := by
    have h := Basis_det_mul_det (ebZ (C • W)) (mapBasis uE (ebC C W))
    rw [dU] at h
    simp only [map_pow] at h ⊢
    linear_combination (algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k) ^ 6) * h -
      ((mapBasis uE (ebC C W)).det (ebZ (C • W))) *
        ((algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 0 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 1 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 2 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 3 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 4 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 5) * hst
  rw [gen_change (ebZ (C • W)) (mapBasis uE (ebC C W)) (fbZ (C • W)) (mapBasis vE' (fbC C W)),
    dV, dU', ηZ]
  congr 1
  simp only [map_pow]
  linear_combination (algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) *
    ((algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 0 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 1 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 2 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 3 + (algebraMap k (ZRing (C • W)) (C.u : k) * algebraMap k (ZRing (C • W)) ((C.u⁻¹ : kˣ) : k)) ^ 4) * hst

end ArithCoh.UniversalWeierstrass
