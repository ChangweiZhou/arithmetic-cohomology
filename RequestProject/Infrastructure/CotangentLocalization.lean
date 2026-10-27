import RequestProject.Infrastructure.DetLineBC
import RequestProject.Infrastructure.CotangentDet
import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway

/-!
# The determinant of the cotangent complex under localisation

General infrastructure. Let `R → S → T` be a tower of commutative rings with `T` the
localisation of `S` away from `g`, and let `P` be a presentation of `S` over `R`. Mathlib's
canonical presentation `locPres T g P = (localizationAway T g).comp P` of `T` has one more variable
`Y` and one more relation `g̃ Y − 1`.

`locComplement` is the complement of the induced map of naive cotangent complexes over
`S → T`:
* its vector is the class `[g̃ Y − 1]`;
* its `E`-coordinate is Mathlib's splitting `J/J² ≃ T ⊗ I/I² × K/K²`
  (`cotangentCompLocalizationAwayEquiv`);
* its `F`-coordinate is `g⁻¹ · (dY-coordinate)`.

This gives
* `locIso : T ⊗[S] cotangentDetLine P ≃ₗ[T] cotangentDetLine (locPres T g P)`, the base-change
  isomorphism of the determinant of the cotangent complex along a localisation;
* `locIso_tmul`: its value on any generator, for every choice of complement.
-/

noncomputable section

open Module MvPolynomial Algebra TensorProduct

namespace ArithCoh.Infrastructure

/-! ### Two general criteria for `SplitBC` -/

section Criteria

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
variable {N M : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B' M]
  [Module B M] [IsScalarTower B B' M]

lemma linearIndependent_of_liftBaseChange_injective (u : N →ₗ[B] M)
    (hu : Function.Injective (u.liftBaseChange B')) {a : ℕ} (b : Basis (Fin a) B N) :
    LinearIndependent B' (u ∘ b) := by
  have : (u ∘ b) = (u.liftBaseChange B') ∘ (b.baseChange B') := by
    funext i
    simp [Basis.baseChange_apply, LinearMap.liftBaseChange_tmul]
  rw [this]
  exact (b.baseChange B').linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hu)

lemma range_liftBaseChange_le (u : N →ₗ[B] M) :
    LinearMap.range (u.liftBaseChange B') ≤ Submodule.span B' (Set.range u) := by
  rintro _ ⟨a, rfl⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul t y =>
    rw [LinearMap.liftBaseChange_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

lemma injective_of_basis_linearIndependent {X : Type*} [AddCommGroup X] [Module B' X]
    {ι : Type*} (b : Basis ι B' X) (f : X →ₗ[B'] M) (hf : LinearIndependent B' (f ∘ b)) :
    Function.Injective f := by
  have : f = Finsupp.linearCombination B' (f ∘ b) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun i => ?_
    simp
  rw [this, LinearMap.coe_comp]
  exact Function.Injective.comp (show Function.Injective _ from hf) b.repr.injective

/-- `∂_t` kills polynomials in the variables `e(ι)` when `t ∉ e(ι)`. -/
lemma pderiv_rename_out {R : Type*} [CommRing R] {σ τ : Type*} [DecidableEq τ] (e : σ → τ) (p : MvPolynomial σ R) (t : τ)
    (ht : t ∉ Set.range e) : pderiv t (rename e p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, rename_X, hp, pderiv_X, Pi.single_apply,
      if_neg (fun h => ht ⟨i, h⟩)]
    simp

/-- A linear map vanishing on `u(N)` is determined by its values on the complement. -/
lemma SplitBC.eq_of_vanish {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    {N M W : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B' M]
    [Module B M] [IsScalarTower B B' M] [AddCommGroup W] [Module B' W]
    {u : N →ₗ[B] M} {m : ℕ} (s : SplitBC B' u m) (ψ : M →ₗ[B'] W) (hψ : ∀ y, ψ (u y) = 0)
    (x : M) : ψ x = ∑ k, s.π x k • ψ (s.ℓ k) := by
  have hx : s.π (x - ∑ k, s.π x k • s.ℓ k) = 0 := by
    funext j
    simp [map_sub, map_sum, map_smul, s.π_ℓ, Pi.single_apply]
  have h0 : ψ (x - ∑ k, s.π x k • s.ℓ k) = 0 := by
    have hmem := s.ker _ hx
    refine Submodule.span_induction (p := fun z _ => ψ z = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨y, rfl⟩; exact hψ y
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, map_sum]
  simp [map_smul]

end Criteria

section Localization

variable {R S : Type*} (T : Type*) {ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (g : S)
  [IsLocalization.Away g T] (P : Generators R S ι) (f : P.Ring) (hf : aeval P.val f = g)

/-- **The localised presentation** of `T = S[1/g]`: Mathlib's `(localizationAway T g).comp P`. -/
abbrev locPres : Generators R T (Unit ⊕ ι) := (Generators.localizationAway T g).comp P

/-- `u : I/I² → J/J²`. -/
abbrev locU := Extension.Cotangent.map ((Generators.localizationAway T g).toComp P).toExtensionHom
/-- `v : Ω_P ⊗ S → Ω_{P[Y]} ⊗ T`. -/
abbrev locV :=
  Extension.CotangentSpace.map ((Generators.localizationAway T g).toComp P).toExtensionHom

/-- The new relation `g̃ Y − 1`. -/
def locRel : (locPres T g P).Ring := rename Sum.inr f * X (Sum.inl ()) - 1

include hf in
lemma locRel_mem : locRel T g P f ∈ (locPres T g P).toExtension.ker := by
  rw [Extension.ker, RingHom.mem_ker, locRel]
  simp only [Generators.toExtension_Ring, Generators.algebraMap_eq]
  change aeval (locPres T g P).val _ = 0
  simp only [map_sub, map_mul, aeval_rename, aeval_X, map_one, Generators.comp_val,
    Sum.elim_inl]
  rw [show (locPres T g P).val ∘ Sum.inr = algebraMap S T ∘ P.val from rfl, show aeval (algebraMap S T ∘ P.val) f = algebraMap S T g by
    conv_rhs => rw [← hf]
    rw [map_aeval, aeval_def, coe_eval₂Hom, ← IsScalarTower.algebraMap_eq, Function.comp_def]]
  rw [Generators.localizationAway_val, IsLocalization.Away.mul_invSelf, sub_self]

/-- The class `[g̃ Y − 1] ∈ J/J²`. -/
def locCls : (locPres T g P).toExtension.Cotangent :=
  Extension.Cotangent.mk ⟨locRel T g P f, locRel_mem T g P f hf⟩

lemma map_ofComp_locCls :
    Extension.Cotangent.map ((Generators.localizationAway T g).ofComp P).toExtensionHom
      (locCls T g P f hf) = Generators.cMulXSubOneCotangent T g := by
  rw [locCls, Extension.Cotangent.map_mk]
  congr 2
  simp only [locRel]
  rw [Generators.Hom.toExtensionHom_toAlgHom_apply, map_sub, map_mul,
    Generators.toAlgHom_ofComp_rename, Generators.Hom.toAlgHom_X, map_one]
  simp only [Generators.ofComp_val, Sum.elim_inl]
  rw [Generators.algebraMap_eq]
  exact congrArg (fun a => C a * X () - 1) hf

variable [Finite ι]

/-- Mathlib's splitting `J/J² ≃ T ⊗ I/I² × K/K²`. -/
abbrev locEquiv := Generators.cotangentCompLocalizationAwayEquiv g P (map_ofComp_locCls T g P f hf)

/-- The `[g̃Y − 1]`-coordinate on `J/J²`. -/
def locCoordE : (locPres T g P).toExtension.Cotangent →ₗ[T] (Fin 1 → T) :=
  LinearMap.pi fun _ => (Generators.basisCotangentAway T g).coord () ∘ₗ
    LinearMap.snd T _ _ ∘ₗ (locEquiv T g P f hf).toLinearMap

lemma locEquiv_locU (y : P.toExtension.Cotangent) :
    locEquiv T g P f hf (locU T g P y) = (1 ⊗ₜ y, 0) := by
  have : locU T g P y = (locEquiv T g P f hf).symm (1 ⊗ₜ y, 0) := by
    rw [Generators.cotangentCompLocalizationAwayEquiv_symm_inl, LinearMap.liftBaseChange_tmul,
      one_smul]
  rw [this, LinearEquiv.apply_symm_apply]

lemma locCoordE_locU (y : P.toExtension.Cotangent) : locCoordE T g P f hf (locU T g P y) = 0 := by
  funext j
  simp [locCoordE, locEquiv_locU]

lemma locCoordE_locCls : locCoordE T g P f hf (locCls T g P f hf) = Pi.single 0 1 := by
  funext j
  rw [Subsingleton.elim j 0]
  simp only [locCoordE, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearMap.snd_apply, Generators.snd_cotangentCompLocalizationAwayEquiv,
    map_ofComp_locCls, ← Generators.basisCotangentAway_apply (S := T) (r := g) (), Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same, Pi.single_eq_same]

lemma ker_locCoordE (x : (locPres T g P).toExtension.Cotangent) (hx : locCoordE T g P f hf x = 0) :
    x ∈ Submodule.span T (Set.range (locU T g P)) := by
  have h2 : (locEquiv T g P f hf x).2 = 0 := by
    refine (Generators.basisCotangentAway T g).ext_elem fun i => ?_
    have := congrFun hx 0
    simpa [locCoordE, Subsingleton.elim i ()] using this
  have : x = (locEquiv T g P f hf).symm ((locEquiv T g P f hf x).1, 0) := by
    conv_lhs => rw [← (locEquiv T g P f hf).symm_apply_apply x]
    rw [show locEquiv T g P f hf x = ((locEquiv T g P f hf x).1, 0) from Prod.ext rfl h2]
  rw [this, Generators.cotangentCompLocalizationAwayEquiv_symm_inl]
  exact range_liftBaseChange_le _ ⟨_, rfl⟩

/-- The `E`-side splitting. -/
def locSplitE : SplitBC T (locU T g P) 1 where
  ℓ := fun _ => locCls T g P f hf
  π := locCoordE T g P f hf
  π_u := locCoordE_locU T g P f hf
  π_ℓ := fun j => by rw [Subsingleton.elim j 0]; exact locCoordE_locCls T g P f hf
  ker := ker_locCoordE T g P f hf
  indep := linearIndependent_of_liftBaseChange_injective _
    (Generators.liftBaseChange_injective_of_isLocalizationAway (T := T) g P)

lemma locV_basis (i : ι) :
    locV T g P (P.cotangentSpaceBasis i) = (locPres T g P).cotangentSpaceBasis (Sum.inr i) := by
  classical
  refine (locPres T g P).cotangentSpaceBasis.repr.injective (Finsupp.ext fun t => ?_)
  rw [Generators.repr_CotangentSpaceMap, Basis.repr_self, Generators.toComp_val, pderiv_X]
  simp only [Pi.single_apply, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

lemma locV_comm (x : P.toExtension.Cotangent) :
    (locPres T g P).toExtension.cotangentComplex (locU T g P x) =
      locV T g P (P.toExtension.cotangentComplex x) :=
  (Extension.CotangentSpace.map_cotangentComplex _ x).symm

lemma repr_locV_inl (z : P.toExtension.CotangentSpace) :
    (locPres T g P).cotangentSpaceBasis.repr (locV T g P z) (Sum.inl ()) = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  conv_lhs => rw [← P.cotangentSpaceBasis.sum_repr z]
  rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_smul, locV_basis, ← algebraMap_smul T, map_smul, Basis.repr_self]
  simp [Finsupp.single_apply]

/-- The `F`-coordinate `g⁻¹ · (dY-coordinate)`. -/
def locCoordF : (locPres T g P).toExtension.CotangentSpace →ₗ[T] (Fin 1 → T) :=
  LinearMap.pi fun _ => IsLocalization.Away.invSelf (S := T) g •
    (Finsupp.lapply (Sum.inl ()) ∘ₗ (locPres T g P).cotangentSpaceBasis.repr.toLinearMap)

@[simp] lemma locCoordF_apply (y : (locPres T g P).toExtension.CotangentSpace) (j : Fin 1) :
    locCoordF T g P y j = IsLocalization.Away.invSelf (S := T) g *
      (locPres T g P).cotangentSpaceBasis.repr y (Sum.inl ()) := by
  simp [locCoordF]

lemma locCoordF_locV (z : P.toExtension.CotangentSpace) : locCoordF T g P (locV T g P z) = 0 := by
  funext j; simp [repr_locV_inl]

lemma locCoordF_d_locCls :
    locCoordF T g P ((locPres T g P).toExtension.cotangentComplex (locCls T g P f hf)) =
      Pi.single 0 1 := by
  classical
  funext j
  rw [Subsingleton.elim j 0, Pi.single_eq_same, locCoordF_apply, locCls,
    Extension.cotangentComplex_mk, Generators.cotangentSpaceBasis_repr_one_tmul]
  simp only [locRel, map_sub, map_mul, Derivation.leibniz, pderiv_X, Pi.single_eq_same,
    pderiv_rename_out (Sum.inr : ι → Unit ⊕ ι) f (Sum.inl ())
      (by rintro ⟨i, h⟩; exact Sum.inr_ne_inl h), smul_zero,
    add_zero, mul_zero,
    smul_eq_mul, mul_one, map_one, Derivation.map_one_eq_zero, sub_zero]
  rw [aeval_rename]
  rw [show (locPres T g P).val ∘ Sum.inr = algebraMap S T ∘ P.val from rfl]
  rw [show aeval (algebraMap S T ∘ P.val) f = algebraMap S T g by
    conv_rhs => rw [← hf]
    rw [map_aeval, aeval_def, coe_eval₂Hom, ← IsScalarTower.algebraMap_eq, Function.comp_def]]
  rw [mul_comm, IsLocalization.Away.mul_invSelf]

lemma ker_locCoordF (y : (locPres T g P).toExtension.CotangentSpace) (hy : locCoordF T g P y = 0) :
    y ∈ Submodule.span T (Set.range (locV T g P)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have h0 : (locPres T g P).cotangentSpaceBasis.repr y (Sum.inl ()) = 0 := by
    have := congrFun hy 0
    simp only [locCoordF_apply, Pi.zero_apply] at this
    have h1 := congrArg (algebraMap S T g * ·) this
    simpa [← mul_assoc, IsLocalization.Away.mul_invSelf] using h1
  rw [← (locPres T g P).cotangentSpaceBasis.sum_repr y, Fintype.sum_sum_type]
  simp only [Fintype.univ_unit, Finset.sum_singleton, h0, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨P.cotangentSpaceBasis i, locV_basis T g P i⟩)

lemma locV_liftBaseChange_injective : Function.Injective ((locV T g P).liftBaseChange T) := by
  refine injective_of_basis_linearIndependent (P.cotangentSpaceBasis.baseChange T) _ ?_
  have : ((locV T g P).liftBaseChange T) ∘ (P.cotangentSpaceBasis.baseChange T) =
      (locPres T g P).cotangentSpaceBasis ∘ Sum.inr := by
    funext i
    simp [Basis.baseChange_apply, LinearMap.liftBaseChange_tmul, locV_basis]
  rw [this]
  exact (locPres T g P).cotangentSpaceBasis.linearIndependent.comp _ Sum.inr_injective

/-- The `F`-side splitting. -/
def locSplitF : SplitBC T (locV T g P) 1 where
  ℓ := fun _ => (locPres T g P).toExtension.cotangentComplex (locCls T g P f hf)
  π := locCoordF T g P
  π_u := locCoordF_locV T g P
  π_ℓ := fun j => by rw [Subsingleton.elim j 0]; exact locCoordF_d_locCls T g P f hf
  ker := ker_locCoordF T g P
  indep := linearIndependent_of_liftBaseChange_injective _ (locV_liftBaseChange_injective T g P)

/-- **The complement of the localisation of a presentation.** -/
def locComplement : ComplementBC (locU T g P) (locV T g P)
    (locPres T g P).toExtension.cotangentComplex 1 where
  sE := locSplitE T g P f hf
  sF := locSplitF T g P f hf
  ℓ_eq _ := rfl
  π_d x := by
    show locCoordF T g P _ = _
    have := (locSplitE T g P f hf).eq_of_vanish
      (locCoordF T g P ∘ₗ (locPres T g P).toExtension.cotangentComplex)
      (fun y => by simp [locV_comm, locCoordF_locV]) x
    rw [LinearMap.comp_apply] at this
    rw [this]
    funext j
    rw [Subsingleton.elim j 0]
    simp only [Fin.sum_univ_one, LinearMap.coe_comp, Function.comp_apply]
    change (locSplitE T g P f hf).π x 0 • locCoordF T g P
        ((locPres T g P).toExtension.cotangentComplex (locCls T g P f hf)) 0 = _
    rw [locCoordF_d_locCls, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- **Localisation of the determinant of the cotangent complex**:
`T ⊗[S] cotangentDetLine P ≃ cotangentDetLine (locPres T g P)`. -/
def locIso [Nontrivial S] [Nontrivial T] [Module.Free S P.toExtension.Cotangent]
    [Module.Finite S P.toExtension.Cotangent] :
    T ⊗[S] cotangentDetLine P ≃ₗ[T] cotangentDetLine (locPres T g P) :=
  iotaBCEquiv (u := locU T g P) (v := locV T g P)
    ⟨1, ⟨locComplement T g P (P.σ g) (P.aeval_val_σ g)⟩⟩

theorem locIso_tmul [Nontrivial S] [Nontrivial T] [Module.Free S P.toExtension.Cotangent]
    [Module.Finite S P.toExtension.Cotangent] {m : ℕ}
    (C : ComplementBC (locU T g P) (locV T g P) (locPres T g P).toExtension.cotangentComplex m)
    (eb : Basis (Fin (finrank S P.toExtension.Cotangent)) S P.toExtension.Cotangent)
    (fb : Basis (Fin (finrank S P.toExtension.CotangentSpace)) S P.toExtension.CotangentSpace) :
    locIso T g P (1 ⊗ₜ gen eb fb) = gen (C.sE.top eb) (C.sF.top fb) :=
  iotaBCEquiv_tmul _ C eb fb

end Localization

end ArithCoh.Infrastructure
