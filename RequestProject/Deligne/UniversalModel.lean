import RequestProject.Deligne.TwoTermBaseChange
import RequestProject.Deligne.CohModel
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Universal perfect models of two-term complexes of flat modules (Mumford's lemma)

Deligne §1.1 (D1). For a proper flat curve `f : X → S = Spec R` with a two-element affine cover,
`Rf_*F` of an `S`-flat quasi-coherent `F` is computed by the Čech complex
`C = (F(U₀) × F(U₁) → F(U₀₁))`, a two-term complex of **flat** `R`-modules with finitely
generated cohomology. This file supplies the algebraic part of "`det Rf_*` exists and commutes
with base change":
* `flat_of_shortExact`: in `0 → A → B → C → 0` with `B` and `C` flat, `A` is flat;
* `IsQIso.baseChange_of_flat`: a quasi-isomorphism `K → C` with `C¹` flat stays a
  quasi-isomorphism after **every** base change, so models of flat complexes are universal;
* **`exists_universal_model`** (Mumford's lemma, two-term case): over a noetherian ring with
  connected spectrum, every two-term complex of flat modules with finitely generated `H⁰` and
  `H¹` has a perfect model `(P⁰ → R^n) → C` of constant ranks that is a quasi-isomorphism after
  every base change. It is built as the fibre product `P⁰ = R^n ×_{C¹} C⁰`.

Combined with `modelIso` and `modelIso_baseChange` (`TwoTermModel.lean`,
`TwoTermBaseChange.lean`), this defines `det` of such a complex independently of the model and
compatibly with base change. **Regression**: `weierstrass_cohModel_universal`, the Weierstrass
Čech complex of `𝒪`.

The geometric input — that the Čech complex of a proper flat curve has flat terms and finitely
generated cohomology (coherence of `Rf_*`) — is not formalized in general; for the Weierstrass
family it is proved (`Mumford/UniversalWeierstrass/Cech.lean`).
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

/-- Products of flat modules are flat. -/
instance flat_prod {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ Q
  have key : (TensorProduct.prodLeft R R M N P).toLinearMap ∘ₗ Q.subtype.lTensor (M × N) =
      LinearMap.prodMap (Q.subtype.lTensor M) (Q.subtype.lTensor N) ∘ₗ
        (TensorProduct.prodLeft R R M N Q).toLinearMap := by
    ext <;> simp
  have hM : Function.Injective (Q.subtype.lTensor M) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hN : Function.Injective (Q.subtype.lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hprod : Function.Injective (LinearMap.prodMap (Q.subtype.lTensor M) (Q.subtype.lTensor N)) :=
    fun a b h => Prod.ext (hM (congrArg Prod.fst h)) (hN (congrArg Prod.snd h))
  have h2 : Function.Injective (⇑(TensorProduct.prodLeft R R M N P) ∘
      ⇑(Q.subtype.lTensor (M × N))) := by
    have := congrArg DFunLike.coe key
    rw [LinearMap.coe_comp, LinearMap.coe_comp] at this
    rw [show (⇑(TensorProduct.prodLeft R R M N P) ∘ ⇑(Q.subtype.lTensor (M × N))) =
      ⇑((TensorProduct.prodLeft R R M N P).toLinearMap) ∘ ⇑(Q.subtype.lTensor (M × N)) from rfl,
      this]
    exact hprod.comp (TensorProduct.prodLeft R R M N Q).injective
  exact h2.of_comp

/-- **Kernels of surjections between flat modules are flat.** -/
theorem flat_of_shortExact {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [Module.Flat R B] [Module.Flat R C]
    {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π) : Module.Flat R A := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N
  letI : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  have h1 : Function.Injective (i.rTensor N) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact LinearMap.lTensor_injective_of_exact_of_flat π h.surj i h.inj h.exact N
  have h2 : Function.Injective (N.subtype.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hcomm : i.rTensor P ∘ₗ N.subtype.lTensor A = N.subtype.lTensor B ∘ₗ i.rTensor N := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have : Function.Injective (i.rTensor P ∘ₗ N.subtype.lTensor A) := by
    rw [hcomm]; exact h2.comp h1
  exact Function.Injective.of_comp this

section Universal

variable (S : Type u) [CommRing S] [Algebra R S]
  {P0 P1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {d : P0 →ₗ[R] P1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1}

/-- A short exact sequence with flat cokernel stays short exact after base change. -/
theorem ShortExact.baseChange_of_flat {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Flat R C]
    {i : A →ₗ[R] B} {π : B →ₗ[R] C} (h : ShortExact i π) :
    ShortExact (i.baseChange S) (π.baseChange S) where
  inj := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_injective_of_exact_of_flat π h.surj i h.inj h.exact S
  exact := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact S h.exact h.surj
  surj := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective S h.surj

/-- **Models of complexes with flat `C¹` are universal**: a quasi-isomorphism `K → C` stays a
quasi-isomorphism after every base change. -/
theorem IsQIso.baseChange_of_flat [Module.Flat R C1] (hq : IsQIso d dC u0 u1) :
    IsQIso (d.baseChange S) (dC.baseChange S) (u0.baseChange S) (u1.baseChange S) := by
  refine (ShortExact.baseChange_of_flat S hq).congr (TensorProduct.prodRight R S S P1 C0) ?_ ?_
  · intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [coneIn]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  · intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul s x => simp [coneOut, tmul_sub]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end Universal

/-! ### Mumford's lemma for two-term complexes -/

section Mumford

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  (dC : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range dC)]

/-- The number of generators of `H¹`. -/
def mumN : ℕ := (Module.Finite.exists_fin' R (C1 ⧸ LinearMap.range dC)).choose

/-- Generators of `H¹`. -/
def mumG : (Fin (mumN dC) → R) →ₗ[R] C1 ⧸ LinearMap.range dC :=
  (Module.Finite.exists_fin' R (C1 ⧸ LinearMap.range dC)).choose_spec.choose

lemma mumG_surjective : Function.Surjective (mumG dC) :=
  (Module.Finite.exists_fin' R (C1 ⧸ LinearMap.range dC)).choose_spec.choose_spec

/-- Lifts of the generators of `H¹` to `C¹`. -/
def mumF : (Fin (mumN dC) → R) →ₗ[R] C1 :=
  (Module.projective_lifting_property (LinearMap.range dC).mkQ (mumG dC)
    (Submodule.mkQ_surjective _)).choose

lemma mumF_spec : (LinearMap.range dC).mkQ ∘ₗ mumF dC = mumG dC :=
  (Module.projective_lifting_property (LinearMap.range dC).mkQ (mumG dC)
    (Submodule.mkQ_surjective _)).choose_spec

/-- **The model's degree-0 term**: the fibre product `P⁰ = R^n ×_{C¹} C⁰`. -/
def mumP0 : Submodule R ((Fin (mumN dC) → R) × C0) := LinearMap.ker (coneOut dC (mumF dC))

/-- The model's differential `P⁰ → R^n`. -/
def mumD : mumP0 dC →ₗ[R] (Fin (mumN dC) → R) :=
  LinearMap.fst R _ _ ∘ₗ (mumP0 dC).subtype

/-- The model's map `P⁰ → C⁰`. -/
def mumU0 : mumP0 dC →ₗ[R] C0 := LinearMap.snd R _ _ ∘ₗ (mumP0 dC).subtype

/-- **The model is a quasi-isomorphism.** -/
theorem mum_isQIso : IsQIso (mumD dC) dC (mumU0 dC) (mumF dC) where
  inj x y h := Subtype.ext (by simpa [mumD, mumU0, Prod.ext_iff] using h)
  exact := by
    intro w
    constructor
    · intro hw
      exact ⟨⟨w, hw⟩, by ext <;> rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.2
  surj z := by
    obtain ⟨y, hy⟩ := mumG_surjective dC ((LinearMap.range dC).mkQ z)
    have := LinearMap.congr_fun (mumF_spec dC) y
    rw [LinearMap.comp_apply, hy, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨(y, c), by simp [hc]⟩

variable [Module.Flat R C0] [Module.Flat R C1]

instance mumP0_flat : Module.Flat R (mumP0 dC) := flat_of_shortExact (mum_isQIso dC)

variable [IsNoetherianRing R] [Module.Finite R (LinearMap.ker dC)]

instance mumP0_finite : Module.Finite R (mumP0 dC) := by
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (mumD dC) (IsNoetherian.noetherian _) ?_
  let φ : LinearMap.ker dC →ₗ[R] mumP0 dC :=
    LinearMap.codRestrict _ (LinearMap.inr R _ C0 ∘ₗ (LinearMap.ker dC).subtype) (fun c => by
      simp [mumP0, c.2])
  have : ⊤ ⊓ LinearMap.ker (mumD dC) = (⊤ : Submodule R (LinearMap.ker dC)).map φ := by
    ext x
    simp only [top_inf_eq, LinearMap.mem_ker, Submodule.map_top, LinearMap.mem_range]
    constructor
    · intro hx
      have hx2 : x.1.2 ∈ LinearMap.ker dC := by
        have h := x.2
        simp only [mumP0, LinearMap.mem_ker, coneOut_apply] at h
        simp only [mumD, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] at hx
        rw [hx, map_zero, zero_sub, neg_eq_zero] at h
        exact h
      refine ⟨⟨x.1.2, hx2⟩, Subtype.ext ?_⟩
      simp only [mumD, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.fst_apply] at hx
      ext
      · simp [φ, hx]
      · simp [φ]
    · rintro ⟨c, rfl⟩
      simp [φ, mumD]
  rw [this]
  exact Submodule.FG.map _ (Module.finite_def.mp inferInstance)

instance mumP0_fp : Module.FinitePresentation R (mumP0 dC) :=
  Module.finitePresentation_of_finite R _

instance mumP0_projective : Module.Projective R (mumP0 dC) :=
  Module.Flat.projective_of_finitePresentation

lemma hasRank_finFun [Nontrivial R] (n : ℕ) : HasRank (R := R) (Fin n → R) n := fun p => by
  rw [rankAtStalk_eq_finrank_of_free]; simp [Module.finrank_fin_fun]

/-- Over a connected base, the model's degree-0 term has constant rank. -/
lemma mumP0_hasRank [ConnectedSpace (PrimeSpectrum R)] :
    ∃ r, HasRank (R := R) (mumP0 dC) r := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  refine ⟨rankAtStalk (R := R) (mumP0 dC) p, fun q => ?_⟩
  exact (Module.isLocallyConstant_rankAtStalk (R := R) (M := mumP0 dC)).apply_eq_of_preconnectedSpace
    q p

/-- **Mumford's lemma** (two-term case). Over a noetherian ring with connected spectrum, a
two-term complex of flat modules with finitely generated cohomology has a perfect model of
constant ranks that is a quasi-isomorphism after every base change. -/
theorem exists_universal_model [Nontrivial R] [ConnectedSpace (PrimeSpectrum R)] :
    ∃ r, HasRank (R := R) (mumP0 dC) r ∧ HasRank (R := R) (Fin (mumN dC) → R) (mumN dC) ∧
      IsQIso (mumD dC) dC (mumU0 dC) (mumF dC) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        IsQIso ((mumD dC).baseChange S) (dC.baseChange S) ((mumU0 dC).baseChange S)
          ((mumF dC).baseChange S) := by
  obtain ⟨r, hr⟩ := mumP0_hasRank dC
  exact ⟨r, hr, hasRank_finFun _, mum_isQIso dC,
    fun S _ _ => IsQIso.baseChange_of_flat S (mum_isQIso dC)⟩

end Mumford

/-! ### `det` of a flat two-term complex: independence of the model and base change -/

section DetFlat

variable (S : Type u) [CommRing S] [Algebra R S] [Nontrivial R] [Nontrivial S]
  {P0 P1 Q0 Q1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1] [Module.Flat R C1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}
  {p0 p1 q0 q1 : ℕ}

/-- **`det` of a flat two-term complex commutes with base change, independently of the
model.** The canonical isomorphism between the determinants of any two perfect models base
changes to the canonical isomorphism between the base-changed models. -/
theorem modelIso_baseChange_flat (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0)
    (hQ1 : HasRank (R := R) Q1 q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    bcDet S (modelIso hu hv hP0 hP1 hQ0 hQ1 φ) =
      modelIso (hu.baseChange_of_flat S) (hv.baseChange_of_flat S) (hP0.baseChange S)
        (hP1.baseChange S) (hQ0.baseChange S) (hQ1.baseChange S) (bcDet S φ) :=
  modelIso_baseChange S hu hv _ _ hP0 hP1 hQ0 hQ1 φ

end DetFlat

end ArithCoh.Deligne

/-! ### Regression: the Weierstrass Čech complex -/

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Deligne

variable {k : Type u} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

instance : Module.Free k (OvRing W) := Module.Free.of_basis (ovBasis W)

/-- **The Weierstrass cohomology model is universal**: it remains a quasi-isomorphism after
every base change. -/
theorem weierstrass_cohModel_universal (S : Type u) [CommRing S] [Algebra k S] :
    IsQIso ((0 : H0 W →ₗ[k] H1 W).baseChange S) ((cechD W).baseChange S)
      ((H0 W).subtype.baseChange S) ((h1Sec W).baseChange S) :=
  (weierstrass_cohModel_isQIso W).baseChange_of_flat S

end ArithCoh.UniversalWeierstrass
