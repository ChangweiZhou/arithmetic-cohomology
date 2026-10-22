module

public import RequestProject.Arith.ReversedDual
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# End-to-end degree-reversing duality for the compact cone (AC8)

For a two-term complex `d : P₀ → P₁` we construct, from the chain-level character pairings

  `Ccmp² × R⁰ → ℝ/ℤ`, `(y, φ) ↦ φ_ℝ(y)`,     `Ccmp¹ × R¹ → ℝ/ℤ`, `((q, x), ψ) ↦ ψ_ℝ(x)`,

(chain maps by `chain_adjoint_d0`, `chain_adjoint_d1`), explicit group isomorphisms

  `ContChar (H^i_cmp(P)) ≃+ H^{2-i}(R•)`,   `i = 0, 1, 2`,

where `R•` is the reversed dual complex.  Here we work with the `ℤ`-model `R⁰ = P₁^∨`, `R¹ = P₀^∨`;
the codifferent version over a ring `R` is obtained in `CodifferentDuality.lean` through AC1.

* `i = 2` (`h2_duality`): valid for arbitrary abelian groups `P₀, P₁`.
* `i = 1` (`h1_duality`): the middle degree, **including the finite torsion**, valid when `P₁` is a
  finitely generated free abelian group (`P₀` arbitrary).  Injectivity and surjectivity are proved
  directly (no cardinality argument):
  - surjectivity lifts a continuous character on the real part `ker d_ℝ`, extends it by linear
    algebra, extends the discrete part using that `ℝ/ℤ` is an injective `ℤ`-module (divisible),
    lifts it to `ℝ` using projectivity of `P₁`, and assembles a real functional `μ` on `P₀_ℝ`
    which is integral on `P₀`;
  - injectivity factors `ψ_ℝ` through `d_ℝ` and extends from the saturation of `d P₀`, a direct
    summand of `P₁`.
* `i = 0` (`h0_duality`): `H⁰_cmp = 0` for torsion-free `P₀` and `H²(R•) = 0`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-- A `ℤ`-linear real-valued map with integer values, as a `ℤ`-valued map. -/
def intValued {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] ℝ)
    (hf : ∀ m, ((f m : ℝ) : AddCircle (1 : ℝ)) = 0) : M →ₗ[ℤ] ℤ where
  toFun m := round (f m)
  map_add' m m' := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, round_eq_of_coe_eq_zero (hf _), round_eq_of_coe_eq_zero (hf _),
      round_eq_of_coe_eq_zero (hf _), map_add]
  map_smul' n m := by
    apply Int.cast_injective (α := ℝ)
    rw [round_eq_of_coe_eq_zero (hf _), RingHom.id_apply, smul_eq_mul, Int.cast_mul,
      round_eq_of_coe_eq_zero (hf _), map_zsmul, zsmul_eq_mul]

@[simp] lemma intValued_apply {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] ℝ)
    (hf : ∀ m, ((f m : ℝ) : AddCircle (1 : ℝ)) = 0) (m : M) :
    ((intValued f hf m : ℤ) : ℝ) = f m :=
  round_eq_of_coe_eq_zero (hf m)

/-- `ℝ/ℤ` is an injective `ℤ`-module (it is divisible). -/
lemma addCircle_baer : Module.Baer ℤ (AddCircle (1 : ℝ)) := Module.Baer.of_divisible _

/-- The quotient map `ℝ → ℝ/ℤ` as a `ℤ`-linear map. -/
def circleMk : ℝ →ₗ[ℤ] AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap

@[simp] lemma circleMk_apply (x : ℝ) : circleMk x = (x : AddCircle (1 : ℝ)) := rfl

lemma circleMk_surjective : Function.Surjective circleMk :=
  QuotientAddGroup.mk_surjective

/-- The quotient map onto a quotient module is continuous for the quotient topology. -/
lemma continuous_mkQ' {X : Type*} [AddCommGroup X] [TopologicalSpace X] (S : Submodule ℤ X) :
    Continuous S.mkQ :=
  continuous_quot_mk

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)

/-! ### Degree 2 -/

section Degree2

/-- The character of `H²_cmp` attached to `φ ∈ H⁰(R•)`: `[y] ↦ φ_ℝ(y) mod ℤ`. -/
def h2Char (φ : zRevH0 d) : ContChar (H2cmp d) where
  toAddMonoidHom :=
    ((LinearMap.range (compactConeD1 d)).liftQ (circleMk ∘ₗ (realExt φ.1).restrictScalars ℤ) (by
      rintro _ ⟨⟨q, x⟩, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply, circleMk_apply,
        chain_adjoint_d1, LinearMap.mem_ker.1 φ.2, realExt_zero, LinearMap.zero_apply,
        AddCircle.coe_zero])).toAddMonoidHom
  continuous_toFun := by
    rw [continuous_quot_lift_iff]
    exact (AddCircle.continuous_mk' 1).comp
      (IsModuleTopology.continuous_of_linearMap (R := ℝ) (realExt φ.1))

@[simp] lemma h2Char_mk (φ : zRevH0 d) (y : ℝ ⊗[ℤ] P1) :
    h2Char d φ (Submodule.Quotient.mk y) = ((realExt φ.1 y : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- `φ ↦ h2Char φ` as a group homomorphism. -/
def h2CharHom : zRevH0 d →+ ContChar (H2cmp d) where
  toFun := h2Char d
  map_zero' := by
    ext y; induction y using Submodule.Quotient.induction_on; simp [realExt_zero]
  map_add' φ ψ := by
    ext y; induction y using Submodule.Quotient.induction_on; simp [realExt_add]

lemma h2CharHom_bijective : Function.Bijective (h2CharHom d) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro φ hφ
    have h : ∀ y : ℝ ⊗[ℤ] P1, ∀ t : ℝ,
        ((realExt φ.1 (t • y) : ℝ) : AddCircle (1 : ℝ)) = 0 := fun y t => by
      have := congrArg (fun χ : ContChar (H2cmp d) => χ (Submodule.Quotient.mk (t • y))) hφ
      simpa [h2CharHom] using this
    have h0 : realExt φ.1 = 0 := LinearMap.ext fun y => linear_eq_zero_of_coe_eq_zero _ y (h y)
    exact Subtype.ext (realExt_injective (h0.trans realExt_zero.symm))
  · intro χ
    let χ' : (ℝ ⊗[ℤ] P1) →ₜ+ AddCircle (1 : ℝ) :=
      χ.comp ⟨(LinearMap.range (compactConeD1 d)).mkQ.toAddMonoidHom,
        (Submodule.isOpenQuotientMap_mkQ _).continuous⟩
    let c := realCharLift χ'
    have hzero : ∀ y ∈ LinearMap.range (compactConeD1 d), ((c y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      intro y hy
      rw [← realCharLift_spec χ']
      show χ (Submodule.Quotient.mk y) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 hy, map_zero]
    have hc : ∀ q, ((c (realify P1 q) : ℝ) : AddCircle (1 : ℝ)) = 0 := fun q =>
      hzero _ ⟨(q, 0), by simp⟩
    have hcd : c ∘ₗ realMap d = 0 := by
      refine LinearMap.ext fun x => ?_
      apply linear_eq_zero_of_coe_eq_zero
      intro t
      exact hzero _ ⟨(0, -(t • x)), by simp⟩
    let φ := integralFunctional c hc
    have hφ : φ ∈ zRevH0 d := by
      rw [mem_zRevH0]
      apply realExt_injective
      rw [realExt_comp, realExt_integralFunctional, hcd, realExt_zero]
    refine ⟨⟨φ, hφ⟩, ?_⟩
    ext y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
    show ((realExt φ y : ℝ) : AddCircle (1 : ℝ)) = χ (Submodule.Quotient.mk y)
    rw [realExt_integralFunctional]
    exact (realCharLift_spec χ' y).symm

/-- **AC8, degree 2.** For an arbitrary two-term complex `d : P₀ → P₁` of abelian groups,
`ContChar (H²_cmp(P)) ≃+ H⁰(R•) = {φ ∈ P₁^∨ | φ ∘ d = 0}`, with inverse `φ ↦ ([y] ↦ φ_ℝ(y))`. -/
def h2_duality : ContChar (H2cmp d) ≃+ zRevH0 d :=
  (AddEquiv.ofBijective (h2CharHom d) (h2CharHom_bijective d)).symm

lemma h2_duality_symm_apply (φ : zRevH0 d) (y : ℝ ⊗[ℤ] P1) :
    (h2_duality d).symm φ (Submodule.Quotient.mk y) = ((realExt φ.1 y : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

end Degree2

/-! ### Degree 1 -/

section Degree1

variable [TopologicalSpace P1]

/-- The character on cocycles `(q, x) ↦ ψ_ℝ(x) mod ℤ`. -/
def z1Char (ψ : P0 →ₗ[ℤ] ℤ) : Z1cmp d →ₗ[ℤ] AddCircle (1 : ℝ) :=
  circleMk ∘ₗ (realExt ψ).restrictScalars ℤ ∘ₗ LinearMap.snd ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ
    (Z1cmp d).subtype

omit [TopologicalSpace P1] in
lemma z1Char_apply (ψ : P0 →ₗ[ℤ] ℤ) (z : Z1cmp d) :
    z1Char d ψ z = ((realExt ψ z.1.2 : ℝ) : AddCircle (1 : ℝ)) := rfl

omit [TopologicalSpace P1] in
lemma B1cmp_le_ker_z1Char (ψ : P0 →ₗ[ℤ] ℤ) : B1cmp d ≤ LinearMap.ker (z1Char d ψ) := by
  rintro _ ⟨p, rfl⟩
  rw [LinearMap.mem_ker, z1Char_apply]
  exact chain_adjoint_d0 d ψ p

/-- The character of `H¹_cmp` attached to `ψ ∈ P₀^∨`: `[(q, x)] ↦ ψ_ℝ(x) mod ℤ`. -/
def h1CharOf (ψ : P0 →ₗ[ℤ] ℤ) : ContChar (H1cmp d) where
  toAddMonoidHom := ((B1cmp d).liftQ (z1Char d ψ) (B1cmp_le_ker_z1Char d ψ)).toAddMonoidHom
  continuous_toFun := by
    rw [continuous_quot_lift_iff]
    exact (AddCircle.continuous_mk' 1).comp
      ((IsModuleTopology.continuous_of_linearMap (R := ℝ) (realExt ψ)).comp
        (continuous_snd.comp continuous_subtype_val))

@[simp] lemma h1CharOf_mk (ψ : P0 →ₗ[ℤ] ℤ) (z : Z1cmp d) :
    h1CharOf d ψ (Submodule.Quotient.mk z) = ((realExt ψ z.1.2 : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- `ψ ↦ h1CharOf ψ` as a group homomorphism `P₀^∨ → ContChar (H¹_cmp)`. -/
def h1CharOfHom : (P0 →ₗ[ℤ] ℤ) →+ ContChar (H1cmp d) where
  toFun := h1CharOf d
  map_zero' := by
    ext z; induction z using Submodule.Quotient.induction_on; simp [realExt_zero]
  map_add' φ ψ := by
    ext z; induction z using Submodule.Quotient.induction_on; simp [realExt_add]

/-- `h1CharOf` kills the coboundaries `φ ∘ d` of the reversed complex (chain adjointness). -/
lemma range_zRevD_le_ker : (LinearMap.range (zRevD d)).toAddSubgroup ≤ (h1CharOfHom d).ker := by
  rintro _ ⟨φ, rfl⟩
  rw [AddMonoidHom.mem_ker]
  ext z
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
  obtain ⟨⟨q, x⟩, hqx⟩ := z
  show ((realExt (zRevD d φ) x : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [← chain_adjoint_d1, LinearMap.mem_ker.1 hqx, map_zero, AddCircle.coe_zero]

/-- The induced homomorphism `H¹(R•) → ContChar (H¹_cmp)`. -/
def h1CharHom : zRevH1 d →+ ContChar (H1cmp d) :=
  QuotientAddGroup.lift (LinearMap.range (zRevD d)).toAddSubgroup (h1CharOfHom d)
    (range_zRevD_le_ker d)

@[simp] lemma h1CharHom_mk (ψ : P0 →ₗ[ℤ] ℤ) :
    h1CharHom d (Submodule.Quotient.mk ψ) = h1CharOf d ψ := rfl

/-! #### Surjectivity in degree 1 -/

/-- The real part `ker d_ℝ ↪ Z¹`, `x ↦ (0, x)`. -/
def kerRToZ1 : LinearMap.ker (realMap d) →ₗ[ℤ] Z1cmp d :=
  (LinearMap.inr ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ (LinearMap.ker (realMap d)).subtype.restrictScalars ℤ
    ).codRestrict (Z1cmp d) (fun x => by
      have := x.2
      rw [LinearMap.mem_ker] at this
      simp [this])

lemma continuous_kerRToZ1 : Continuous (kerRToZ1 d) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

theorem h1CharOf_surjective [Module.Projective ℤ P1] (χ : ContChar (H1cmp d)) :
    ∃ ψ : P0 →ₗ[ℤ] ℤ, h1CharOf d ψ = χ := by
  -- the character on cocycles
  let χZ : Z1cmp d →ₗ[ℤ] AddCircle (1 : ℝ) :=
    χ.toAddMonoidHom.toIntLinearMap ∘ₗ (B1cmp d).mkQ
  -- Step 1: the real part is `λ mod ℤ` for a linear `λ` on `ker d_ℝ`
  let χV : LinearMap.ker (realMap d) →ₜ+ AddCircle (1 : ℝ) :=
    ⟨(χZ ∘ₗ kerRToZ1 d).toAddMonoidHom,
      χ.continuous.comp ((continuous_mkQ' (B1cmp d)).comp (continuous_kerRToZ1 d))⟩
  let lam := realCharLift χV
  -- Step 2: extend to `Λ` on `P₀_ℝ`
  obtain ⟨Lam, hLam⟩ := LinearMap.exists_extend lam
  -- Step 3: the corrected character vanishes on the real part
  let χ1 : Z1cmp d →ₗ[ℤ] AddCircle (1 : ℝ) :=
    χZ - circleMk ∘ₗ (Lam.restrictScalars ℤ) ∘ₗ LinearMap.snd ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ
      (Z1cmp d).subtype
  let g : Z1cmp d →ₗ[ℤ] P1 := LinearMap.fst ℤ P1 (ℝ ⊗[ℤ] P0) ∘ₗ (Z1cmp d).subtype
  have hker : LinearMap.ker g ≤ LinearMap.ker χ1 := by
    rintro ⟨⟨q, x⟩, hqx⟩ hz
    have hq : q = 0 := hz
    subst hq
    have hx : x ∈ LinearMap.ker (realMap d) := by
      rw [mem_Z1cmp, map_zero, eq_comm] at hqx; exact hqx
    have h1 : (⟨(0, x), hqx⟩ : Z1cmp d) = kerRToZ1 d ⟨x, hx⟩ := rfl
    rw [LinearMap.mem_ker, h1]
    simp only [χ1, LinearMap.sub_apply, LinearMap.comp_apply]
    have h2 : χZ (kerRToZ1 d ⟨x, hx⟩) = ((lam ⟨x, hx⟩ : ℝ) : AddCircle (1 : ℝ)) :=
      realCharLift_spec χV ⟨x, hx⟩
    rw [h2]
    have h3 : Lam x = lam ⟨x, hx⟩ := LinearMap.congr_fun hLam ⟨x, hx⟩
    simp [kerRToZ1, h3]
  -- Step 4: extend the discrete part to `P₁` (`ℝ/ℤ` is injective)
  obtain ⟨tau, htau⟩ := Module.Baer.extension_property addCircle_baer
    ((LinearMap.ker g).liftQ g le_rfl) (by
      rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    ((LinearMap.ker g).liftQ χ1 hker)
  have htau' : ∀ z, tau (g z) = χ1 z := fun z =>
    LinearMap.congr_fun htau (Submodule.Quotient.mk z)
  -- Step 5: lift to `ℝ` (projectivity of `P₁`)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property circleMk tau circleMk_surjective
  -- Step 6: realify
  let T : ℝ ⊗[ℤ] P1 →ₗ[ℝ] ℝ := LinearMap.liftBaseChange ℝ t
  have hT : ∀ q, T (realify P1 q) = t q := fun q => by simp [T]
  -- Step 7: the assembled functional
  let mu : ℝ ⊗[ℤ] P0 →ₗ[ℝ] ℝ := Lam + T ∘ₗ realMap d
  have hmu : ∀ z : Z1cmp d, χZ z = ((mu z.1.2 : ℝ) : AddCircle (1 : ℝ)) := by
    rintro ⟨⟨q, x⟩, hqx⟩
    have e1 := htau' ⟨(q, x), hqx⟩
    have e2 : tau q = ((t q : ℝ) : AddCircle (1 : ℝ)) := (LinearMap.congr_fun ht q).symm
    rw [mem_Z1cmp] at hqx
    simp only [χ1, g, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.restrictScalars_apply,
      circleMk_apply] at e1
    simp only [mu, LinearMap.add_apply, LinearMap.comp_apply, ← hqx, hT, AddCircle.coe_add]
    rw [← e2, e1]
    abel
  -- Step 8: `μ` is integral on `P₀`
  have hint : ∀ p, ((mu (realify P0 p) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro p
    have := hmu (compactConeD0Z d p)
    change χZ (compactConeD0Z d p) = ((mu (realify P0 p) : ℝ) : AddCircle (1 : ℝ)) at this
    rw [← this]
    show χ (Submodule.Quotient.mk (compactConeD0Z d p)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ p), map_zero]
  refine ⟨integralFunctional mu hint, ?_⟩
  ext z
  induction z using Submodule.Quotient.induction_on with
  | _ z =>
  rw [h1CharOf_mk, realExt_integralFunctional, ← hmu]
  rfl

/-! #### Injectivity in degree 1 -/

/-- The saturation `S = {q | ι q ∈ im d_ℝ}` of `d P₀` in `P₁`. -/
def satD : Submodule ℤ P1 :=
  ((LinearMap.range (realMap d)).restrictScalars ℤ).comap (realify P1)

omit [TopologicalSpace P1] in
lemma mem_satD (q : P1) : q ∈ satD d ↔ ∃ x, realMap d x = realify P1 q := by
  simp [satD, LinearMap.mem_range]

omit [TopologicalSpace P1] in
lemma satD_torsionFree : Module.IsTorsionFree ℤ (P1 ⧸ satD d) := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, eq_bot_iff]
  intro b hb
  induction b using Submodule.Quotient.induction_on with
  | _ q =>
  obtain ⟨n, hn, hnq⟩ := (mem_torsion_int_iff _).1 hb
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_satD] at hnq
  obtain ⟨x, hx⟩ := hnq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, mem_satD]
  refine ⟨(1 / (n : ℝ)) • x, ?_⟩
  rw [map_smul, hx, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
    show 1 / (n : ℝ) * n = 1 by field_simp, one_smul]

theorem h1CharOf_injective_mod [Module.Free ℤ P1] [Module.Finite ℤ P1] (ψ : P0 →ₗ[ℤ] ℤ)
    (hψ : h1CharOf d ψ = 0) : ψ ∈ LinearMap.range (zRevD d) := by
  have hval : ∀ z : Z1cmp d, ((realExt ψ z.1.2 : ℝ) : AddCircle (1 : ℝ)) = 0 := fun z => by
    have := congrArg (fun χ : ContChar (H1cmp d) => χ (Submodule.Quotient.mk z)) hψ
    simpa using this
  -- Step a: `ψ_ℝ` vanishes on `ker d_ℝ`
  have hvan : LinearMap.ker (realMap d) ≤ LinearMap.ker (realExt ψ) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply linear_eq_zero_of_coe_eq_zero
    intro t
    have hmem : ((0 : P1), t • x) ∈ Z1cmp d := by
      rw [mem_Z1cmp, map_zero, map_smul, hx, smul_zero]
    exact hval ⟨_, hmem⟩
  -- Step b: factor `ψ_ℝ = λ ∘ d_ℝ`
  let g0 : LinearMap.range (realMap d) →ₗ[ℝ] ℝ :=
    (LinearMap.ker (realMap d)).liftQ (realExt ψ) hvan ∘ₗ
      (realMap d).quotKerEquivRange.symm.toLinearMap
  obtain ⟨lam, hlam⟩ := LinearMap.exists_extend g0
  have hlamd : ∀ x, lam (realMap d x) = realExt ψ x := by
    intro x
    have := LinearMap.congr_fun hlam ⟨realMap d x, LinearMap.mem_range_self _ x⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    simp only [g0, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  -- Step c: `λ ∘ ι` is integral on the saturation
  have hS : ∀ q : satD d, ((lam (realify P1 q) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rintro ⟨q, hq⟩
    obtain ⟨x, hx⟩ := (mem_satD d q).1 hq
    have hmem : (q, x) ∈ Z1cmp d := (mem_Z1cmp d q x).2 hx.symm
    simp only
    rw [← hx, hlamd]
    exact hval ⟨_, hmem⟩
  let fS : satD d →ₗ[ℤ] ℤ :=
    intValued ((lam.restrictScalars ℤ) ∘ₗ realify P1 ∘ₗ (satD d).subtype) hS
  -- Step d/e: `S` is a direct summand of `P₁`
  haveI := satD_torsionFree d
  haveI : Module.Free ℤ (P1 ⧸ satD d) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (satD d).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let r : P1 →ₗ[ℤ] satD d := (LinearMap.id - s ∘ₗ (satD d).mkQ).codRestrict (satD d) (by
    intro q
    rw [← Submodule.Quotient.mk_eq_zero]
    have := LinearMap.congr_fun hs (Submodule.Quotient.mk q)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at this
    simp [Submodule.Quotient.mk_sub, this])
  -- Step f/g: the functional on `P₁`
  refine ⟨-(fS ∘ₗ r), ?_⟩
  ext p
  have hdp : d p ∈ satD d := (mem_satD d _).2 ⟨realify P0 p, realMap_realify d p⟩
  have hr : r (d p) = ⟨d p, hdp⟩ := by
    apply Subtype.ext
    simp only [r, LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2 hdp, map_zero, sub_zero]
  show -((-(fS ∘ₗ r)) (d p)) = ψ p
  rw [LinearMap.neg_apply, neg_neg, LinearMap.comp_apply, hr]
  apply Int.cast_injective (α := ℝ)
  rw [intValued_apply]
  show lam (realify P1 (d p)) = (ψ p : ℝ)
  rw [← realMap_realify, hlamd, realExt_realify]

lemma h1CharHom_bijective [Module.Free ℤ P1] [Module.Finite ℤ P1] :
    Function.Bijective (h1CharHom d) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    induction w using QuotientAddGroup.induction_on with
    | H ψ =>
    have : ψ ∈ LinearMap.range (zRevD d) := h1CharOf_injective_mod d ψ hw
    exact (QuotientAddGroup.eq_zero_iff ψ).2 this
  · intro χ
    obtain ⟨ψ, hψ⟩ := h1CharOf_surjective d χ
    exact ⟨Submodule.Quotient.mk ψ, hψ⟩

/-- **AC8, degree 1 (middle degree, with torsion).** For a two-term complex `d : P₀ → P₁` with
`P₁` a finitely generated free abelian group (e.g. a finite projective `𝓞_K`-module) and `P₀`
arbitrary, `ContChar (H¹_cmp(P)) ≃+ H¹(R•) = P₀^∨ / {φ ∘ d}`.  The inverse sends `[ψ]` to the
character `[(q, x)] ↦ ψ_ℝ(x) mod ℤ`. -/
def h1_duality [Module.Free ℤ P1] [Module.Finite ℤ P1] : ContChar (H1cmp d) ≃+ zRevH1 d :=
  (AddEquiv.ofBijective (h1CharHom d) (h1CharHom_bijective d)).symm

lemma h1_duality_symm_apply [Module.Free ℤ P1] [Module.Finite ℤ P1] (ψ : P0 →ₗ[ℤ] ℤ)
    (z : Z1cmp d) :
    (h1_duality d).symm (Submodule.Quotient.mk ψ) (Submodule.Quotient.mk z) =
      ((realExt ψ z.1.2 : ℝ) : AddCircle (1 : ℝ)) := rfl

end Degree1

/-! ### Degree 0 -/

section Degree0

variable [TopologicalSpace P0]

/-- **AC8, degree 0.** For torsion-free `P₀`, `H⁰_cmp(P) = 0`, so its character group is trivial,
matching `H²(R•) = 0`. -/
def h0_duality [Module.IsTorsionFree ℤ P0] : ContChar (H0cmp d) ≃+ RevH2 where
  toFun _ := PUnit.unit
  invFun _ := 0
  left_inv χ := by
    ext x
    have hx : x = 0 := Subtype.ext (by
      have h := compactCone_h0 d
      have : (x : P0) ∈ (⊥ : Submodule ℤ P0) := h ▸ x.2
      exact (Submodule.mem_bot ℤ).1 this)
    subst hx
    simp
  right_inv _ := rfl
  map_add' _ _ := rfl

end Degree0

end ArithCoh
