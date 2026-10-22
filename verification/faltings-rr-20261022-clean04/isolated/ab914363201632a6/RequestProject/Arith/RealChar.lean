module

public import RequestProject.Lattice.CompactDuality
public import RequestProject.Arith.Codifferent

/-!
# Realification, torus characters and the codifferent dual (AC2, AC3)

For an abelian group (`ℤ`-module) `M` we put `M_ℝ := ℝ ⊗[ℤ] M` with its *module topology*
(the canonical topology of a real vector space; for finitely generated `M` this is the usual
Euclidean topology of `ℝⁿ`).  It carries no metric and no chosen basis.  The *torus* of `M` is

  `T(M) := M_ℝ / M`     (quotient by the image of `m ↦ 1 ⊗ m`, with the quotient topology).

Main results:

* `realChar_lift`: every continuous additive character `χ : E → ℝ/ℤ` of a real topological
  vector space is `x ↦ c(x) mod ℤ` for a *unique* `ℝ`-linear `c`.  (Only continuity of
  `t ↦ χ (t • v)` is used; the lifting is reduced to the one-dimensional covering `ℝ → ℝ/ℤ` of
  `CompactDuality.character_lift`.)
* `integralFunctional`: `ℝ`-linear functionals on `M_ℝ` that are integral on `M` are exactly the
  base changes `φ_ℝ` of `ℤ`-linear `φ : M → ℤ`.
* **AC2** `torus_character_equiv_dual`: `ContChar (T(M)) ≃+ Hom_ℤ(M, ℤ)`, an explicit group
  isomorphism `φ ↦ ([x] ↦ φ_ℝ(x) mod ℤ)`.
* **AC3** `torus_character_equiv_codifferentDual`: for an `R`-module `M`,
  `ContChar (T(M)) ≃+ M† = Hom_R(M, Hom_ℤ(R, ℤ))` (AC2 followed by AC1).

These hold for an arbitrary abelian group `M` (no finiteness is needed for the group-theoretic
statement).  The topology on the character group itself (compact-open) is not treated: the
equivalences are isomorphisms of abstract groups between the group of *continuous* characters and
the (discrete) dual lattice.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-- The group of continuous characters `G → ℝ/ℤ` (the additive Pontryagin dual, as an abstract
group). -/
abbrev ContChar (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Type _ :=
  G →ₜ+ AddCircle (1 : ℝ)

/-! ### Realification -/

section Realif

variable (M : Type*) [AddCommGroup M]

/-- `M_ℝ = ℝ ⊗[ℤ] M` carries its module topology. -/
instance realifTopology : TopologicalSpace (ℝ ⊗[ℤ] M) := moduleTopology ℝ _

instance realifIsModuleTopology : IsModuleTopology ℝ (ℝ ⊗[ℤ] M) := ⟨rfl⟩

instance realifTopAddGroup : IsTopologicalAddGroup (ℝ ⊗[ℤ] M) :=
  IsModuleTopology.topologicalAddGroup ℝ _

instance realifContSMul : ContinuousSMul ℝ (ℝ ⊗[ℤ] M) :=
  IsModuleTopology.toContinuousSMul ℝ _

/-- The lattice embedding `ι : M → M_ℝ`, `m ↦ 1 ⊗ m`. -/
def realify : M →ₗ[ℤ] ℝ ⊗[ℤ] M := TensorProduct.mk ℤ ℝ M 1

variable {M}

@[simp] lemma realify_apply (m : M) : realify M m = (1 : ℝ) ⊗ₜ m := rfl

/-- Two `ℝ`-linear maps out of `M_ℝ` agreeing on the lattice `ι(M)` are equal. -/
lemma realif_ext {W : Type*} [AddCommGroup W] [Module ℝ W] {f g : ℝ ⊗[ℤ] M →ₗ[ℝ] W}
    (h : ∀ m, f (realify M m) = g (realify M m)) : f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  have : r ⊗ₜ[ℤ] m = r • ((1 : ℝ) ⊗ₜ[ℤ] m) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul]
  exact congrArg _ (h m)

/-- Realification of a `ℤ`-linear map, `f_ℝ = id_ℝ ⊗ f`. -/
abbrev realMap {N : Type*} [AddCommGroup N] (f : M →ₗ[ℤ] N) : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ ⊗[ℤ] N :=
  f.baseChange ℝ

@[simp] lemma realMap_realify {N : Type*} [AddCommGroup N] (f : M →ₗ[ℤ] N) (m : M) :
    realMap f (realify M m) = realify N (f m) := by
  simp [realMap, realify]

end Realif

/-! ### Lifting continuous characters of real vector spaces -/

section Lift

/-- A real number `a` with `t * a ∈ ℤ` for every real `t` is zero. -/
lemma real_eq_zero_of_forall_coe_mul (a : ℝ)
    (h : ∀ t : ℝ, ((t * a : ℝ) : AddCircle (1 : ℝ)) = 0) : a = 0 := by
  by_contra ha
  have h2 := h (1 / (2 * a))
  rw [show 1 / (2 * a) * a = (1 / 2 : ℝ) by field_simp] at h2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
  simp only [zsmul_eq_mul, mul_one] at hn
  have h3 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
  have h4 : (2 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- If `x mod ℤ = 0` then `x` is the integer `round x`. -/
lemma round_eq_of_coe_eq_zero {x : ℝ} (h : (x : AddCircle (1 : ℝ)) = 0) :
    ((round x : ℤ) : ℝ) = x := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
  simp only [zsmul_eq_mul, mul_one] at hn
  subst hn; simp

/-- A real-linear functional which is integer valued on a real subspace vanishes there;
formulated with values in `ℝ/ℤ`. -/
lemma linear_eq_zero_of_coe_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] ℝ)
    (x : E) (h : ∀ t : ℝ, ((c (t • x) : ℝ) : AddCircle (1 : ℝ)) = 0) : c x = 0 := by
  apply real_eq_zero_of_forall_coe_mul
  intro t
  simpa [map_smul] using h t

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- **Lifting characters of real topological vector spaces.** Every continuous additive
character `χ : E → ℝ/ℤ` is `x ↦ c(x) mod ℤ` for a unique `ℝ`-linear functional `c`. -/
theorem realChar_lift (χ : E →+ AddCircle (1 : ℝ)) (hχ : Continuous χ) :
    ∃! c : E →ₗ[ℝ] ℝ, ∀ x, χ x = (c x : AddCircle (1 : ℝ)) := by
  -- one-dimensional lifts along the lines `t ↦ t • v`
  have hline : ∀ v : E, ∃ a : ℝ, ∀ t : ℝ, χ (t • v) = ((t * a : ℝ) : AddCircle (1 : ℝ)) := by
    intro v
    let g : ℝ →+ AddCircle (1 : ℝ) := χ.comp (LinearMap.toSpanSingleton ℝ E v).toAddMonoidHom
    have hg : Continuous g := hχ.comp (continuous_id.smul continuous_const)
    obtain ⟨ℓ, hℓ, -⟩ := character_lift g hg
    refine ⟨ℓ 1, fun t => ?_⟩
    have := hℓ t
    simp only [g, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      LinearMap.toSpanSingleton_apply] at this
    rw [this, show t = t • (1 : ℝ) by simp, ℓ.map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  choose a ha using hline
  have hkey : ∀ b : ℝ, (∀ t : ℝ, ((t * b : ℝ) : AddCircle (1 : ℝ)) = 0) → b = 0 :=
    real_eq_zero_of_forall_coe_mul
  have hadd : ∀ v w, a (v + w) = a v + a w := by
    intro v w
    have := hkey (a (v + w) - a v - a w) (fun t => by
      have h1 := ha (v + w) t
      rw [smul_add, map_add, ha v t, ha w t] at h1
      rw [show t * (a (v + w) - a v - a w) = t * a (v + w) - t * a v - t * a w by ring,
        AddCircle.coe_sub, AddCircle.coe_sub, ← h1]
      abel)
    linarith
  have hsmul : ∀ (s : ℝ) v, a (s • v) = s * a v := by
    intro s v
    have := hkey (a (s • v) - s * a v) (fun t => by
      have h1 := ha (s • v) t
      rw [smul_smul, ha v (t * s)] at h1
      rw [show t * (a (s • v) - s * a v) = t * a (s • v) - t * s * a v by ring,
        AddCircle.coe_sub, ← h1, sub_self])
    linarith
  let c : E →ₗ[ℝ] ℝ := { toFun := a, map_add' := hadd, map_smul' := hsmul }
  refine ⟨c, fun x => ?_, fun c' hc' => ?_⟩
  · have := ha x 1
    rwa [one_smul, one_mul] at this
  · ext x
    have := hkey (c' x - c x) (fun t => by
      have h1 := hc' (t • x)
      have h2 := ha x t
      rw [c'.map_smul, smul_eq_mul] at h1
      rw [mul_sub, AddCircle.coe_sub, ← h1, h2]
      simp [c])
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk] at this ⊢
    linarith

/-- The (unique) real-linear lift of a continuous character. -/
def realCharLift (χ : E →ₜ+ AddCircle (1 : ℝ)) : E →ₗ[ℝ] ℝ :=
  Classical.choose (realChar_lift χ.toAddMonoidHom χ.continuous)

lemma realCharLift_spec (χ : E →ₜ+ AddCircle (1 : ℝ)) (x : E) :
    χ x = (realCharLift χ x : AddCircle (1 : ℝ)) :=
  (Classical.choose_spec (realChar_lift χ.toAddMonoidHom χ.continuous)).1 x

lemma realCharLift_unique (χ : E →ₜ+ AddCircle (1 : ℝ)) (c : E →ₗ[ℝ] ℝ)
    (hc : ∀ x, χ x = (c x : AddCircle (1 : ℝ))) : realCharLift χ = c :=
  ((Classical.choose_spec (realChar_lift χ.toAddMonoidHom χ.continuous)).2 c hc).symm

/-- The continuous character `x ↦ c(x) mod ℤ` of a linear functional `c` (continuous for the
module topology). -/
def charOfLinear {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsModuleTopology ℝ F] (c : F →ₗ[ℝ] ℝ) : F →ₜ+ AddCircle (1 : ℝ) where
  toFun x := (c x : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by simp
  continuous_toFun :=
    (AddCircle.continuous_mk' 1).comp (IsModuleTopology.continuous_of_linearMap c)

@[simp] lemma charOfLinear_apply {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsModuleTopology ℝ F] (c : F →ₗ[ℝ] ℝ) (x : F) :
    charOfLinear c x = (c x : AddCircle (1 : ℝ)) := rfl

end Lift

/-! ### Integral functionals and the `ℤ`-dual -/

section Integral

variable {M : Type*} [AddCommGroup M]

/-- The real extension `φ_ℝ : M_ℝ → ℝ` of a `ℤ`-linear functional `φ : M → ℤ`. -/
def realExt (φ : M →ₗ[ℤ] ℤ) : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ :=
  LinearMap.liftBaseChange ℝ ((Algebra.linearMap ℤ ℝ) ∘ₗ φ)

@[simp] lemma realExt_tmul (φ : M →ₗ[ℤ] ℤ) (r : ℝ) (m : M) :
    realExt φ (r ⊗ₜ m) = r * (φ m : ℝ) := by
  simp [realExt]

@[simp] lemma realExt_realify (φ : M →ₗ[ℤ] ℤ) (m : M) :
    realExt φ (realify M m) = (φ m : ℝ) := by
  simp [realify]

lemma realExt_add (φ ψ : M →ₗ[ℤ] ℤ) : realExt (φ + ψ) = realExt φ + realExt ψ :=
  realif_ext fun m => by simp

lemma realExt_neg (φ : M →ₗ[ℤ] ℤ) : realExt (-φ) = -realExt φ :=
  realif_ext fun m => by simp

lemma realExt_zero : realExt (0 : M →ₗ[ℤ] ℤ) = 0 :=
  realif_ext fun m => by simp

lemma realExt_comp {N : Type*} [AddCommGroup N] (φ : N →ₗ[ℤ] ℤ) (f : M →ₗ[ℤ] N) :
    realExt (φ ∘ₗ f) = realExt φ ∘ₗ realMap f :=
  realif_ext fun m => by simp

lemma realExt_injective : Function.Injective (realExt (M := M)) := by
  intro φ ψ h
  ext m
  have := congrArg (fun c => c (realify M m)) h
  simpa using this

/-- An `ℝ`-linear functional on `M_ℝ` that is integral on the lattice `ι(M)` is the real extension
of a unique `ℤ`-linear functional on `M`. -/
def integralFunctional (c : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ)
    (hc : ∀ m, ((c (realify M m) : ℝ) : AddCircle (1 : ℝ)) = 0) : M →ₗ[ℤ] ℤ where
  toFun m := round (c (realify M m))
  map_add' m m' := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, round_eq_of_coe_eq_zero (hc _), round_eq_of_coe_eq_zero (hc _),
      round_eq_of_coe_eq_zero (hc _), map_add, map_add]
  map_smul' n m := by
    apply Int.cast_injective (α := ℝ)
    rw [round_eq_of_coe_eq_zero (hc _), RingHom.id_apply, smul_eq_mul, Int.cast_mul,
      round_eq_of_coe_eq_zero (hc _), map_zsmul, map_zsmul c, zsmul_eq_mul]

lemma realExt_integralFunctional (c : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ)
    (hc : ∀ m, ((c (realify M m) : ℝ) : AddCircle (1 : ℝ)) = 0) :
    realExt (integralFunctional c hc) = c :=
  realif_ext fun m => by
    simp only [realExt_realify, integralFunctional, LinearMap.coe_mk, AddHom.coe_mk]
    exact round_eq_of_coe_eq_zero (hc m)

end Integral

/-! ### AC2: characters of the torus `M_ℝ / M` -/

section Torus

variable (M : Type*) [AddCommGroup M]

/-- The torus `T(M) = M_ℝ / M` (quotient topology). -/
abbrev Torus : Type _ := (ℝ ⊗[ℤ] M) ⧸ LinearMap.range (realify M)

variable {M}

/-- Continuity of a map out of a quotient module, checked upstairs. -/
lemma continuous_quot_lift_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (S : Submodule ℤ X) {Y : Type*} [TopologicalSpace Y] (f : X ⧸ S → Y) :
    Continuous f ↔ Continuous (f ∘ S.mkQ) :=
  (Topology.IsQuotientMap.continuous_iff isQuotientMap_quot_mk)

/-- The character `[x] ↦ φ_ℝ(x) mod ℤ` of the torus attached to `φ ∈ Hom_ℤ(M, ℤ)`.
Well defined because `φ_ℝ(1 ⊗ m) = φ(m) ∈ ℤ`. -/
def torusChar (φ : M →ₗ[ℤ] ℤ) : ContChar (Torus M) where
  toAddMonoidHom :=
    (LinearMap.range (realify M)).liftQ
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).toIntLinearMap ∘ₗ
          (realExt φ).restrictScalars ℤ)
      (by
        rintro _ ⟨m, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.coe_restrictScalars, realExt_realify, AddMonoidHom.coe_toIntLinearMap,
          QuotientAddGroup.mk'_apply]
        exact (AddCircle.coe_eq_zero_iff 1).2 ⟨φ m, by simp⟩) |>.toAddMonoidHom
  continuous_toFun := by
    rw [continuous_quot_lift_iff]
    exact (AddCircle.continuous_mk' 1).comp
      (IsModuleTopology.continuous_of_linearMap (R := ℝ) (realExt φ))

@[simp] lemma torusChar_mk (φ : M →ₗ[ℤ] ℤ) (x : ℝ ⊗[ℤ] M) :
    torusChar φ (Submodule.Quotient.mk x) = ((realExt φ x : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- `φ ↦ torusChar φ` as a group homomorphism. -/
def torusCharHom : (M →ₗ[ℤ] ℤ) →+ ContChar (Torus M) where
  toFun := torusChar
  map_zero' := by
    ext x; induction x using Submodule.Quotient.induction_on; simp [realExt_zero]
  map_add' φ ψ := by
    ext x; induction x using Submodule.Quotient.induction_on
    simp [realExt_add]

lemma torusCharHom_injective : Function.Injective (torusCharHom (M := M)) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  ext m
  have h : ∀ t : ℝ, ((realExt φ (t • realify M m) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro t
    have := congrArg (fun χ : ContChar (Torus M) => χ (Submodule.Quotient.mk (t • realify M m)))
      hφ
    simpa [torusCharHom] using this
  have := linear_eq_zero_of_coe_eq_zero (realExt φ) (realify M m) h
  simpa using this

lemma torusCharHom_surjective : Function.Surjective (torusCharHom (M := M)) := by
  intro χ
  let χ' : (ℝ ⊗[ℤ] M) →ₜ+ AddCircle (1 : ℝ) :=
    χ.comp ⟨(LinearMap.range (realify M)).mkQ.toAddMonoidHom,
      (Submodule.isOpenQuotientMap_mkQ _).continuous⟩
  let c := realCharLift χ'
  have hc : ∀ m, ((c (realify M m) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro m
    rw [← realCharLift_spec χ']
    show χ (Submodule.Quotient.mk (realify M m)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ m), map_zero]
  refine ⟨integralFunctional c hc, ?_⟩
  ext x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
  simp only [torusCharHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, torusChar_mk,
    realExt_integralFunctional]
  exact (realCharLift_spec χ' x).symm

/-- **AC2 (torus character duality).** For every abelian group `M`, the continuous characters of
the torus `T(M) = M_ℝ / M` form a group canonically isomorphic to `Hom_ℤ(M, ℤ)`.  The inverse map is
`φ ↦ ([x] ↦ φ_ℝ(x) mod ℤ)` (`torusChar`); the forward map lifts `χ` to the unique real functional
`c` with `χ = c mod ℤ` and restricts it to the lattice. -/
def torus_character_equiv_dual : ContChar (Torus M) ≃+ (M →ₗ[ℤ] ℤ) :=
  (AddEquiv.ofBijective torusCharHom ⟨torusCharHom_injective, torusCharHom_surjective⟩).symm

lemma torus_character_equiv_dual_symm_apply (φ : M →ₗ[ℤ] ℤ) :
    (torus_character_equiv_dual (M := M)).symm φ = torusChar φ := rfl

/-- **AC3 (torus characters and the codifferent dual).** For a module `M` over a commutative ring
`R` (e.g. `R = 𝓞_K`), the continuous characters of `T(M) = M_ℝ / M` are canonically the
codifferent dual `M† = Hom_R(M, Hom_ℤ(R, ℤ))`: AC2 followed by the inverse of AC1.  No
self-duality `M ≃ M†` is assumed. -/
def torus_character_equiv_codifferentDual (R : Type*) [CommRing R] [Module R M] :
    ContChar (Torus M) ≃+ CodifferentDual ℤ R M :=
  torus_character_equiv_dual.trans (codifferentDual_equiv_zDual R M).symm.toAddEquiv

/-- Explicit form of AC3: the codifferent functional `f ∈ M†` corresponds to the character
`[x] ↦ (f(·)(1))_ℝ(x) mod ℤ`. -/
lemma torus_character_equiv_codifferentDual_symm_apply (R : Type*) [CommRing R] [Module R M]
    (f : CodifferentDual ℤ R M) :
    (torus_character_equiv_codifferentDual R).symm f = torusChar (codifferentDualEquiv f) := rfl

end Torus

end ArithCoh
