module

public import RequestProject.Arith.ConeDuality

/-!
# Finite torsion duality (AC4) and the extension describing `H¹(R•)`

**AC4** (finite-presentation form).  Let `d : P₀ → P₁` be injective with `P₁` a finitely generated
free abelian group, so `0 → P₀ → P₁ → B → 0` is a free resolution of `B = coker d`, and
`H¹(R•) = coker (d^∨) = Ext¹_ℤ(B, ℤ)`.  With `T = torsion B` we construct an explicit group
isomorphism

  `Hom(T, ℝ/ℤ) ≃+ coker (d^∨)`          (`torsion_character_equiv`)

and the corresponding perfect pairing `T × coker (d^∨) → ℝ/ℤ`,

  `⟨[q], [ψ]⟩ = ψ(p) / n  mod ℤ`   whenever `n • q = d p`, `n ≠ 0`     (`torsionPairing_eq`).

This upgrades the equality of orders in `FiniteDuality.compact_discrete_torsion_duality` to an
actual isomorphism; for a nonsingular square integer matrix the whole cokernel is torsion.
The passage from `ℤ` to `𝓞_K` is through AC1: for `𝓞_K`-linear `d`, `coker (d^∨)` is identified
with `coker (r ↦ r ∘ d)` on codifferent duals by `revH1_equiv_zModel`.

**Extension for `H¹(R•)`** (`revH1_exact`).  For any `d` with `P₁` finitely generated free there
is a short exact sequence

  `0 → Hom(T, ℝ/ℤ) → H¹(R•) → Hom_ℤ(A, ℤ) → 0`,    `A = ker d`,

whose second map is restriction `[ψ] ↦ ψ|_A`.  It is derived from AC6 and AC8 (not assumed).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)

section Discrete

variable [TopologicalSpace P1] [DiscreteTopology P1]

/-- Pulling back a character of `T` along `h1Proj : H¹_cmp → T` gives a *continuous* character
(`P₁` is discrete). -/
def pullbackTorChar (τ : torCoker d →+ AddCircle (1 : ℝ)) : ContChar (H1cmp d) where
  toAddMonoidHom := τ.comp (h1Proj d).toAddMonoidHom
  continuous_toFun := by
    rw [continuous_quot_lift_iff]
    let S := {q : P1 // Submodule.Quotient.mk (p := LinearMap.range d) q ∈ torCoker d}
    let u : Z1cmp d → S := fun z => ⟨z.1.1, (h1ProjZ d z).2⟩
    have hu : Continuous u :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    let f : S → AddCircle (1 : ℝ) := fun s => τ ⟨_, s.2⟩
    exact (continuous_of_discreteTopology (f := f)).comp hu

@[simp] lemma pullbackTorChar_apply (τ : torCoker d →+ AddCircle (1 : ℝ)) (w : H1cmp d) :
    pullbackTorChar d τ w = τ (h1Proj d w) := rfl

/-- `τ ↦ τ ∘ h1Proj` as a group homomorphism. -/
def pullbackTorCharHom : (torCoker d →+ AddCircle (1 : ℝ)) →+ ContChar (H1cmp d) where
  toFun := pullbackTorChar d
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pullbackTorCharHom_injective : Function.Injective (pullbackTorCharHom d) := by
  intro τ τ' h
  ext t
  obtain ⟨w, rfl⟩ := (compactCone_h1_exact d).2.2 t
  have h' := congrArg (fun χ : ContChar (H1cmp d) => χ w) h
  simpa [pullbackTorCharHom] using h'

/-- A character of `H¹_cmp` killing the image of `A_ℝ/A` comes from `T`. -/
lemma exists_pullbackTorChar (χ : ContChar (H1cmp d))
    (hχ : ∀ w, χ (h1Incl d w) = 0) : ∃ τ, pullbackTorCharHom d τ = χ := by
  have hker : LinearMap.ker (h1Proj d) ≤ LinearMap.ker χ.toAddMonoidHom.toIntLinearMap := by
    intro w hw
    rw [LinearMap.exact_iff.1 (compactCone_h1_exact d).2.1] at hw
    obtain ⟨v, rfl⟩ := hw
    exact hχ v
  let e := (h1Proj d).quotKerEquivOfSurjective (compactCone_h1_exact d).2.2
  refine ⟨((LinearMap.ker (h1Proj d)).liftQ _ hker ∘ₗ e.symm.toLinearMap).toAddMonoidHom, ?_⟩
  ext w
  have : e.symm (h1Proj d w) = Submodule.Quotient.mk w := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [pullbackTorCharHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pullbackTorChar_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    this]
  rfl

end Discrete

/-! ### AC4 -/

section AC4

variable [Module.Free ℤ P1] [Module.Finite ℤ P1]

omit [Module.Free ℤ P1] [Module.Finite ℤ P1] in
/-- For injective `d`, `h1Proj : H¹_cmp → T` is bijective (`A = 0`). -/
lemma h1Proj_bijective_of_injective (hd : Function.Injective d) :
    Function.Bijective (h1Proj d) := by
  refine ⟨?_, (compactCone_h1_exact d).2.2⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.1 (compactCone_h1_exact d).2.1, eq_bot_iff]
  rintro _ ⟨w, rfl⟩
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
  have hz : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r a =>
      have : a = 0 := Subtype.ext (by
        have := a.2
        rw [LinearMap.mem_ker] at this
        exact hd (this.trans (map_zero d).symm))
      rw [this, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  subst hz
  simp

/-- **AC4 (finite torsion duality, finite-presentation form).** For injective `d : P₀ → P₁` with
`P₁` finitely generated free, the character group of the finite torsion `T = torsion (coker d)` is
isomorphic to `coker (d^∨) = H¹(R•) = Ext¹(coker d, ℤ)`.  (Actual maps; injectivity and
surjectivity are those of `h1_duality` and of `h1Proj`.) -/
def torsion_character_equiv (hd : Function.Injective d) :
    (torCoker d →+ AddCircle (1 : ℝ)) ≃+ zRevH1 d :=
  letI : TopologicalSpace P1 := ⊥
  haveI : DiscreteTopology P1 := ⟨rfl⟩
  (AddEquiv.ofBijective (pullbackTorCharHom d) ⟨pullbackTorCharHom_injective d, fun χ =>
    exists_pullbackTorChar d χ (fun w => by
      have hb := h1Proj_bijective_of_injective d hd
      have : h1Incl d w = 0 := by
        apply hb.1
        have := LinearMap.exact_iff.1 (compactCone_h1_exact d).2.1
        have hw : h1Incl d w ∈ LinearMap.ker (h1Proj d) := this ▸ LinearMap.mem_range_self _ w
        rw [LinearMap.mem_ker.1 hw, map_zero]
      rw [this, map_zero])⟩).trans (h1_duality d)

/-- The perfect pairing `T × coker (d^∨) → ℝ/ℤ` of AC4. -/
def torsionPairing (hd : Function.Injective d) (t : torCoker d) (w : zRevH1 d) :
    AddCircle (1 : ℝ) :=
  (torsion_character_equiv d hd).symm w t

/-- **Explicit formula for the AC4 pairing.** If `n • q = d p` with `n ≠ 0`, then
`⟨[q], [ψ]⟩ = ψ(p) / n mod ℤ`. -/
theorem torsionPairing_eq (hd : Function.Injective d) (ψ : P0 →ₗ[ℤ] ℤ) (q : P1) (p : P0)
    (n : ℤ) (hn : n ≠ 0) (hq : n • q = d p)
    (ht : Submodule.Quotient.mk (p := LinearMap.range d) q ∈ torCoker d) :
    torsionPairing d hd ⟨_, ht⟩ (Submodule.Quotient.mk ψ) = (((ψ p : ℝ) / n : ℝ) :
      AddCircle (1 : ℝ)) := by
  letI : TopologicalSpace P1 := ⊥
  haveI : DiscreteTopology P1 := ⟨rfl⟩
  have hmem : (q, (1 / (n : ℝ)) • realify P0 p) ∈ Z1cmp d := by
    rw [mem_Z1cmp, map_smul, realMap_realify, ← hq, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      smul_smul, show 1 / (n : ℝ) * n = 1 by field_simp, one_smul]
  have hproj : h1Proj d (Submodule.Quotient.mk ⟨_, hmem⟩) = ⟨_, ht⟩ := rfl
  -- the character attached to `[ψ]` pulled back along `h1Proj`
  set τ := (torsion_character_equiv d hd).symm (Submodule.Quotient.mk ψ) with hτ
  have key : pullbackTorCharHom d τ = h1CharOf d ψ := by
    have h1 : (torsion_character_equiv d hd) τ = Submodule.Quotient.mk ψ := by
      rw [hτ, AddEquiv.apply_symm_apply]
    have h2 : (h1_duality d).symm ((torsion_character_equiv d hd) τ) =
        pullbackTorCharHom d τ := by
      simp [torsion_character_equiv]
    rw [← h2, h1]
    rfl
  have := congrArg (fun χ : ContChar (H1cmp d) => χ (Submodule.Quotient.mk ⟨_, hmem⟩)) key
  simp only [pullbackTorCharHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pullbackTorChar_apply,
    hproj, h1CharOf_mk] at this
  rw [torsionPairing, ← hτ, this, map_smul, realExt_realify, smul_eq_mul]
  congr 1
  ring

end AC4

/-! ### The extension describing `H¹(R•)` -/

section RevH1Extension

variable [Module.Free ℤ P1] [Module.Finite ℤ P1]

/-- Restriction `H¹(R•) → A^∨`, `[ψ] ↦ ψ|_A`. -/
def revH1Restrict : zRevH1 d →ₗ[ℤ] (kerD d →ₗ[ℤ] ℤ) :=
  (LinearMap.range (zRevD d)).liftQ (LinearMap.lcomp ℤ ℤ (kerD d).subtype) (by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    have : d a = 0 := a.2
    simp [this])

omit [Module.Free ℤ P1] [Module.Finite ℤ P1] in
@[simp] lemma revH1Restrict_mk (ψ : P0 →ₗ[ℤ] ℤ) :
    revH1Restrict d (Submodule.Quotient.mk ψ) = ψ ∘ₗ (kerD d).subtype := rfl

/-- The inclusion `Hom(T, ℝ/ℤ) → H¹(R•)`, `τ ↦ (AC8)(τ ∘ h1Proj)`. -/
def revH1TorIncl : (torCoker d →+ AddCircle (1 : ℝ)) →+ zRevH1 d :=
  letI : TopologicalSpace P1 := ⊥
  haveI : DiscreteTopology P1 := ⟨rfl⟩
  (h1_duality d).toAddMonoidHom.comp (pullbackTorCharHom d)

omit [Module.Free ℤ P1] [Module.Finite ℤ P1] in
/-- The restriction of the character `h1CharOf ψ` to `A_ℝ/A` is the torus character of `ψ|_A`. -/
lemma h1CharOf_h1Incl [TopologicalSpace P1] (ψ : P0 →ₗ[ℤ] ℤ) (w : Torus (kerD d)) :
    h1CharOf d ψ (h1Incl d w) = torusChar (ψ ∘ₗ (kerD d).subtype) w := by
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
  rw [h1Incl_mk, h1CharOf_mk, torusChar_mk, h1InclZ_coe, realExt_comp]
  rfl

omit [Module.Free ℤ P1] [Module.Finite ℤ P1] in
/-- `A = ker d` is a direct summand of `P₀` when `P₁` is finitely generated free: every
functional on `A` extends to `P₀`. -/
lemma kerD_extend [Module.Free ℤ P1] [Module.Finite ℤ P1] (α : kerD d →ₗ[ℤ] ℤ) :
    ∃ ψ : P0 →ₗ[ℤ] ℤ, ψ ∘ₗ (kerD d).subtype = α := by
  haveI : Module.IsTorsionFree ℤ (LinearMap.range d) := inferInstance
  haveI : Module.Finite ℤ (LinearMap.range d) := inferInstance
  haveI : Module.Free ℤ (LinearMap.range d) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  let r : P0 →ₗ[ℤ] kerD d := (LinearMap.id - s ∘ₗ d.rangeRestrict).codRestrict (kerD d) (by
    intro p
    rw [LinearMap.mem_ker]
    have := LinearMap.congr_fun hs (d.rangeRestrict p)
    have h2 : d (s (d.rangeRestrict p)) = d p := congrArg Subtype.val this
    simp [h2])
  refine ⟨α ∘ₗ r, ?_⟩
  ext a
  have h1 : d.rangeRestrict a = 0 := Subtype.ext a.2
  have h2 : r a = a := Subtype.ext (by simp [r, h1])
  show α (r a) = α a
  rw [h2]

/-- **The extension describing `H¹(R•)`.** For `P₁` finitely generated free (and `P₀` arbitrary)
the sequence

  `0 → Hom(T, ℝ/ℤ) --revH1TorIncl--> H¹(R•) --revH1Restrict--> Hom_ℤ(A, ℤ) → 0`

is exact, where `T = torsion (coker d)` and `A = ker d`. -/
theorem revH1_exact :
    Function.Injective (revH1TorIncl d) ∧
      Function.Exact (revH1TorIncl d) (revH1Restrict d) ∧
      Function.Surjective (revH1Restrict d) := by
  letI : TopologicalSpace P1 := ⊥
  haveI : DiscreteTopology P1 := ⟨rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (h1_duality d).injective.comp (pullbackTorCharHom_injective d)
  · intro w
    obtain ⟨χ, rfl⟩ := (h1_duality d).surjective w
    induction hw : (h1_duality d) χ using QuotientAddGroup.induction_on generalizing χ with
    | H ψ =>
    have hχ : χ = h1CharOf d ψ := by
      rw [← (h1_duality d).symm_apply_apply χ, hw]; rfl
    subst hχ
    constructor
    · intro h0
      have h0' : ψ ∘ₗ (kerD d).subtype = 0 := by
        have := h0
        change revH1Restrict d (Submodule.Quotient.mk ψ) = 0 at this
        rwa [revH1Restrict_mk] at this
      obtain ⟨τ, hτ⟩ := exists_pullbackTorChar d (h1CharOf d ψ) (fun v => by
        rw [h1CharOf_h1Incl, h0']
        exact congrArg (fun χ : ContChar _ => χ v) (map_zero torusCharHom))
      exact ⟨τ, by simpa [revH1TorIncl, hτ] using hw⟩
    · rintro ⟨τ, hτ⟩
      have hτ' : pullbackTorCharHom d τ = h1CharOf d ψ := by
        apply (h1_duality d).injective
        rw [hw]
        exact hτ
      show revH1Restrict d (Submodule.Quotient.mk ψ) = 0
      rw [revH1Restrict_mk]
      apply torusCharHom_injective
      rw [map_zero]
      ext v
      show torusChar _ v = 0
      rw [← h1CharOf_h1Incl, ← hτ']
      simp only [pullbackTorCharHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pullbackTorChar_apply]
      have : h1Proj d (h1Incl d v) = 0 :=
        ((compactCone_h1_exact d).2.1 _).2 ⟨v, rfl⟩
      rw [this, map_zero]
  · intro α
    obtain ⟨ψ, hψ⟩ := kerD_extend d α
    exact ⟨Submodule.Quotient.mk ψ, hψ⟩

end RevH1Extension

end ArithCoh
