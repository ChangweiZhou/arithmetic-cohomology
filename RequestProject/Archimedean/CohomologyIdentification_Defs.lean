module

public import RequestProject.Archimedean.GagaComparison
public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# Gap #2, definitions: the canonical base-change map (cohomology identification)

For a determinant lattice `J : DetLattice K` (an S6 integral lattice), the base
change `↥J.ideal ⊗[𝓞 K] ℂ` carries a canonical `𝓞 K`-linear map to `ℂ` via the
embedding `σ`.  This file sets up the algebra, the evaluation map, and the
base-change map.  The isomorphism proof is in `CohomologyIdentification_BaseChange`.
-/

@[expose] public noncomputable section

open NumberField ArithCoh.Archimedean ArithCoh.Mumford.IntegralLinesOmegaSq
open TensorProduct

namespace ArithCoh.Archimedean.CohomologyIdentification

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (J : DetLattice K)
variable [Algebra (𝓞 K) ℂ]

/-- `ℂ` as an `𝓞 K`-algebra via `σ`. -/
noncomputable def sigmaAlg : Algebra (𝓞 K) ℂ :=
  RingHom.toAlgebra (σ.comp (algebraMap (𝓞 K) K))

/-- `σ` is injective (ring hom out of a field). -/
theorem sigma_injective : Function.Injective σ := by
  intro a b hab
  by_contra hne
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h2 : σ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  rw [map_eq_zero] at h2
  exact h1 h2

/-- The determinant lattice has a nonzero element. -/
theorem lat_ne_zero_exists : ∃ x : LatCoe J, x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply J.ne_zero
  apply FractionalIdeal.coe_ext
  have hbot : (J.ideal : Submodule (𝓞 K) K) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => congrArg Subtype.val (hcon ⟨x, hx⟩)
  rw [hbot]
  simp

/-- `σ` on the lattice, `𝓞 K`-linear (for an algebra with `σ`-action). -/
noncomputable def evalLin
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b)) :
    LatCoe J →ₗ[𝓞 K] ℂ where
  toFun x := σ x.val
  map_add' x y := map_add σ x.val y.val
  map_smul' r x := by
    have h1 : (r • x).val = algebraMap (𝓞 K) K r * x.val := rfl
    show σ (r • x).val = r • σ x.val
    rw [h1, map_mul, Algebra.smul_def, halg]

/-- The bilinear evaluation `(x, z) ↦ σ x.val * z`. -/
noncomputable def baseChangeBil
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b)) :
    LatCoe J →ₗ[𝓞 K] ℂ →ₗ[𝓞 K] ℂ where
  toFun x :=
    { toFun := fun z => σ x.val * z
      map_add' := fun z₁ z₂ => mul_add _ _ _
      map_smul' := fun r z => by
        show σ x.val * (r • z) = r • (σ x.val * z)
        simp only [Algebra.smul_def, mul_left_comm] }
  map_add' := fun x₁ x₂ => by
    ext z
    show σ (x₁ + x₂).val * z = σ x₁.val * z + σ x₂.val * z
    have h : (x₁ + x₂).val = x₁.val + x₂.val := rfl
    rw [h, map_add, add_mul]
  map_smul' := fun r x => by
    ext z
    show σ (r • x).val * z = r • (σ x.val * z)
    have h1 : (r • x).val = algebraMap (𝓞 K) K r * x.val := rfl
    rw [h1, map_mul, Algebra.smul_def, halg]
    ring

/-- The canonical base-change map. -/
noncomputable def baseChangeMap
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b)) :
    LatCoe J ⊗[𝓞 K] ℂ →ₗ[𝓞 K] ℂ :=
  TensorProduct.lift (baseChangeBil σ J halg)

@[simp]
theorem baseChangeMap_tmul
    (halg : ∀ b : 𝓞 K, algebraMap (𝓞 K) ℂ b = σ (algebraMap (𝓞 K) K b))
    (x : LatCoe J) (z : ℂ) :
    baseChangeMap σ J halg (x ⊗ₜ[𝓞 K] z) = σ x.val * z := rfl

end ArithCoh.Archimedean.CohomologyIdentification
