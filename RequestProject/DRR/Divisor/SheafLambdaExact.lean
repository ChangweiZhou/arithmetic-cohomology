module

public import RequestProject.DRR.LambdaExact
public import RequestProject.PNCohomology.LESFiniteness
public import RequestProject.BaseLinear.OKModel

/-!
# SheafLambdaExact: λ-classes of sheaves on short exact sequences

Let `0 → F₁ → F₂ → F₃ → 0` be a short exact sequence of abelian sheaves on a topological space `X`.
Suppose a Dedekind domain `R` acts compatibly on the three sheaves by sheaf endomorphisms; this is
the setting of `ArithCoh.SheafCoh.extConnR`. For an open `U`, Mathlib's derived-functor sheaf
cohomology has the `R`-linear long exact sequence (`H'mapR`, `extConnR`)

`0 → H⁰(U,F₁) → H⁰(U,F₂) → H⁰(U,F₃) → H¹(U,F₁) → H¹(U,F₂) → H¹(U,F₃) → H²(U,F₁)`.

No Čech complex is involved anywhere in this file.

* `H'mapR_f_zero_injective`, `range_extConnR_eq_ker_H'mapR_f`: the two exactness statements that
  `LESFiniteness.lean` does not yet record. They are injectivity on `H⁰`, from
  `Ext.postcomp_mk₀_injective_of_mono`, and exactness at `H^{q+1}(F₁)`, from
  `Ext.covariant_sequence_exact₁`.
* `sheafLambdaClass K ρ U = Det H⁰(U,F) · (Det H¹(U,F))⁻¹ ∈ Pic R`.
* **`sheafLambdaClass_exact` (SheafLambdaExact).** If `H²(U,F₁) = 0` and the `H⁰`, `H¹` are finite,
  the six-term exact sequence is fed directly to `modDet_six`. The result is
  `sheafLambdaClass F₂ = sheafLambdaClass F₁ · sheafLambdaClass F₃`.
* `sheafLambdaClass_exact_of_surjective`: the same conclusion whenever `H¹(U,F₂) → H¹(U,F₃)` is
  surjective.
* `sheafLambdaClass_exact_of_H1_subsingleton`: if `H¹(U,F₃) = 0`, then
  `sheafLambdaClass F₂ = sheafLambdaClass F₁ · Det H⁰(U,F₃)`, with no condition on `H²(U,F₁)`.
* `modelLambdaClass_eq_sheafLambdaClass`: for a line bundle `L` on a scheme over `Spec R`, the
  class of any finite projective model of its `R`-linear Čech complex is
  `sheafLambdaClass K (baseAction φ L) ⊤`. This uses the existing Čech-to-sheaf equivalences.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace Limits ArithCoh.SheafCoh

namespace ArithCoh.DRR

section LES

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (ρ₁ : SheafRAction R S.X₁) (ρ₂ : SheafRAction R S.X₂)
  (ρ₃ : SheafRAction R S.X₃)
  (hf : ∀ r, ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r) (hg : ∀ r, ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r)
  (U : Opens X)

include hS in
/-- **`H⁰(U, F₁) → H⁰(U, F₂)` is injective** (`F₁ → F₂` is a monomorphism). -/
theorem H'mapR_f_zero_injective : Function.Injective (H'mapR ρ₁ ρ₂ S.f hf 0 U) := by
  haveI := hS.mono_f
  exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ S.f

/-- **Exactness of `H^q(F₃) → H^{q+1}(F₁) → H^{q+1}(F₂)`.** -/
theorem range_extConnR_eq_ker_H'mapR_f (q : ℕ) :
    LinearMap.range (extConnR hS ρ₁ ρ₂ ρ₃ hf hg q U) =
      LinearMap.ker (H'mapR ρ₁ ρ₂ S.f hf (q + 1) U) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, extConnR_apply, H'mapR_apply, H'map_apply,
      Abelian.Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp,
      Abelian.Ext.comp_zero]
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS (x : S.X₁.H' (q + 1) U)
      (LinearMap.mem_ker.1 hx) rfl
    exact ⟨y, hy⟩

variable [IsDomain R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **The λ-class of an `R`-linear sheaf on `U`**: `Det H⁰(U, F) · (Det H¹(U, F))⁻¹`, torsion in
`H¹` included. It is the class of `RΓ(U, F)` when `H^q(U, F) = 0` for `q ≥ 2`. -/
def sheafLambdaClass {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (ρ : SheafRAction R F) (U : Opens X) [Module.Finite R (RH ρ 0 U)]
    [Module.Finite R (RH ρ 1 U)] : CommRing.Pic R :=
  modDet K (RH ρ 0 U) * (modDet K (RH ρ 1 U))⁻¹

include hS hf hg in
/-- **SheafLambdaExact, surjective form.** For a short exact sequence of `R`-linear sheaves whose
`H¹(U, F₂) → H¹(U, F₃)` is surjective, with finite `H⁰`, `H¹`, the six-term part of the long exact
cohomology sequence gives `λ(F₂) = λ(F₁) · λ(F₃)` in `Pic R`. -/
theorem sheafLambdaClass_exact_of_surjective
    (hsurj : Function.Surjective (H'mapR ρ₂ ρ₃ S.g hg 1 U))
    [Module.Finite R (RH ρ₁ 0 U)] [Module.Finite R (RH ρ₁ 1 U)]
    [Module.Finite R (RH ρ₂ 0 U)] [Module.Finite R (RH ρ₂ 1 U)]
    [Module.Finite R (RH ρ₃ 0 U)] [Module.Finite R (RH ρ₃ 1 U)] :
    sheafLambdaClass K ρ₂ U = sheafLambdaClass K ρ₁ U * sheafLambdaClass K ρ₃ U := by
  have hsix := modDet_six K
    (H'mapR ρ₁ ρ₂ S.f hf 0 U) (H'mapR ρ₂ ρ₃ S.g hg 0 U)
    (extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 U : RH ρ₃ 0 U →ₗ[R] RH ρ₁ 1 U)
    (H'mapR ρ₁ ρ₂ S.f hf 1 U) (H'mapR ρ₂ ρ₃ S.g hg 1 U)
    (H'mapR_f_zero_injective hS ρ₁ ρ₂ hf U)
    (LinearMap.exact_iff.2 (range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 0 U).symm)
    (LinearMap.exact_iff.2 (range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 U).symm)
    (LinearMap.exact_iff.2 (range_extConnR_eq_ker_H'mapR_f hS ρ₁ ρ₂ ρ₃ hf hg U 0).symm)
    (LinearMap.exact_iff.2 (range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 1 U).symm)
    hsurj
  exact commGroup_six hsix

include hS hf hg in
/-- **SheafLambdaExact.** For a short exact sequence of `R`-linear sheaves with `H²(U, F₁) = 0`
and finite `H⁰`, `H¹`, the six-term sequence of the long exact cohomology sequence gives
`λ(F₂) = λ(F₁) · λ(F₃)` in `Pic R`. -/
theorem sheafLambdaClass_exact (h2 : Subsingleton (RH ρ₁ 2 U))
    [Module.Finite R (RH ρ₁ 0 U)] [Module.Finite R (RH ρ₁ 1 U)]
    [Module.Finite R (RH ρ₂ 0 U)] [Module.Finite R (RH ρ₂ 1 U)]
    [Module.Finite R (RH ρ₃ 0 U)] [Module.Finite R (RH ρ₃ 1 U)] :
    sheafLambdaClass K ρ₂ U = sheafLambdaClass K ρ₁ U * sheafLambdaClass K ρ₃ U := by
  haveI : Subsingleton (RH ρ₁ (1 + 1) U) := h2
  refine sheafLambdaClass_exact_of_surjective hS ρ₁ ρ₂ ρ₃ hf hg U K ?_
  rw [← LinearMap.range_eq_top, range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg 1 U,
    LinearMap.ker_eq_top]
  ext x
  exact Subsingleton.elim _ _

include hS hf hg in
/-- **Insertion form of SheafLambdaExact.** If `H¹(U, F₃) = 0`, then
`λ(F₂) = λ(F₁) · Det H⁰(U, F₃)`. No vanishing of `H²(U, F₁)` is needed: `H¹(U, F₂) → H¹(U, F₃)`
is surjective onto the zero module. -/
theorem sheafLambdaClass_exact_of_H1_subsingleton (h31 : Subsingleton (RH ρ₃ 1 U))
    [Module.Finite R (RH ρ₁ 0 U)] [Module.Finite R (RH ρ₁ 1 U)]
    [Module.Finite R (RH ρ₂ 0 U)] [Module.Finite R (RH ρ₂ 1 U)]
    [Module.Finite R (RH ρ₃ 0 U)] [Module.Finite R (RH ρ₃ 1 U)] :
    sheafLambdaClass K ρ₂ U = sheafLambdaClass K ρ₁ U * modDet K (RH ρ₃ 0 U) := by
  rw [sheafLambdaClass_exact_of_surjective hS ρ₁ ρ₂ ρ₃ hf hg U K
    (fun y => ⟨0, Subsingleton.elim _ _⟩)]
  unfold sheafLambdaClass
  rw [modDet_subsingleton K (RH ρ₃ 1 U), inv_one, mul_one]

end LES

section Schemes

open AlgebraicGeometry ArithCoh.Curves

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Bridge to the model λ-class.** For a line bundle `L` trivialised on a finite affine cover,
every finite projective model of its `R`-linear Čech complex has class
`sheafLambdaClass K (baseAction φ L) ⊤ = Det H⁰(X, L) · (Det H¹(X, L))⁻¹`. -/
theorem modelLambdaClass_eq_sheafLambdaClass (φ : R →+* Γ(X, ⊤)) {L : X.Modules}
    {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘) [Module.Finite R (HR φ L 0)]
    [Module.Finite R (HR φ L 1)] (M : ArithCoh.FiniteProjectiveModel R (cechComplexR φ L 𝔘)) :
    modelLambdaClass K M = sheafLambdaClass K (baseAction φ L) ⊤ := by
  rw [modelLambdaClass_eq_modelCohomology]
  show _ = modDet K (HR φ L 0) * (modDet K (HR φ L 1))⁻¹
  rw [modDet_congr K (M.H0_equiv.trans (cechComplexR_H0_sheaf φ L 𝔘)),
    modDet_congr K (M.H1_equiv.trans (cechComplexR_H1_sheaf φ A))]

end Schemes

end ArithCoh.DRR
