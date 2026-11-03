import RequestProject.Deligne.BaseSplitting
import RequestProject.BaseLinear.OKModel
import RequestProject.SheafCohomology.Flasque
import RequestProject.ProjectiveFiniteness.ProjectiveCohomology
import RequestProject.ClosedImmersion.GlobalCoherence
import RequestProject.ClosedImmersion.ProjectiveChartModules
import RequestProject.ClosedImmersion.DerivedTransport

/-!
# The geometric input for `det Rf_*` (D1e, part 2)

This applies D1d/D1e to the *actual* `R`-linear Čech complex `cechComplexR φ L 𝔘 : C⁰ → Ž¹` of
`main` (`BaseLinear/SchemeAction.lean`). Here `L` is a line bundle on a scheme `X` over `Spec R`,
trivialized on a finite affine cover `𝔘`. The cohomology of that complex is `H⁰(X, L)` and
`H¹(X, L)` (Mathlib's derived-functor cohomology, `R`-linearly).

* **Flat Čech terms.**
  - `cechC0_flat`, `cechC1_flat`: if `f : X → Spec R` is flat and `X` is separated, the Čech
    cochains `C⁰ = ∏ L(Uᵢ)` and `C¹ = ∏ L(Uᵢ ∩ Uⱼ)` are flat `R`-modules. This uses `main`'s
    `flat_ΓR_of_flat` and the local frames.
  - `z1Equiv` (any abelian sheaf with an `R`-action): for a cover by **two** opens, the cocycles
    `Ž¹` are `L(U₀ ∩ U₁)`. Hence `cechZ1_flat`: `Ž¹` is flat.
* **Finitely generated cohomology.**
  - `projective_HR_finite`: for `X` closed in `ℙᴺ_R`, with `R` noetherian, every `Hᵠ(X, L)` is
    finite.
  - `cech_H0_finite`, `cech_H1_finite`: the same for the cohomology of the Čech complex.
  - This reuses `main`'s projective finiteness: `projective_fp_sheaf_cohomology_finite`,
    `closedImmersion_pushforward_isFinitePresentation`, and
    `closedImmersion_sheafH_overBase_linearEquiv`.
* **`curve_universal_model`.** Let `X ⊂ ℙᴺ_R` be closed and flat over a noetherian `R`, and let
  `L` be trivialized on a cover by two affine opens. Then the actual Čech complex of `L` has a
  perfect model `(P⁰ → Rⁿ)` with the following properties:
  - it is a quasi-isomorphism after every base change;
  - its ranks are constant on each piece of the finite splitting `R ≅ ∏_v R[1/e_v]` of D1e;
  - its cohomology is `H⁰(X, L)` and `H¹(X, L)`.

  So `det Rf_* L` is defined, model-independently and compatibly with base change (D1c/D1d), for
  every such curve. No connectedness of `Spec R` is assumed.

**Still open.** These are listed in `docs/DELIGNE_FORMALIZATION_STATUS.md`:
* covers by three or more opens, where flatness of `Ž¹` needs `Hᵠ = 0` for `q ≥ 2`;
* proper curves that are not projective;
* the identification of `C ⊗_R S` with the Čech complex of `X ×_R S`, which is scheme-level
  base change.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Module TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.Deligne

/-- A finite product of flat modules is flat. -/
lemma flat_pi_fintype {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Flat R (M i)] :
    Module.Flat R (∀ i, M i) := by
  classical
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι M).symm

/-! ### Cocycles of a two-open cover -/

section TwoOpen

universe u v

variable {X : TopCat.{u}} {R : Type v} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : SheafRAction R F)
  {κ : Type u} (W : κ → Opens X)

lemma cocycle_of_mem {ρ : SheafRAction R F} {c : RC1 ρ W} (hc : c ∈ RZ1 ρ W) (i j k : κ) :
    sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k) := by
  have h : cechD1 F W c = 0 := hc
  have := congrFun (congrFun (congrFun h i) j) k
  rw [cechD1_apply] at this
  exact sub_eq_zero.mp this

lemma cocycle_swap' {ρ : SheafRAction R F} {c : RC1 ρ W} (hc : c ∈ RZ1 ρ W) (i j : κ) :
    c j i = -sres F (le_inf inf_le_right inf_le_left : W j ⊓ W i ≤ W i ⊓ W j) (c i j) := by
  apply sres_injective_of_le F (triple_le₁₂ W j i j) (le_inf le_rfl inf_le_left)
  have e := cocycle_of_mem W hc j i j
  rw [cocycle_diag (cocycle_of_mem W hc) j, map_zero, add_eq_zero_iff_eq_neg] at e
  rw [map_neg, sres_sres]
  exact e

variable (i0 i1 : κ)

/-- `c ↦ c₀₁`, from cocycles to sections over `W₀ ∩ W₁`. -/
def z1Proj : RZ1 ρ W →ₗ[R] RSec ρ (W i0 ⊓ W i1) :=
  ((LinearMap.proj i1 : (∀ j, RSec ρ (W i0 ⊓ W j)) →ₗ[R] _) ∘ₗ
    (LinearMap.proj i0 : RC1 ρ W →ₗ[R] _)) ∘ₗ (RZ1 ρ W).subtype

lemma z1Proj_apply (c : RZ1 ρ W) : z1Proj ρ W i0 i1 c = (c : RC1 ρ W) i0 i1 := rfl

variable {i0 i1} (hne : i0 ≠ i1) (hcov : ∀ i, i = i0 ∨ i = i1)
include hne hcov

theorem z1Proj_injective : Function.Injective (z1Proj ρ W i0 i1) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  rw [z1Proj_apply] at hc0
  apply Subtype.ext
  funext i j
  have hc := c.2
  rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl
  · exact cocycle_diag (cocycle_of_mem W hc) _
  · exact hc0
  · rw [cocycle_swap' W hc, hc0, map_zero, neg_zero]; rfl
  · exact cocycle_diag (cocycle_of_mem W hc) _

lemma two_le (i j : κ) (h : i ≠ j) : W i ⊓ W j ≤ W i0 ⊓ W i1 := by
  rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl
  · exact absurd rfl h
  · exact le_rfl
  · exact le_inf inf_le_right inf_le_left
  · exact absurd rfl h

theorem z1Proj_surjective : Function.Surjective (z1Proj ρ W i0 i1) := by
  classical
  intro s
  let c : RC1 ρ W := fun i j =>
    if h : i = j then 0 else
      if i = i0 then sres F (two_le W hne hcov i j h) s else -sres F (two_le W hne hcov i j h) s
  have hc : c ∈ RZ1 ρ W := by
    change cechD1 F W c = 0
    funext i j k
    rw [cechD1_apply]
    rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl <;>
      rcases hcov k with rfl | rfl <;>
      simp [c, hne, Ne.symm hne, sres_sres]
  refine ⟨⟨c, hc⟩, ?_⟩
  rw [z1Proj_apply]
  simp only [c, dif_neg hne, if_pos rfl]
  exact sres_refl F _ s

/-- **For a cover by two opens, `Ž¹ ≅ F(W₀ ∩ W₁)`.** -/
def z1Equiv : RZ1 ρ W ≃ₗ[R] RSec ρ (W i0 ⊓ W i1) :=
  LinearEquiv.ofBijective (z1Proj ρ W i0 i1)
    ⟨z1Proj_injective ρ W hne hcov, z1Proj_surjective ρ W hne hcov⟩

end TwoOpen

/-! ### Flat Čech terms -/

section FlatCech

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
  {L : X.Modules} {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘)
include A

/-- **`C⁰ = ∏ L(Uᵢ)` is flat** over `R` for `X` flat over `Spec R`. -/
theorem cechC0_flat : Module.Flat R (RC0 (baseAction (baseHom f) L) 𝔘.U) := by
  haveI : ∀ i, Module.Flat R (ΓR (baseHom f) (𝔘.U i)) := fun i => flat_ΓR_of_flat f (𝔘.isAffine i)
  haveI := Fintype.ofFinite 𝔘.ι
  haveI : Module.Flat R (RCoord0 (baseHom f) 𝔘.U) := flat_pi_fintype _
  exact Module.Flat.of_linearEquiv (frameC0R (baseHom f) A)

/-- **`C¹ = ∏ L(Uᵢ ∩ Uⱼ)` is flat** over `R` for `X` separated and flat over `Spec R`. -/
theorem cechC1_flat [X.IsSeparated] : Module.Flat R (RC1 (baseAction (baseHom f) L) 𝔘.U) := by
  haveI : ∀ i j, Module.Flat R (ΓR (baseHom f) (𝔘.U i ⊓ 𝔘.U j)) := fun i j =>
    flat_ΓR_of_flat f (𝔘.isAffine_inf i j)
  haveI := Fintype.ofFinite 𝔘.ι
  haveI : ∀ i, Module.Flat R (∀ j, ΓR (baseHom f) (𝔘.U i ⊓ 𝔘.U j)) := fun i => flat_pi_fintype _
  haveI : Module.Flat R (RCoord1 (baseHom f) 𝔘.U) := flat_pi_fintype _
  exact Module.Flat.of_linearEquiv (frameC1R (baseHom f) A)

/-- **`Ž¹` is flat** for a cover by two affine opens. -/
theorem cechZ1_flat [X.IsSeparated] {i0 i1 : 𝔘.ι} (hne : i0 ≠ i1) (hcov : ∀ i, i = i0 ∨ i = i1) :
    Module.Flat R (RZ1 (baseAction (baseHom f) L) 𝔘.U) := by
  classical
  haveI := cechC1_flat f A
  set ρ := baseAction (baseHom f) L
  have hS : Module.Flat R (RSec ρ (𝔘.U i0 ⊓ 𝔘.U i1)) := by
    let ι1 : RSec ρ (𝔘.U i0 ⊓ 𝔘.U i1) →ₗ[R] RC1 ρ 𝔘.U :=
      LinearMap.single R (fun i => ∀ j, RSec ρ (𝔘.U i ⊓ 𝔘.U j)) i0 ∘ₗ
        LinearMap.single R (fun j => RSec ρ (𝔘.U i0 ⊓ 𝔘.U j)) i1
    let π1 : RC1 ρ 𝔘.U →ₗ[R] RSec ρ (𝔘.U i0 ⊓ 𝔘.U i1) :=
      (LinearMap.proj i1 : (∀ j, RSec ρ (𝔘.U i0 ⊓ 𝔘.U j)) →ₗ[R] _) ∘ₗ
        (LinearMap.proj i0 : RC1 ρ 𝔘.U →ₗ[R] _)
    refine Module.Flat.of_retract ι1 π1 ?_
    ext x
    simp [ι1, π1]
  exact Module.Flat.of_linearEquiv (z1Equiv ρ 𝔘.U hne hcov)

end FlatCech

/-! ### Finitely generated cohomology for projective schemes over a noetherian base -/

section Finite

open ArithCoh.Projective ArithCoh.ClosedImmersion ArithCoh.ProjectiveFiniteness

variable {R : Type} [CommRing R] [IsNoetherianRing R] {N : ℕ} {X : Scheme.{0}} [X.IsSeparated]
  (i : X ⟶ space R N) [IsClosedImmersion i] {L : X.Modules} {𝔘 : FiniteAffineCover X}
  (A : LineBundleAtlas L 𝔘)
include A

/-- **Coherence of `Rf_*`** for `X ⊂ ℙᴺ_R`: every `Hᵠ(X, L)` is a finite `R`-module. -/
theorem projective_HR_finite (q : ℕ) :
    Module.Finite R (HR (baseHom (i ≫ structureMap R N)) L q) := by
  haveI := projectiveSpace_isLocallyNoetherian R N
  haveI := closedImmersion_pushforward_isFinitePresentation i L A
  haveI := projective_fp_sheaf_cohomology_finite R N ((Scheme.Modules.pushforward i).obj L) q
  exact Module.Finite.equiv (closedImmersion_sheafH_overBase_linearEquiv i L q (structureMap R N))

theorem cech_H0_finite :
    Module.Finite R (TwoTermH0 (cechComplexR (baseHom (i ≫ structureMap R N)) L 𝔘)) := by
  haveI := projective_HR_finite i A 0
  exact Module.Finite.equiv (cechComplexR_H0_sheaf _ L 𝔘).symm

theorem cech_H1_finite :
    Module.Finite R (TwoTermH1 (cechComplexR (baseHom (i ≫ structureMap R N)) L 𝔘)) := by
  haveI := projective_HR_finite i A 1
  exact Module.Finite.equiv (cechComplexR_H1_sheaf _ A).symm

/-- **Universal perfect models of `Rf_* L` for projective flat curves** (no connectedness of
`Spec R`). For `X ⊂ ℙᴺ_R` closed and flat over a noetherian ring, and `L` trivialized on a cover
by two affine opens, the actual Čech complex `dC` of `L` satisfies all hypotheses of
`exists_universal_model_split`, and its cohomology is `H⁰(X, L)` and `H¹(X, L)`. -/
theorem curve_universal_model [Flat (i ≫ structureMap R N)] {i0 i1 : 𝔘.ι} (hne : i0 ≠ i1)
    (hcov : ∀ j, j = i0 ∨ j = i1) :
    let dC := cechComplexR (baseHom (i ≫ structureMap R N)) L 𝔘
    Module.Flat R (RC0 (baseAction (baseHom (i ≫ structureMap R N)) L) 𝔘.U) ∧
    Module.Flat R (RZ1 (baseAction (baseHom (i ≫ structureMap R N)) L) 𝔘.U) ∧
    Module.Finite R (LinearMap.ker dC) ∧ Module.Finite R (TwoTermH1 dC) ∧
    Nonempty (TwoTermH0 dC ≃ₗ[R] HR (baseHom (i ≫ structureMap R N)) L 0) ∧
    Nonempty (TwoTermH1 dC ≃ₗ[R] HR (baseHom (i ≫ structureMap R N)) L 1) := by
  intro dC
  exact ⟨cechC0_flat _ A, cechZ1_flat _ A hne hcov, cech_H0_finite i A, cech_H1_finite i A,
    ⟨cechComplexR_H0_sheaf _ L 𝔘⟩, ⟨cechComplexR_H1_sheaf _ A⟩⟩

set_option maxHeartbeats 4000000 in
/-- The resulting model, through D1e's `exists_universal_model_split`. -/
theorem curve_universal_model_split [Flat (i ≫ structureMap R N)] {i0 i1 : 𝔘.ι} (hne : i0 ≠ i1)
    (hcov : ∀ j, j = i0 ∨ j = i1) :
    let dC := cechComplexR (baseHom (i ≫ structureMap R N)) L 𝔘
    haveI := cechC0_flat (i ≫ structureMap R N) A
    haveI := cechZ1_flat (i ≫ structureMap R N) A hne hcov
    haveI := cech_H0_finite i A
    haveI := cech_H1_finite i A
    IsQIso (mumD dC) dC (mumU0 dC) (mumF dC) ∧
    (∀ (S : Type) [CommRing S] [Algebra R S],
        IsQIso ((mumD dC).baseChange S) (dC.baseChange S) ((mumU0 dC).baseChange S)
          ((mumF dC).baseChange S)) ∧
    (∑ v ∈ rankValues R (mumP0 dC), rankIdem R (mumP0 dC) v = 1) ∧
    Function.Bijective (fun r : R => fun v : rankValues R (mumP0 dC) =>
      algebraMap R (Localization.Away (rankIdem R (mumP0 dC) v)) r) ∧
    (∀ v, HasRank (R := Localization.Away (rankIdem R (mumP0 dC) v))
        (Localization.Away (rankIdem R (mumP0 dC) v) ⊗[R] mumP0 dC) v ∧
      HasRank (R := Localization.Away (rankIdem R (mumP0 dC) v))
        (Localization.Away (rankIdem R (mumP0 dC) v) ⊗[R] (Fin (mumN dC) → R)) (mumN dC)) := by
  intro dC
  haveI := cechC0_flat (i ≫ structureMap R N) A
  haveI := cechZ1_flat (i ≫ structureMap R N) A hne hcov
  haveI := cech_H0_finite i A
  haveI := cech_H1_finite i A
  obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := exists_universal_model_split dC
  exact ⟨h1, h2, h5, h6, h7⟩

end Finite

end ArithCoh.Deligne
