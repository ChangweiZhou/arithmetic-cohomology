import RequestProject.Deligne.FRR.ZKChart
import RequestProject.Deligne.FRR.ZKSecField
import RequestProject.Deligne.FRR.ZKFieldTower

/-! # Row Z15 `hdual` (R1'): the chart rings of `X_K` inside `K(X)`; `x`, `E = K(x)`, `[K(X) : E]` (worker wF1)

`frrZKChart C σ hSmooth` (`ZKChart`): `Uᵢ = ι⁻¹ Vᵢ`, `Vᵢ = X ∩ D₊(ℓᵢ)`, `x = ι^♯(ℓ₁/ℓ₀)`, `y = ι^♯(ℓ₀/ℓ₁)` (all `rfl`).
With `η ∈ V₀`, `η ∈ V₁` (`η` the generic point of `X`; proved in `ZKChartGeneric`) and `K` acting on `K(X)`
compatibly with the constants (`hK`):
* `frrZKx`, `frrZKy` (generic germs of `ℓ₁/ℓ₀`, `ℓ₀/ℓ₁`), **`frrZKx_mul_y`**: `x y = 1` in `K(X)`;
* `frrZKJ0/J1 : Γ(Uᵢ) →ₐ[K] K(X)` (`frrZKSecToF`), **`frrZKA0`/`frrZKA1`** their images
  (`= K·germ Γ(Vᵢ)`, `frrZKA0_span`), `frrZKJ0_x`, `frrZKJ1_y`;
* **`frrZKA0_finite`/`frrZKA1_finite`**: `A₀` finite over `K[x]`, `A₁` over `K[y]` (A06's
  `frrZKChart_finite0/1` transported by `frrZK_finite_range`); `frrZKA0_frac`/`frrZKA1_frac`: `K(X) = Frac Aᵢ`;
* **`frrZKx_transcendental`**, **`frrZKx_finiteDimensional`** (`[K(X) : K(x)] < ∞`), **`frrZKx_isSeparable`**.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial NumberField IntermediateField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "𝒜" => ArithCoh.Projective.grading (𝓞 K) C.dimension

/-- `ℓ₁/ℓ₀` on `V₀ = X ∩ D₊(ℓ₀)` (the arithmetic chart coordinate; `x` of `frrZKChart` is `ι^♯` of it). -/
abbrev frrZKRatio0 : Γ(C.X, frrZKChartV0 C σ hSmooth) :=
  C.embedding.app _ (PC.ratio 𝒜 (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose)
    (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose))

/-- `ℓ₀/ℓ₁` on `V₁ = X ∩ D₊(ℓ₁)`. -/
abbrev frrZKRatio1 : Γ(C.X, frrZKChartV1 C σ hSmooth) :=
  C.embedding.app _ (PC.ratio 𝒜 (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose)
    (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose))

theorem frrZKChart_x_eq :
    (frrZKChart C σ hSmooth).x = (genericFibreι C).app _ (frrZKRatio0 C σ hSmooth) := rfl

theorem frrZKChart_y_eq :
    (frrZKChart C σ hSmooth).y = (genericFibreι C).app _ (frrZKRatio1 C σ hSmooth) := rfl

variable [IsIntegral C.X] (hη0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth)
  (hη1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth)

/-- **The chart coordinate `x ∈ K(X)`** (generic germ of `ℓ₁/ℓ₀`). -/
abbrev frrZKx : C.X.functionField := frrZGerm _ hη0 (frrZKRatio0 C σ hSmooth)

/-- `y = ℓ₀/ℓ₁ ∈ K(X)`. -/
abbrev frrZKy : C.X.functionField := frrZGerm _ hη1 (frrZKRatio1 C σ hSmooth)

/-- **`x y = 1` in `K(X)`** (A06's `ratio_mul_ratio` on `D₊(ℓ₀) ⊓ D₊(ℓ₁)`). -/
theorem frrZKx_mul_y : frrZKx C σ hSmooth hη0 * frrZKy C σ hSmooth hη1 = 1 := by
  have hf := XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose
  have hg := XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose
  have hW : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth := ⟨hη0, hη1⟩
  rw [frrZKx, frrZKy, ← frrZGerm_res inf_le_left hW, ← frrZGerm_res inf_le_right hW, ← map_mul]
  have h1 := PC.app_resO 𝒜 C.embedding (inf_le_left :
    Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose) ⊓
      Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose) ≤ _)
    (PC.ratio 𝒜 hf hg)
  have h2 := PC.app_resO 𝒜 C.embedding (inf_le_right :
    Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose) ⊓
      Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose) ≤ _)
    (PC.ratio 𝒜 hg hf)
  change frrZGerm (C.embedding ⁻¹ᵁ (Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose) ⊓
      Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose))) hW
    (resO (C.embedding.preimage_mono inf_le_left) (C.embedding.app _ (PC.ratio 𝒜 hf hg)) *
      resO (C.embedding.preimage_mono inf_le_right) (C.embedding.app _ (PC.ratio 𝒜 hg hf))) = 1
  rw [h1, h2, ← map_mul, PC.ratio_mul_ratio, map_one, map_one]

variable [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))

/-- `Γ(U₀) → K(X)` (`U₀ = ι⁻¹V₀`; injective, `ZKSecField`). -/
abbrev frrZKJ0 : (frrZKChart C σ hSmooth).A0 →ₐ[K] C.X.functionField :=
  frrZKSecToF C hK _ (frrZKChartV0_affine C σ hSmooth) hη0

/-- `Γ(U₁) → K(X)`. -/
abbrev frrZKJ1 : (frrZKChart C σ hSmooth).A1 →ₐ[K] C.X.functionField :=
  frrZKSecToF C hK _ (frrZKChartV1_affine C σ hSmooth) hη1

/-- **`A₀ = K·germ Γ(V₀) ⊆ K(X)`**, the image of `Γ(U₀)`. -/
abbrev frrZKA0 : Subalgebra K C.X.functionField := (frrZKJ0 C σ hSmooth hη0 hK).range

/-- `A₁ = K·germ Γ(V₁) ⊆ K(X)`. -/
abbrev frrZKA1 : Subalgebra K C.X.functionField := (frrZKJ1 C σ hSmooth hη1 hK).range

theorem frrZKJ0_x : frrZKJ0 C σ hSmooth hη0 hK (frrZKChart C σ hSmooth).x = frrZKx C σ hSmooth hη0 :=
  frrZKSecToF_app C hK _ _ hη0 _

theorem frrZKJ1_y : frrZKJ1 C σ hSmooth hη1 hK (frrZKChart C σ hSmooth).y = frrZKy C σ hSmooth hη1 :=
  frrZKSecToF_app C hK _ _ hη1 _

theorem frrZKx_mem : frrZKx C σ hSmooth hη0 ∈ frrZKA0 C σ hSmooth hη0 hK := ⟨_, frrZKJ0_x C σ hSmooth hη0 hK⟩

theorem frrZKy_mem : frrZKy C σ hSmooth hη1 ∈ frrZKA1 C σ hSmooth hη1 hK := ⟨_, frrZKJ1_y C σ hSmooth hη1 hK⟩

theorem frrZKA0_span : Subalgebra.toSubmodule (frrZKA0 C σ hSmooth hη0 hK) =
    Submodule.span K (Set.range (frrZGerm _ hη0)) := frrZKSecToF_range C hK _ _ hη0

theorem frrZKA1_span : Subalgebra.toSubmodule (frrZKA1 C σ hSmooth hη1 hK) =
    Submodule.span K (Set.range (frrZGerm _ hη1)) := frrZKSecToF_range C hK _ _ hη1

omit [NumberField K] in
/-- Transport of `K[X]`-finiteness along an injective `K`-algebra map sending the coordinate to `x`. -/
theorem frrZK_finite_range {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (j : A →ₐ[K] B) (hj : Function.Injective j) (a : A) (b : j.range) (hb : j a = b)
    (hA : letI := (aeval (R := K) a).toAlgebra; Module.Finite K[X] A) :
    letI := (aeval (R := K) b).toAlgebra; Module.Finite K[X] j.range := by
  letI := (aeval (R := K) a).toAlgebra
  letI := (aeval (R := K) b).toAlgebra
  let e := AlgEquiv.ofInjective j hj
  have he : e a = b := Subtype.ext hb
  let e' : A ≃ₗ[K[X]] j.range :=
    { e.toLinearEquiv with
      map_smul' := fun p t => by
        change e (aeval a p * t) = aeval b p * e t
        rw [map_mul, ← Polynomial.aeval_algHom_apply, he] }
  exact Module.Finite.equiv e'

theorem frrZKA0_finite :
    letI := frrZKPolyAlg (frrZKA0 C σ hSmooth hη0 hK) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩
    Module.Finite K[X] (frrZKA0 C σ hSmooth hη0 hK) :=
  frrZK_finite_range (frrZKJ0 C σ hSmooth hη0 hK) (frrZKSecToF_injective C hK _ _ hη0)
    (frrZKChart C σ hSmooth).x _
    (frrZKJ0_x C σ hSmooth hη0 hK) (frrZKChart_finite0 C σ hSmooth)

theorem frrZKA1_finite :
    letI := frrZKPolyAlg (frrZKA1 C σ hSmooth hη1 hK) ⟨_, frrZKy_mem C σ hSmooth hη1 hK⟩
    Module.Finite K[X] (frrZKA1 C σ hSmooth hη1 hK) :=
  frrZK_finite_range (frrZKJ1 C σ hSmooth hη1 hK) (frrZKSecToF_injective C hK _ _ hη1)
    (frrZKChart C σ hSmooth).y _
    (frrZKJ1_y C σ hSmooth hη1 hK) (frrZKChart_finite1 C σ hSmooth)

/-- `K(X) = Frac A` for `A ⊇ germ Γ(V)`, `V` affine containing the generic point. -/
theorem frrZK_frac_of_germ (V : C.X.Opens) (hV : IsAffineOpen V) (hη : genericPoint C.X ∈ V)
    (A : Subalgebra K C.X.functionField) (hA : ∀ b, frrZGerm V hη b ∈ A) (f : C.X.functionField) :
    ∃ a ∈ A, ∃ b ∈ A, f = a / b := by
  haveI : Nonempty V := ⟨⟨_, hη⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen C.X V hV
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(C.X, V)) f
  exact ⟨_, hA a, _, hA b, rfl⟩

theorem frrZKA0_frac (f : C.X.functionField) : ∃ a ∈ frrZKA0 C σ hSmooth hη0 hK, ∃ b ∈ frrZKA0 C σ hSmooth hη0 hK,
    f = a / b :=
  frrZK_frac_of_germ C _ (frrZKChartV0_affine C σ hSmooth) hη0 (frrZKA0 C σ hSmooth hη0 hK)
    (fun b => (AlgHom.mem_range _).mpr ⟨_, frrZKSecToF_app C hK _ _ hη0 b⟩) f

theorem frrZKA1_frac (f : C.X.functionField) : ∃ a ∈ frrZKA1 C σ hSmooth hη1 hK, ∃ b ∈ frrZKA1 C σ hSmooth hη1 hK,
    f = a / b :=
  frrZK_frac_of_germ C _ (frrZKChartV1_affine C σ hSmooth) hη1 (frrZKA1 C σ hSmooth hη1 hK)
    (fun b => (AlgHom.mem_range _).mpr ⟨_, frrZKSecToF_app C hK _ _ hη1 b⟩) f

include hK in
/-- **`x` is transcendental over `K`** (given one transcendental element of `K(X)`, e.g. from a DVR,
`frrZK_exists_transcendental_of_local`). -/
theorem frrZKx_transcendental (htr : ∃ f : C.X.functionField, Transcendental K f) :
    Transcendental K (frrZKx C σ hSmooth hη0) :=
  frrZK_transcendental (frrZKA0 C σ hSmooth hη0 hK) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩
    (frrZKA0_finite C σ hSmooth hη0 hK) (frrZKA0_frac C σ hSmooth hη0 hK) htr

include hK in
/-- **`[K(X) : K(x)] < ∞`.** -/
theorem frrZKx_finiteDimensional : FiniteDimensional K⟮frrZKx C σ hSmooth hη0⟯ C.X.functionField :=
  frrZK_finiteDimensional (frrZKA0 C σ hSmooth hη0 hK) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩
    (frrZKA0_finite C σ hSmooth hη0 hK) (frrZKA0_frac C σ hSmooth hη0 hK)

include hK in
/-- **`K(X)/K(x)` is separable** (characteristic `0`). -/
theorem frrZKx_isSeparable : Algebra.IsSeparable K⟮frrZKx C σ hSmooth hη0⟯ C.X.functionField :=
  frrZK_isSeparable (frrZKA0 C σ hSmooth hη0 hK) ⟨_, frrZKx_mem C σ hSmooth hη0 hK⟩
    (frrZKA0_finite C σ hSmooth hη0 hK) (frrZKA0_frac C σ hSmooth hη0 hK)

end ArithCoh.Deligne.FRR
