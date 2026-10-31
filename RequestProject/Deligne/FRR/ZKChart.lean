import RequestProject.Deligne.ChartXSigma

/-!
# Row Z15 `hdual` (R1): a `ℙ¹`-chart of the generic fibre `X_K` with finite chart rings (worker wF1)

`X_K = genericFibre C` over the number field `K` (not `X_σ`). A06's M13 machinery is reused by import
(no A06 file edited):
* `ProjChart` (`PC.chartOfForms`) and `ChartFinite` (`CF.finite_of_cover`, valuative criterion) are
  stated over any field and apply to `X_K → Spec K` verbatim;
* `FormAvoid` works over any field of characteristic zero, but A06's input to it, `DimOne.finite_primes`,
  needs the residue fields of the chart rings to be `k` (`res_surj`, Nullstellensatz over `ℂ`), which
  fails on `X_K`. It is not needed: the integer forms `ℓ₀, ℓ₁` of A06's `XC.exists_forms` (no common
  zero on `X_σ`) have no common zero on `X_K` either, because `X_σ → X_K` is surjective (base change
  of `Spec ℂ → Spec K`).

Main statements:
* `frrZKEmb : X_K → ℙᴺ_{𝓞 K}` (affine), `frrZ_embσ_eq` (A06's `embσ` factors through it);
* `frrZ_complexFibreToGeneric_surjective`, `frrZ_sup_eq_top_of_surjective`;
* **`frrZ_exists_formsK`**: integer forms with no common zero on `X_K` (input `hSmooth`, via A06);
* **`frrZKChart C σ hSmooth : SchemeP1Chart (baseHom (genericFibreMap C))`**: `U₀ = X_K ∩ D₊(ℓ₀)`,
  `U₁ = X_K ∩ D₊(ℓ₁)` affine, `U₀ ⊔ U₁ = ⊤`, `x = ℓ₁/ℓ₀`, `y = ℓ₀/ℓ₁`, `U₀ ⊓ U₁ = D(x) = D(y)`, `xy = 1`;
* **`frrZKChart_finite0/1`**: `Γ(U₀)` finite over `K[x]`, `Γ(U₁)` finite over `K[y]`;
* `frrZKChartV0/V1` (affine opens `X ∩ D₊(ℓᵢ)` of the arithmetic surface) with `frrZKChart_U/V`:
  `Uᵢ = ι⁻¹ Vᵢ`; `frrZKChart_complex_sup`: the `σ`-preimages cover `X_σ`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- `X_K → ℙᴺ_{𝓞 K}`. -/
def frrZKEmb : genericFibre C ⟶ ArithCoh.Projective.space (𝓞 K) C.dimension :=
  genericFibreι C ≫ C.embedding

instance : IsAffineHom (frrZKEmb C) := by
  haveI := C.closed
  haveI : IsAffineHom (genericFibreι C) := MorphismProperty.pullback_fst _ _ inferInstance
  unfold frrZKEmb
  infer_instance

theorem frrZ_embσ_eq (σ : K →+* ℂ) : XC.embσ C σ = complexFibreToGeneric C σ ≫ frrZKEmb C := by
  simp only [XC.embσ, frrZKEmb, complexFibreι, Category.assoc]

instance frrZ_complexEmbeddingMap_surjective (σ : K →+* ℂ) : Surjective (complexEmbeddingMap K σ) :=
  ⟨fun _ => ⟨(inferInstance : Nonempty (Spec (CommRingCat.of ℂ))).some, Subsingleton.elim _ _⟩⟩

instance frrZ_complexFibreToGeneric_surjective (σ : K →+* ℂ) :
    Surjective (complexFibreToGeneric C σ) := by
  unfold complexFibreToGeneric; infer_instance

local notation "𝒜" => ArithCoh.Projective.grading (𝓞 K) C.dimension

/-- Preimages along a surjection: `g⁻¹A ⊔ g⁻¹B = ⊤ ⇒ A ⊔ B = ⊤`. -/
theorem frrZ_sup_eq_top_of_surjective {X Y : Scheme} (g : X ⟶ Y) [Surjective g] (A B : Y.Opens)
    (h : g ⁻¹ᵁ A ⊔ g ⁻¹ᵁ B = ⊤) : A ⊔ B = ⊤ := by
  refine eq_top_iff.mpr fun p _ => ?_
  obtain ⟨q, rfl⟩ := g.surjective p
  have hq : q ∈ g ⁻¹ᵁ A ⊔ g ⁻¹ᵁ B := h ▸ trivial
  rcases (TopologicalSpace.Opens.mem_sup).mp hq with h1 | h1
  · exact (TopologicalSpace.Opens.mem_sup).mpr (Or.inl h1)
  · exact (TopologicalSpace.Opens.mem_sup).mpr (Or.inr h1)

variable (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include σ hSmooth in
/-- **Two integer linear forms with no common zero on `X_K`** (A06's forms for `X_σ`, pushed
down along the surjection `X_σ → X_K`). -/
theorem frrZ_exists_formsK : ∃ c d : Fin (C.dimension + 1) → ℤ,
    frrZKEmb C ⁻¹ᵁ Proj.basicOpen 𝒜 (XC.lin C c) ⊔ frrZKEmb C ⁻¹ᵁ Proj.basicOpen 𝒜 (XC.lin C d) = ⊤ := by
  obtain ⟨c, d, h⟩ := XC.exists_forms C σ hSmooth
  refine ⟨c, d, frrZ_sup_eq_top_of_surjective (complexFibreToGeneric C σ) _ _ ?_⟩
  rw [frrZ_embσ_eq] at h
  simpa only [Scheme.Hom.comp_preimage] using h

/-- **The `ℙ¹`-chart of `X_K`**: `U₀ = X_K ∩ D₊(ℓ₀)`, `U₁ = X_K ∩ D₊(ℓ₁)`, `x = ℓ₁/ℓ₀`. -/
def frrZKChart : SchemeP1Chart (baseHom (genericFibreMap C)) :=
  PC.chartOfForms 𝒜 (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose)
    (XC.lin_mem C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose) (baseHom (genericFibreMap C))
    (frrZKEmb C) (frrZ_exists_formsK C σ hSmooth).choose_spec.choose_spec

instance frrZ_genericFibreMap_isProper : IsProper (genericFibreMap C) := genericFibreMap_isProper C

/-- `Γ(U₀)` is finite over `K[x]` (A06's valuative criterion `CF.finite_of_cover`, any field). -/
theorem frrZKChart_finite0 : Module.Finite K[X] (frrZKChart C σ hSmooth).A0 :=
  SchemeP1Chart.finite0 (genericFibreMap C) _

/-- `Γ(U₁)` is finite over `K[x⁻¹]`. -/
theorem frrZKChart_finite1 : Module.Finite K[X] (frrZKChart C σ hSmooth).A1 :=
  SchemeP1Chart.finite1 (genericFibreMap C) _

/-- The chart opens on `X` itself: `Vᵢ = X ∩ D₊(ℓᵢ)` (affine), with `Uᵢ = ι⁻¹ Vᵢ` on `X_K`. -/
def frrZKChartV0 : C.X.Opens :=
  C.embedding ⁻¹ᵁ Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose)

/-- `V₁ = X ∩ D₊(ℓ₁)`. -/
def frrZKChartV1 : C.X.Opens :=
  C.embedding ⁻¹ᵁ Proj.basicOpen 𝒜 (XC.lin C (frrZ_exists_formsK C σ hSmooth).choose_spec.choose)

theorem frrZKChartV0_affine : IsAffineOpen (frrZKChartV0 C σ hSmooth) := by
  haveI := C.closed
  exact (Proj.isAffineOpen_basicOpen _ _ (XC.lin_mem C _) one_pos).preimage _

theorem frrZKChartV1_affine : IsAffineOpen (frrZKChartV1 C σ hSmooth) := by
  haveI := C.closed
  exact (Proj.isAffineOpen_basicOpen _ _ (XC.lin_mem C _) one_pos).preimage _

theorem frrZKChart_U : (frrZKChart C σ hSmooth).U = genericFibreι C ⁻¹ᵁ frrZKChartV0 C σ hSmooth := by
  simp only [frrZKChart, PC.chartOfForms, frrZKChartV0, frrZKEmb, Scheme.Hom.comp_preimage]

theorem frrZKChart_V : (frrZKChart C σ hSmooth).V = genericFibreι C ⁻¹ᵁ frrZKChartV1 C σ hSmooth := by
  simp only [frrZKChart, PC.chartOfForms, frrZKChartV1, frrZKEmb, Scheme.Hom.comp_preimage]

/-- The `σ`-preimages of the two charts cover `X_σ` (the cover on which FRR's `arithmeticPointH1`
lands). -/
theorem frrZKChart_complex_sup :
    complexFibreToGeneric C σ ⁻¹ᵁ (frrZKChart C σ hSmooth).U ⊔
      complexFibreToGeneric C σ ⁻¹ᵁ (frrZKChart C σ hSmooth).V = ⊤ := by
  refine eq_top_iff.mpr fun q _ => ?_
  have hq : complexFibreToGeneric C σ q ∈ (frrZKChart C σ hSmooth).U ⊔ (frrZKChart C σ hSmooth).V :=
    (frrZKChart C σ hSmooth).sup ▸ trivial
  rcases (TopologicalSpace.Opens.mem_sup).mp hq with h1 | h1
  · exact (TopologicalSpace.Opens.mem_sup).mpr (Or.inl h1)
  · exact (TopologicalSpace.Opens.mem_sup).mpr (Or.inr h1)

end ArithCoh.Deligne.FRR
