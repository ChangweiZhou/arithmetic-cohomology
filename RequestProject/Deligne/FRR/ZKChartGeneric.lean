import RequestProject.Deligne.FRR.ZKChartField

/-! # Row Z15 `hdual` (R1'): the generic point of `X` lies on both arithmetic charts (worker wF1)

`Vᵢ = X ∩ D₊(ℓᵢ)` (`frrZKChartV0/V1`). On `X`: `V₀ ⊓ V₁ = D(ℓ₁/ℓ₀) = D(ℓ₀/ℓ₁)`
(`frrZKChartV_inf_eq0/1`, A06's `basicOpen_ratio`). If `η ∈ V₁` but `η ∉ V₀`, then `η ∉ D(ℓ₀/ℓ₁)`, so the
germ `y ∈ K(X)` is `0` (`frrZK_germ_eq_zero`), while `y` is transcendental over `K` by
`frrZK_transcendental` applied to `A₁` (finite over `K[y]`, `K(X) = Frac A₁`): contradiction.
* **`frrZK_generic_mem_V`**: if `X_K ≠ ∅` and `K(X)` has an element transcendental over `K`, then
  `η ∈ V₀` and `η ∈ V₁` (the inputs `hη0`, `hη1` of `ZKChartField`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open ArithCoh.Deligne.A06

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "𝒜" => ArithCoh.Projective.grading (𝓞 K) C.dimension

/-- `V₀ ⊓ V₁ = D(ℓ₁/ℓ₀)` on `X`. -/
theorem frrZKChartV_inf_eq0 :
    frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth = C.X.basicOpen (frrZKRatio0 C σ hSmooth) := by
  rw [frrZKRatio0, ← Scheme.preimage_basicOpen, PC.basicOpen_ratio]; rfl

/-- `V₀ ⊓ V₁ = D(ℓ₀/ℓ₁)` on `X`. -/
theorem frrZKChartV_inf_eq1 :
    frrZKChartV0 C σ hSmooth ⊓ frrZKChartV1 C σ hSmooth = C.X.basicOpen (frrZKRatio1 C σ hSmooth) := by
  rw [frrZKRatio1, ← Scheme.preimage_basicOpen, PC.basicOpen_ratio, inf_comm]; rfl

/-- A section not invertible at the generic point has generic germ `0`. -/
theorem frrZK_germ_eq_zero {X : Scheme.{0}} [IsIntegral X] {V : X.Opens} (hη : genericPoint X ∈ V)
    (f : Γ(X, V)) (hf : genericPoint X ∉ X.basicOpen f) : frrZGerm V hη f = 0 := by
  by_contra h
  exact hf ((Scheme.mem_basicOpen X f _ hη).mpr (isUnit_iff_ne_zero.mpr h))

variable [IsIntegral C.X] [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))

include hK in
/-- **The generic point of `X` lies in `V₀` and in `V₁`.** -/
theorem frrZK_generic_mem_V (htr : ∃ f : C.X.functionField, Transcendental K f)
    (hne : Nonempty (genericFibre C)) :
    genericPoint C.X ∈ frrZKChartV0 C σ hSmooth ∧ genericPoint C.X ∈ frrZKChartV1 C σ hSmooth := by
  have hirr : ∀ (V : C.X.Opens) (p : C.X), p ∈ V → genericPoint C.X ∈ V := fun V p hp =>
    ((genericPoint_spec C.X).mem_open_set_iff V.isOpen).mpr ⟨p, trivial, hp⟩
  obtain ⟨p⟩ := hne
  have hp : p ∈ (frrZKChart C σ hSmooth).U ⊔ (frrZKChart C σ hSmooth).V :=
    (frrZKChart C σ hSmooth).sup ▸ trivial
  have k1 : genericPoint C.X ∈ frrZKChartV1 C σ hSmooth → genericPoint C.X ∈ frrZKChartV0 C σ hSmooth :=
    fun h1 => by
      by_contra h0
      have hy : frrZKy C σ hSmooth h1 = 0 := frrZK_germ_eq_zero h1 _ fun h =>
        h0 ((frrZKChartV_inf_eq1 C σ hSmooth).ge h).1
      have htr1 := frrZK_transcendental (frrZKA1 C σ hSmooth h1 hK) ⟨_, frrZKy_mem C σ hSmooth h1 hK⟩
        (frrZKA1_finite C σ hSmooth h1 hK) (frrZKA1_frac C σ hSmooth h1 hK) htr
      exact htr1 (by change IsAlgebraic K (frrZKy C σ hSmooth h1); rw [hy]; exact isAlgebraic_zero)
  have k0 : genericPoint C.X ∈ frrZKChartV0 C σ hSmooth → genericPoint C.X ∈ frrZKChartV1 C σ hSmooth :=
    fun h0 => by
      by_contra h1
      have hx : frrZKx C σ hSmooth h0 = 0 := frrZK_germ_eq_zero h0 _ fun h =>
        h1 ((frrZKChartV_inf_eq0 C σ hSmooth).ge h).2
      exact frrZKx_transcendental C σ hSmooth h0 hK htr
        (by rw [hx]; exact isAlgebraic_zero)
  rcases (TopologicalSpace.Opens.mem_sup).mp hp with h | h
  · have h0 := hirr (frrZKChartV0 C σ hSmooth) (genericFibreι C p) h
    exact ⟨h0, k0 h0⟩
  · have h1 := hirr (frrZKChartV1 C σ hSmooth) (genericFibreι C p) h
    exact ⟨k1 h1, h1⟩

end ArithCoh.Deligne.FRR
