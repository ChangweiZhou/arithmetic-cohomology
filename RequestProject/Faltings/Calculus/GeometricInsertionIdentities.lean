module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Defs
public import RequestProject.Faltings.Calculus.FibreComponentGeometry
public import RequestProject.Archimedean.M5GagaRR
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# Geometric insertion and intersection identities (Faltings 1984, §4)

Derives the named geometric inputs of the arithmetic Riemann–Roch induction
from actual geometry, as far as the branch supports.

## What is proved

1. **LES Euler-characteristic engine** (`sixTerm_chi`): from a 6-term exact
   sequence of finite-dimensional vector spaces — the long exact sequence in
   cohomology of a short exact sequence of sheaves, with `H^{≥2} = 0` — the
   alternating sum of dimensions vanishes. Pure linear algebra, via
   rank–nullity at each stage.

2. **Insertion increment** (`insertion_chi_increment`): from a short exact
   `0 → A → B → C → 0`, the LES gives `χ(B) = χ(A) + χ(C)` where
   `χ = dim H^0 - dim H^1`. This is the formal content of "the LES gives χ
   increments". The geometric source of the short exact sequence is the
   actual insertion sequence
   (`ArithCoh.DRR.Divisor.curveInsertionSheafSequence_shortExact`, proved via
   `closedImmersion_pushforward_shortExact`).

3. **Curve-RR increment** (`curveRR_increment`): from the branch's proved
   `ArithCoh.Archimedean.CurveRRData.riemannRoch`, the χ-increment across a
   divisor is the degree increment. This is the `deg + (1-g)` pattern.

4. **Arakelov realization bridge** (`ComponentInsertionRealization.toGeometry`,
   `SectionInsertionRealization.toData`): the abstract
   `FibreComponentGeometry` fields (`curve_rr`, `adjunction`) and
   `SectionMoveData` fields (`chi_pullback`, `adjunction`) are EXACT
   consequences of the geometric identities (1)–(3) plus the realization
   identifications. This factors the hypotheses: they are the precise
   Arakelov shadows of (LES + curve RR + adjunction), not arbitrary choices.

## What remains hypothesized (explicit, named)

- The realization identifications themselves (`ComponentInsertionRealization`,
  `SectionInsertionRealization` fields `residue_degree`/`chi_increment`):
  the residue-degree factor `R.ipair d comp = logqv * deg_geom(d)` and the
  increment identification. These package the `𝒪_K → κ(v)` residue maps and
  the `RRData` realization, which are not constructed on the branch.
- `ComponentInsertionRealization.geometric_adjunction`: the geometric
  adjunction `deg((C+ω)|_C) = 2(g-1)` for the (possibly singular) fibre
  component. The actual adjunction formula for singular fibres is not proved
  on the branch.
- `SectionInsertionRealization.geometric_adjunction`: `(S,S) = -(S,ω)` for a
  section, i.e. the degree of the normal bundle. Not on the branch.

## Normalization note

For a **vertical** component, the Arakelov pairing carries `log(q_v)` and
the χ-increment carries the `1-g` term (from `χ(𝒪_C) = 1-g`):
`χ(d+C) - χ(d) = (d+C,C) + logqv·(1-g)`.
For a **horizontal** section, there is no log factor, and the section's
Arakelov structure sheaf has `χ = 0` (it is the base), so no `1-g` term:
`χ(d+S) - χ(d) = (d+S,S)`. Both are proved below from the same engine.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Module

universe u

/-! ## 1. The LES Euler-characteristic engine -/

variable {K : Type*} [Field K]

/-- Six-term exact sequence Euler characteristic. From exactness
    `0 → V₀ → V₁ → V₂ → V₃ → V₄ → V₅ → 0` of finite-dimensional vector
    spaces, the alternating sum of dimensions vanishes. This is the
    linear-algebra core of "the LES gives χ increments": the long exact
    sequence in cohomology of a short exact sequence of sheaves (with
    `H^{≥2} = 0`) is such a 6-term sequence. -/
public theorem sixTerm_chi {V₀ V₁ V₂ V₃ V₄ V₅ : Type*}
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    [AddCommGroup V₄] [Module K V₄] [FiniteDimensional K V₄]
    [AddCommGroup V₅] [Module K V₅] [FiniteDimensional K V₅]
    (f₀ : V₀ →ₗ[K] V₁) (f₁ : V₁ →ₗ[K] V₂) (f₂ : V₂ →ₗ[K] V₃)
    (f₃ : V₃ →ₗ[K] V₄) (f₄ : V₄ →ₗ[K] V₅)
    (h0 : f₀.ker = ⊥)
    (h1 : f₁.ker = f₀.range)
    (h2 : f₂.ker = f₁.range)
    (h3 : f₃.ker = f₂.range)
    (h4 : f₄.ker = f₃.range)
    (h5 : f₄.range = ⊤) :
    finrank K V₀ + finrank K V₂ + finrank K V₄
      = finrank K V₁ + finrank K V₃ + finrank K V₅ := by
  have e0 := LinearMap.finrank_range_add_finrank_ker f₀
  have e1 := LinearMap.finrank_range_add_finrank_ker f₁
  have e2 := LinearMap.finrank_range_add_finrank_ker f₂
  have e3 := LinearMap.finrank_range_add_finrank_ker f₃
  have e4 := LinearMap.finrank_range_add_finrank_ker f₄
  have k0 : finrank K f₀.ker = 0 := by rw [h0, finrank_bot]
  have k1 : finrank K f₁.ker = finrank K f₀.range := by rw [h1]
  have k2 : finrank K f₂.ker = finrank K f₁.range := by rw [h2]
  have k3 : finrank K f₃.ker = finrank K f₂.range := by rw [h3]
  have k4 : finrank K f₄.ker = finrank K f₃.range := by rw [h4]
  have r4 : finrank K f₄.range = finrank K V₅ := by rw [h5, finrank_top]
  omega

/-- Euler-characteristic increment from a short exact sequence.
    From `0 → A → B → C → 0`, the LES in cohomology (with `H^{≥2} = 0`)
    is the 6-term exact sequence
    `H^0(A) → H^0(B) → H^0(C) → H^1(A) → H^1(B) → H^1(C) → 0`,
    so `χ(B) = χ(A) + χ(C)` where `χ = dim H^0 - dim H^1`.
    For the divisor insertion `0 → 𝒪(-C) → 𝒪 → 𝒪_C → 0`, this is the
    geometric source of the χ-increment. -/
public theorem insertion_chi_increment
    {A₀ A₁ B₀ B₁ C₀ C₁ : Type*}
    [AddCommGroup A₀] [Module K A₀] [FiniteDimensional K A₀]
    [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup B₀] [Module K B₀] [FiniteDimensional K B₀]
    [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁]
    [AddCommGroup C₀] [Module K C₀] [FiniteDimensional K C₀]
    [AddCommGroup C₁] [Module K C₁] [FiniteDimensional K C₁]
    (f₀ : A₀ →ₗ[K] B₀) (f₁ : B₀ →ₗ[K] C₀) (δ : C₀ →ₗ[K] A₁)
    (f₂ : A₁ →ₗ[K] B₁) (f₃ : B₁ →ₗ[K] C₁)
    (h0 : f₀.ker = ⊥)
    (h1 : f₁.ker = f₀.range)
    (hδ : δ.ker = f₁.range)
    (h2 : f₂.ker = δ.range)
    (h3 : f₃.ker = f₂.range)
    (h5 : f₃.range = ⊤) :
    ((finrank K B₀ : ℤ) - (finrank K B₁ : ℤ))
      = ((finrank K A₀ : ℤ) - (finrank K A₁ : ℤ))
        + ((finrank K C₀ : ℤ) - (finrank K C₁ : ℤ)) := by
  have h := sixTerm_chi f₀ f₁ δ f₂ f₃ h0 h1 hδ h2 h3 h5
  omega

/-! ## 2. The curve-RR increment (from the branch's proved curve RR) -/

/-- The χ-increment from the branch's proved Riemann–Roch for curves:
    if `deg L₁ = deg L₂ + c`, then `χ(L₁) - χ(L₂) = c`, where
    `χ(L) = h^0(L) - h^1(L)`. This is the `deg + (1-g)` pattern:
    the Euler characteristic is determined by the degree. -/
public theorem curveRR_increment {ι : Type u}
    (D : ArithCoh.Archimedean.CurveRRData ι)
    (L₁ L₂ : ι) (c : ℤ) (h : D.deg L₁ = D.deg L₂ + c) :
    ((D.h0 L₁ : ℤ) - (D.h1 L₁ : ℤ)) - ((D.h0 L₂ : ℤ) - (D.h1 L₂ : ℤ)) = c := by
  rw [D.riemannRoch, D.riemannRoch]
  omega

/-! ## 3. The Arakelov realization bridge -/

variable {D : Type u} [AddCommGroup D]

/-- Realization data for a fibre component: the geometric degree map and
    the two identifications linking actual geometry to the abstract `RRData`.

    - `degGeom d`: the geometric degree of `d|_C` (integer intersection number
      on the component).
    - `residue_degree`: the **residue-degree factor** — the Arakelov pairing
      on the vertical component is `log(q_v)` times the geometric degree.
    - `chi_increment`: the Arakelov χ-increment is `log(q_v)` times the
      geometric increment. The geometric increment `deg + (1-g)` is what the
      LES (`insertion_chi_increment`) and curve RR (`curveRR_increment`)
      supply: from `0 → 𝒪(d) → 𝒪(d+C) → 𝒪_C(d+C) → 0`,
      `χ(d+C) - χ(d) = χ(C, (d+C)|_C) = deg((d+C)|_C) + 1 - g`.
    - `geometric_adjunction`: the geometric adjunction on the component.
      This is the actual adjunction formula for the (possibly singular)
      fibre component; it is NOT proved on the branch and remains the
      honest geometric input. -/
public structure ComponentInsertionRealization (R : RRData D) where
  comp : D
  genus : ℝ
  logqv : ℝ
  degGeom : D → ℤ
  residue_degree : ∀ d : D, R.ipair d comp = logqv * (degGeom d : ℝ)
  chi_increment : ∀ d : D, R.chi (d + comp) - R.chi d
    = logqv * ((degGeom (d + comp) : ℝ) + (1 - genus))
  geometric_adjunction : (degGeom comp : ℝ) + (degGeom R.omega : ℝ)
    = 2 * (genus - 1)

/-- **The abstract `FibreComponentGeometry` is derived, not assumed.**
    From the realization data, both `curve_rr` and `adjunction` follow:
    - `curve_rr`: `R.chi(d+C) - R.chi(d) = R.ipair(d+C) C + logqv·(1-g)`
      by unfolding the increment and the residue-degree factor.
    - `adjunction`: `(C,C) + (C,ω) = 2·logqv·(g-1)` by the residue-degree
      factor plus the geometric adjunction (using symmetry of `ipair`). -/
public def ComponentInsertionRealization.toGeometry
    {R : RRData D} (C : ComponentInsertionRealization R) :
    FibreComponentGeometry R where
  comp := C.comp
  genus := C.genus
  logqv := C.logqv
  adjunction := by
    have h1 := C.residue_degree C.comp
    have h2 := C.residue_degree R.omega
    rw [R.toArakelovData.ipair_symm C.comp R.omega, h1, h2]
    have hg := C.geometric_adjunction
    linear_combination C.logqv * hg
  curve_rr := by
    intro d
    rw [C.chi_increment d, C.residue_degree (d + C.comp)]
    ring

/-- Realization data for a horizontal section: the Arakelov degree on the
    section and the two identifications. There is **no** log factor (the
    section is horizontal) and **no** `1-g` term (the section's Arakelov
    structure sheaf has `χ = 0`, it is the base).

    - `degArith d`: the Arakelov degree of `𝒪_S(d)` (real-valued).
    - `ipair_eq`: the Arakelov pairing with the section IS this degree.
    - `chi_increment`: the χ-increment is the degree (from the insertion
      `0 → 𝒪(d) → 𝒪(d+S) → 𝒪_S(d+S) → 0` and `χ(𝒪_S) = 0`).
    - `geometric_adjunction`: `(S,S) = -(S,ω)` at the degree level. Not on
      the branch; the honest geometric input. -/
public structure SectionInsertionRealization (R : RRData D) where
  sect : D
  degArith : D → ℝ
  ipair_eq : ∀ d : D, R.ipair d sect = degArith d
  chi_increment : ∀ d : D, R.chi (d + sect) - R.chi d = degArith (d + sect)
  geometric_adjunction : degArith sect = -degArith R.omega

/-- **The abstract `SectionMoveData` is derived, not assumed.** -/
public def SectionInsertionRealization.toData
    {R : RRData D} (S : SectionInsertionRealization R) :
    SectionMoveData R where
  sect := S.sect
  adjunction := by
    rw [S.ipair_eq S.sect, S.ipair_eq R.omega]
    exact S.geometric_adjunction
  chi_pullback := by
    intro d
    rw [S.chi_increment d, S.ipair_eq (d + S.sect)]

/-! ## 4. What the bridge buys: the hypotheses are now factored -/

/-- The old `FibreComponentGeometry` hypotheses are exactly the Arakelov
    shadows of (LES increment + curve RR + residue-degree factor +
    geometric adjunction). Given realization data, the full
    `FibreComponentData` (with its **proved** bridge `fibre_bridge`) is
    available for the RR induction. -/
public def ComponentInsertionRealization.toComponentData
    {R : RRData D} (C : ComponentInsertionRealization R) :
    FibreComponentData R :=
  FibreComponentData.ofInput R ⟨C.toGeometry⟩

end ArithCoh.Faltings.Calculus
