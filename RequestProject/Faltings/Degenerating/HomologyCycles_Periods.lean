module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Differentials
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-!
# Homology and cycles — periods and the `L^2` product (§4, part 4)

`a`/`b`-periods of the differential basis `α_{i,v}, α_k`, the `L^2`
inner product `∫ (i/4π) α ∧ ᾱ` via the Riemann bilinear relations, the
paper's period prescriptions (purely imaginary vertex periods for the
`α_k`, trivial residues for the `α_{i,v}`, uniformly bounded
corrections), and the perpendicularity `α_k ⊥ α_{i,v}`. The bilinear
formula and the prescriptions are NAMED analytic inputs.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- Period and `L^2` data. -/
public structure PeriodData extends DiffData where
  /-- `a`-periods: `Aper d c = ∫_{a_c} α_d`. -/
  Aper : CycleShape.ABIdx toCycleShape → CycleShape.ABIdx toCycleShape → ℂ
  /-- `b`-periods: `Bper d c = ∫_{b_c} α_d`. -/
  Bper : CycleShape.ABIdx toCycleShape → CycleShape.ABIdx toCycleShape → ℂ
  /-- The `L^2` inner product. -/
  inner : CycleShape.ABIdx toCycleShape → CycleShape.ABIdx toCycleShape → ℂ
  /-- Riemann bilinear relations. NAMED analytic input. -/
  riemannBilinear : ∀ d₁ d₂ : CycleShape.ABIdx toCycleShape,
    inner d₁ d₂ = (Complex.I / ((4 * Real.pi : ℝ) : ℂ)) *
      ∑ c : CycleShape.ABIdx toCycleShape,
        (Aper d₁ c * starRingEnd ℂ (Bper d₂ c) -
         Bper d₁ c * starRingEnd ℂ (Aper d₂ c))
  /-- The `α_k` have purely imaginary `a_{i,v}`-periods. NAMED. -/
  aper_graph_vertex_imag : ∀ (k : Fin toCycleShape.r) (v : Fin toCycleShape.nV)
    (i : Fin (toCycleShape.gv v)),
    (Aper (Sum.inr k) (Sum.inl ⟨v, i⟩)).re = 0
  /-- The `α_k` have purely imaginary `b_{i,v}`-periods. NAMED. -/
  bper_graph_vertex_imag : ∀ (k : Fin toCycleShape.r) (v : Fin toCycleShape.nV)
    (i : Fin (toCycleShape.gv v)),
    (Bper (Sum.inr k) (Sum.inl ⟨v, i⟩)).re = 0
  /-- `∫_{a_{e_j}} α_k = 2πi·ρ_{k,e_j}`. NAMED. -/
  aper_graph_residue : ∀ k j : Fin toCycleShape.r,
    Aper (Sum.inr k) (Sum.inr j) =
      (2 * (Real.pi : ℂ)) * Complex.I * (rho k (chosenEdges j) : ℂ)
  /-- The `α_{i,v}` have trivial residues, hence vanishing `a_e`
  periods. NAMED. -/
  aper_vertex_trivres : ∀ (v : Fin toCycleShape.nV)
    (i : Fin (toCycleShape.gv v)) (j : Fin toCycleShape.r),
    Aper (Sum.inl ⟨v, i⟩) (Sum.inr j) = 0
  /-- The `b_k`-periods of the `α_{i,v}` are uniformly bounded. NAMED. -/
  bper_vertex_graph_bounded : ∃ C, ∀ (v : Fin toCycleShape.nV)
    (i : Fin (toCycleShape.gv v)) (j : Fin toCycleShape.r),
    ‖Bper (Sum.inl ⟨v, i⟩) (Sum.inr j)‖ ≤ C
  /-- §4: "the `α_k` are perpendicular to the `α_{i,v}`". NAMED. -/
  perp_graph_vertex : ∀ (k : Fin toCycleShape.r) (v : Fin toCycleShape.nV)
    (i : Fin (toCycleShape.gv v)),
    inner (Sum.inr k) (Sum.inl ⟨v, i⟩) = 0

end ArithCoh.Faltings.Degenerating.HomologyCycles
