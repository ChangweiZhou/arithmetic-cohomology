module
public import RequestProject.Parshin.PrymOneNodeMetric.SymmetricSquare
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter Topology
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymBoundaryAnalytic
open PrymOneNodeMetric

/-- Residue-adapted two-dimensional Gram expression: the residue norm is
`κ s²`, and `B` is the regular contribution. This is a matrix expression,
not the definition of the metric on a geometric curve. -/
def residueGram (s κ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(κ*s^2 : ℝ) + B 0 0,B 0 1; B 1 0,B 1 1]

def normalizedResidueGram (s κ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(κ : ℂ) + ((s⁻¹ : ℝ) : ℂ)^2 * B 0 0,
     ((s⁻¹ : ℝ) : ℂ) * B 0 1;
     ((s⁻¹ : ℝ) : ℂ) * B 1 0,B 1 1]

theorem residueGram_normalize (s κ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s ≠ 0) :
    hodgeScale s⁻¹ * residueGram s κ B * hodgeScale s⁻¹ =
      normalizedResidueGram s κ B := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodgeScale,residueGram,normalizedResidueGram,Matrix.diagonal_mul,
      Matrix.mul_diagonal,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv] <;>
    field_simp

/-- The normalization limit is derived from the regular remainder's limit.
No normalized Hodge limit is an input to this theorem. -/
theorem residueGram_normalized_limit {X : Type*} {l : Filter X}
    (s : X → ℝ) (κ : ℝ) (B : X → Matrix (Fin 2) (Fin 2) ℂ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : Tendsto s l atTop) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x => hodgeScale (s x)⁻¹ * residueGram (s x) κ (B x) *
      hodgeScale (s x)⁻¹) l (𝓝 (Matrix.diagonal ![(κ : ℂ),B₀ 1 1])) := by
  have hi : Tendsto (fun x => ((s x)⁻¹ : ℝ)) l (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hic : Tendsto (fun x => (((s x)⁻¹ : ℝ) : ℂ)) l (𝓝 (0 : ℂ)) := by
    simpa using hi.ofReal
  have hb (i j : Fin 2) : Tendsto (fun x => B x i j) l (𝓝 (B₀ i j)) :=
    (hB.apply_nhds i).apply_nhds j
  have hn : Tendsto (fun x => normalizedResidueGram (s x) κ (B x)) l
      (𝓝 (Matrix.diagonal ![(κ : ℂ),B₀ 1 1])) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [normalizedResidueGram,Matrix.diagonal] using
        (tendsto_const_nhds (x := (κ : ℂ))).add ((hic.pow 2).mul (hb 0 0))
    · simpa [normalizedResidueGram,Matrix.diagonal] using hic.mul (hb 0 1)
    · simpa [normalizedResidueGram,Matrix.diagonal] using hic.mul (hb 1 0)
    · simpa [normalizedResidueGram,Matrix.diagonal] using hb 1 1
  apply hn.congr'
  have hpos : ∀ᶠ x in l, 0 < s x := hs.eventually (eventually_gt_atTop 0)
  filter_upwards [hpos] with x hx
  exact (residueGram_normalize (s x) κ (B x) (ne_of_gt hx)).symm

/-- A pinching parameter directly gives the required unbounded scale. -/
theorem log_neck_scale_tendsto {X : Type*} {l : Filter X}
    (ρ : X → ℝ) (hρ : Tendsto ρ l (𝓝[>] 0)) :
    Tendsto (fun x => Real.sqrt (-Real.log (ρ x))) l atTop := by
  exact Real.tendsto_sqrt_atTop.comp (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hρ))

/-- Derive the previous symmetric-square normalized limit from a residue
term and convergent regular remainder. No square-Gram limit is assumed. -/
theorem residue_square_gram_limit {X : Type*} {l : Filter X}
    (s : X → ℝ) (κ h : ℝ) (B : X → Matrix (Fin 2) (Fin 2) ℂ)
    (B₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : Tendsto s l atTop) (hB : Tendsto B l (𝓝 B₀)) (hh : B₀ 1 1 = (h : ℂ)) :
    Tendsto (fun x => squareScale (s x)⁻¹ * symmetricSquareGram (residueGram (s x) κ (B x)) *
      squareScale (s x)⁻¹) l
      (𝓝 (Matrix.diagonal ![((κ^2 : ℝ) : ℂ),((κ*h/2 : ℝ) : ℂ),((h^2 : ℝ) : ℂ)])) := by
  apply normalized_square_gram_limit
  simpa only [hh] using residueGram_normalized_limit s κ B B₀ hs hB

end ArithCoh.Parshin.PrymBoundaryAnalytic
