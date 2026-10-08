import RequestProject.Parshin.PrymAllRational.Arithmetic
import RequestProject.Parshin.PrymAllRational.LocalNode
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization

/-- Standard realization inputs for the one frozen rational pencil. All
constants concern finite-place comparisons; analytic uniform constants and
final inequalities are outputs. Actual family and metric constructions are
not supplied by the existence of this structure. -/
structure RationalPencilInputs where
  phi : (ℝ × ℝ) → ℝ
  delta : (ℝ × ℝ) → ℝ
  L : (ℝ × ℝ) → ℝ
  h : (ℤ × ℤ) → ℝ
  W : (ℤ × ℤ) → ℝ
  D : (ℤ × ℤ) → ℝ
  efin : (ℤ × ℤ) → ℝ
  CHfin : ℝ
  CDfin : ℝ
  c3 : ℝ
  A0 : ℝ
  hodge_continuity : ContinuousOn (fun x => phi x-(1/2:ℝ)*Real.log (L x)) smoothUnit
  delta_continuity : ContinuousOn (fun x => delta x-(11/9:ℝ)*L x+6*Real.log (L x)) smoothUnit
  nodes : ∀ x ∈ unitCircle, x ∉ smoothUnit →
    Nonempty (NodeRealization (𝓝[smoothUnit] x) phi delta L)
  hodge_height_identity : ∀ z ∈ smoothPairs, h z=3*pairHeight z-phi (pairUnit z)+efin z
  finite_hodge_comparison : ∀ z ∈ smoothPairs, |efin z| ≤ CHfin
  finite_boundary_comparison : ∀ z ∈ smoothPairs,
    |D z-Real.log (|boundaryHomogeneousValue (z.1:ℝ) (z.2:ℝ)|)| ≤ CDfin
  proximity_identification : ∀ z ∈ smoothPairs,
    L (pairUnit z)=proximity A0 (z.1:ℝ) (z.2:ℝ)
  numerical_noether : ∀ z ∈ smoothPairs, 12*h z=W z+D z+delta (pairUnit z)+c3

theorem RationalPencilInputs.uniform_bound (R : RationalPencilInputs) :
    ∃ Ccorr Cstar : ℝ, ∀ z ∈ smoothPairs,
      |9*R.W z-2*R.D z-38*pairHeight z| ≤ Ccorr ∧
      R.W z ≤ (7/3:ℝ)*R.D z+Cstar := by
  apply all_rational_uniform_bound R.phi R.delta R.L R.h R.W R.D R.efin
    R.CHfin R.CDfin R.c3 R.A0 R.hodge_continuity R.delta_continuity
  · intro x hx hs
    obtain ⟨N⟩ := R.nodes x hx hs
    exact N.remainders.1
  · intro x hx hs
    obtain ⟨N⟩ := R.nodes x hx hs
    exact N.remainders.2
  · exact R.hodge_height_identity
  · exact R.finite_hodge_comparison
  · exact R.finite_boundary_comparison
  · exact R.proximity_identification
  · exact R.numerical_noether

theorem RationalPencilInputs.prym_bounds (R : RationalPencilInputs)
    (Cbar rawDegree : (ℤ × ℤ) → ℝ)
    (hRR : ∀ z ∈ smoothPairs, 12*Cbar z=7*R.W z-5*R.D z)
    (hRawRR : ∀ z ∈ smoothPairs, rawDegree z=441*R.W z-315*R.D z) :
    ∃ C : ℝ, ∀ z ∈ smoothPairs,
      R.W z ≤ (7/3:ℝ)*R.D z+C ∧
      Cbar z ≤ (17/18:ℝ)*R.D z+(7/12:ℝ)*C ∧
      rawDegree z ≤ 714*R.D z+441*C := by
  obtain ⟨Cc,C,hh⟩ := R.uniform_bound
  refine ⟨C,?_⟩
  intro z hz
  have hw := (hh z hz).2
  exact ⟨hw,corrected_prym_bound hw (hRR z hz),raw_corrected_prym_bound hw (hRawRR z hz)⟩
end ArithCoh.Parshin.PrymAllRational
