module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPotentialMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinRadialFactorUntwist
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianCore

/-! # The actual spin potential in the complete closed radial energy form -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "A" => closedFactor ℓ k hℓ
local notation "D" => closedFactor ℓ 0 hℓ
local notation "V" => radialPotentialMultiplier ℓ k hℓ
local notation "W" => superpotentialMultiplier ℓ k hℓ

theorem closedRadialLaplacian_test_split (f : RadialTest) :
    closedRadialLaplacian ℓ k hℓ ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩ =
      closedRadialLaplacian ℓ 0 hℓ ⟨testL2 f, testL2_mem_laplacianDomain ℓ 0 hℓ f⟩ + V (testL2 f) := by
  rw [closedRadialLaplacian_onTest, closedRadialLaplacian_onTest]
  apply Lp.ext
  filter_upwards [coeFn_testL2 (testAdjoint ℓ k hℓ (testFactor ℓ k hℓ f)),
    coeFn_testL2 (testAdjoint ℓ 0 hℓ (testFactor ℓ 0 hℓ f)), coeFn_testL2 f,
    radialPotentialMultiplier_ae ℓ k hℓ (testL2 f),
    Lp.coeFn_add (testL2 (testAdjoint ℓ 0 hℓ (testFactor ℓ 0 hℓ f))) (V (testL2 f))]
    with r h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h4, h3, testAdjoint_testFactor_apply, testAdjoint_testFactor_apply]
  simp only [radialPotential, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    sub_zero, Complex.ofReal_zero]
  ring

theorem radialPotential_form_onTests (f g : RadialTest) :
    ⟪testL2 (testFactor ℓ k hℓ f), testL2 (testFactor ℓ k hℓ g)⟫_ℂ =
      ⟪testL2 (testFactor ℓ 0 hℓ f), testL2 (testFactor ℓ 0 hℓ g)⟫_ℂ +
        ⟪V (testL2 f), testL2 g⟫_ℂ := by
  rw [← closedRadialLaplacian_core_pair, closedRadialLaplacian_test_split,
    inner_add_left, closedRadialLaplacian_core_pair]

/-- Extend the exact test identity through BOTH genuine closed graph coordinates. -/
theorem radialPotential_form_onClosedGraphs (p q : RadialL2 × RadialL2)
    (hp : p ∈ factorClosedGraph ℓ 0 hℓ) (hq : q ∈ factorClosedGraph ℓ 0 hℓ) :
    ⟪p.2 - W p.1, q.2 - W q.1⟫_ℂ = ⟪p.2, q.2⟫_ℂ + ⟪V p.1, q.1⟫_ℂ := by
  let P := fun p q : RadialL2 × RadialL2 =>
    ⟪p.2 - W p.1, q.2 - W q.1⟫_ℂ = ⟪p.2, q.2⟫_ℂ + ⟪V p.1, q.1⟫_ℂ
  have htest (f g : RadialTest) : P (factorTestGraph ℓ 0 hℓ f) (factorTestGraph ℓ 0 hℓ g) := by
    have he (v : RadialTest) : testL2 (testFactor ℓ 0 hℓ v) - W (testL2 v) =
        testL2 (testFactor ℓ k hℓ v) := by
      have hh := congrArg Prod.snd (factorUntwist_testGraph ℓ k hℓ v)
      change testL2 (testFactor ℓ k hℓ v) + W (testL2 v) = testL2 (testFactor ℓ 0 hℓ v) at hh
      exact (eq_sub_of_add_eq hh).symm
    change ⟪testL2 (testFactor ℓ 0 hℓ f) - W (testL2 f),
      testL2 (testFactor ℓ 0 hℓ g) - W (testL2 g)⟫_ℂ = _
    rw [he f, he g]
    exact radialPotential_form_onTests ℓ k hℓ f g
  have hfirst (f : RadialTest) : ∀ q ∈ factorClosedGraph ℓ 0 hℓ, P (factorTestGraph ℓ 0 hℓ f) q := by
    intro q hq
    change q ∈ closure (Set.range (factorTestGraph ℓ 0 hℓ)) at hq
    apply (closure_minimal (s := Set.range (factorTestGraph ℓ 0 hℓ))
      (t := {q | P (factorTestGraph ℓ 0 hℓ f) q}) ?_ ?_) hq
    · rintro _ ⟨g, rfl⟩
      exact htest f g
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have hc : IsClosed {p | P p q} := isClosed_eq (by fun_prop) (by fun_prop)
  exact (closure_minimal (s := Set.range (factorTestGraph ℓ 0 hℓ))
    (by rintro _ ⟨f, rfl⟩; exact hfirst f q hq) hc) hp

/-- Exact potential perturbation of the complete original energy form. -/
theorem radialPotential_form_onDomain (u v : (D).domain) :
    ⟪A ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr u.property⟩,
      A ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr v.property⟩⟫_ℂ =
      ⟪D u, D v⟫_ℂ + ⟪V (u : RadialL2), (v : RadialL2)⟫_ℂ := by
  have hp : ((u : RadialL2), D u) ∈ factorClosedGraph ℓ 0 hℓ := by
    rw [← closedFactor_graph]
    exact (D).mem_graph u
  have hq : ((v : RadialL2), D v) ∈ factorClosedGraph ℓ 0 hℓ := by
    rw [← closedFactor_graph]
    exact (D).mem_graph v
  have hu : A ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr u.property⟩ =
      D u - W (u : RadialL2) := closedFactor_action_free ℓ k hℓ _
  have hv : A ⟨(v : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mpr v.property⟩ =
      D v - W (v : RadialL2) := closedFactor_action_free ℓ k hℓ _
  rw [hu, hv]
  exact radialPotential_form_onClosedGraphs ℓ k hℓ
    ((u : RadialL2), D u) ((v : RadialL2), D v) hp hq

end ArithCoh.Jorgenson.Degeneration.Spin
