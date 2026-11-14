module
public import RequestProject.Jorgenson.Degeneration.SpinRadialSuperpotentialMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor

/-! # Exact closed factor domains under the bounded connection perturbation

An explicit continuous graph shear identifies the original spin test-graph closure
with the free derivative graph closure. Domain equality is produced by the same
homeomorphism; equality of formal differential expressions alone is not used as a
substitute for equality of unbounded domains.
-/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

/-- Remove the actual bounded connection from the second graph coordinate. -/
def factorUntwist : (RadialL2 × RadialL2) ≃L[ℂ] (RadialL2 × RadialL2) where
  toLinearEquiv :=
    { toFun := fun p => (p.1, p.2 + superpotentialMultiplier ℓ k hℓ p.1)
      invFun := fun p => (p.1, p.2 - superpotentialMultiplier ℓ k hℓ p.1)
      left_inv := fun p => Prod.ext rfl (by simp)
      right_inv := fun p => Prod.ext rfl (by simp)
      map_add' := fun p q => by
        apply Prod.ext
        · rfl
        · change (p.2 + q.2) + superpotentialMultiplier ℓ k hℓ (p.1 + q.1) = _
          rw [map_add]
          change _ = (p.2 + superpotentialMultiplier ℓ k hℓ p.1) +
            (q.2 + superpotentialMultiplier ℓ k hℓ q.1)
          abel
      map_smul' := fun c p => by
        apply Prod.ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
          exact (smul_add c _ _).symm }
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add ((superpotentialMultiplier ℓ k hℓ).continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub ((superpotentialMultiplier ℓ k hℓ).continuous.comp continuous_fst))

theorem factorUntwist_testGraph (f : RadialTest) :
    factorUntwist ℓ k hℓ (factorTestGraph ℓ k hℓ f) = factorTestGraph ℓ 0 hℓ f := by
  apply Prod.ext
  · rfl
  · change testL2 (testFactor ℓ k hℓ f) + superpotentialMultiplier ℓ k hℓ (testL2 f) =
      testL2 (testFactor ℓ 0 hℓ f)
    rw [superpotentialMultiplier_onTest, ← testL2_add]
    congr 1
    apply TestFunction.ext
    intro r
    change testFactor ℓ k hℓ f r + testMultiplier ℓ k hℓ f r = testFactor ℓ 0 hℓ f r
    simp only [testFactor_apply, testMultiplier_apply, superpotential,
      zero_div, Complex.ofReal_zero, zero_mul, sub_zero, sub_add_cancel]

theorem factorClosedGraph_untwist (p : RadialL2 × RadialL2) :
    p ∈ factorClosedGraph ℓ k hℓ ↔ factorUntwist ℓ k hℓ p ∈ factorClosedGraph ℓ 0 hℓ := by
  have hr : Set.range (factorTestGraph ℓ k hℓ) =
      (factorUntwist ℓ k hℓ) ⁻¹' Set.range (factorTestGraph ℓ 0 hℓ) := by
    ext q
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f, (factorUntwist_testGraph ℓ k hℓ f).symm⟩
    · rintro ⟨f, hf⟩
      refine ⟨f, (factorUntwist ℓ k hℓ).injective ?_⟩
      rw [factorUntwist_testGraph, hf]
  change p ∈ closure (Set.range (factorTestGraph ℓ k hℓ)) ↔
    p ∈ (factorUntwist ℓ k hℓ) ⁻¹' closure (Set.range (factorTestGraph ℓ 0 hℓ))
  rw [hr]
  change p ∈ closure ((factorUntwist ℓ k hℓ).toHomeomorph ⁻¹' Set.range (factorTestGraph ℓ 0 hℓ)) ↔
    p ∈ (factorUntwist ℓ k hℓ).toHomeomorph ⁻¹' closure (Set.range (factorTestGraph ℓ 0 hℓ))
  rw [(factorUntwist ℓ k hℓ).toHomeomorph.preimage_closure]

theorem closedFactor_graph_untwist (u v : RadialL2) :
    (u, v) ∈ (closedFactor ℓ k hℓ).graph ↔
      (u, v + superpotentialMultiplier ℓ k hℓ u) ∈ (closedFactor ℓ 0 hℓ).graph := by
  rw [closedFactor_graph, closedFactor_graph]
  exact factorClosedGraph_untwist ℓ k hℓ (u, v)

/-- The exact first-order closed domain is unchanged by the actual connection. -/
theorem closedFactor_domain_iff_free (u : RadialL2) :
    u ∈ (closedFactor ℓ k hℓ).domain ↔ u ∈ (closedFactor ℓ 0 hℓ).domain := by
  constructor
  · intro hu
    exact LinearPMap.mem_domain_of_mem_graph
      ((closedFactor_graph_untwist ℓ k hℓ u _).mp
        ((closedFactor ℓ k hℓ).mem_graph ⟨u, hu⟩))
  · intro hu
    apply LinearPMap.mem_domain_of_mem_graph (f := closedFactor ℓ k hℓ)
      (x := u) (y := closedFactor ℓ 0 hℓ ⟨u, hu⟩ - superpotentialMultiplier ℓ k hℓ u)
    apply (closedFactor_graph_untwist ℓ k hℓ u _).mpr
    simpa only [sub_add_cancel] using (closedFactor ℓ 0 hℓ).mem_graph ⟨u, hu⟩

/-- Literal free-derivative-minus-connection action on the SAME full closed domain. -/
theorem closedFactor_action_free (u : (closedFactor ℓ k hℓ).domain) :
    closedFactor ℓ k hℓ u =
      closedFactor ℓ 0 hℓ ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mp u.property⟩ -
        superpotentialMultiplier ℓ k hℓ (u : RadialL2) := by
  have hh := (closedFactor_graph_untwist ℓ k hℓ (u : RadialL2) _).mp
    ((closedFactor ℓ k hℓ).mem_graph u)
  have he := (closedFactor ℓ 0 hℓ).mem_graph_snd_inj hh
    ((closedFactor ℓ 0 hℓ).mem_graph
      ⟨(u : RadialL2), (closedFactor_domain_iff_free ℓ k hℓ _).mp u.property⟩) rfl
  exact eq_sub_of_add_eq he

end ArithCoh.Jorgenson.Degeneration.Spin
