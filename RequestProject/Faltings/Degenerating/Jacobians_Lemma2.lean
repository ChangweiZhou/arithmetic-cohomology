module

public import RequestProject.Faltings.Degenerating.Jacobians_Defs2

/-!
# §3 graph lemmas (2 of 3): inner products, pairing `b`, Čech, subdivision

Bilinearity/symmetry/positivity of `⟨·,·⟩` and `⟨·,·⟩ₛ`; symmetry and
multiplicativity of the character pairing `b`; constants in `ker δ`;
subdivision cardinalities.
-/

public theorem DualGraph.inner_symm (Γ : DualGraph) (x y : Γ.E →₀ ℝ) :
    Γ.inner x y = Γ.inner y x := by
  haveI := Γ.fintypeE
  unfold DualGraph.inner
  apply Finset.sum_congr rfl
  intro e _
  ring

public theorem DualGraph.inner_add_left (Γ : DualGraph) (x y z : Γ.E →₀ ℝ) :
    Γ.inner (x + y) z = Γ.inner x z + Γ.inner y z := by
  haveI := Γ.fintypeE
  simp only [DualGraph.inner, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

public theorem DualGraph.inner_self_nonneg (Γ : DualGraph) (x : Γ.E →₀ ℝ) :
    0 ≤ Γ.inner x x := by
  haveI := Γ.fintypeE
  unfold DualGraph.inner
  apply Finset.sum_nonneg
  intro e _
  rw [← pow_two]
  exact sq_nonneg _

public theorem DualGraph.scaledInner_symm (Γ : DualGraph) (s : Γ.E → ℝ)
    (x y : Γ.E →₀ ℝ) :
    Γ.scaledInner s x y = Γ.scaledInner s y x := by
  haveI := Γ.fintypeE
  unfold DualGraph.scaledInner
  apply Finset.sum_congr rfl
  intro e _
  ring

public theorem DualGraph.scaledInner_add_left (Γ : DualGraph) (s : Γ.E → ℝ)
    (x y z : Γ.E →₀ ℝ) :
    Γ.scaledInner s (x + y) z = Γ.scaledInner s x z + Γ.scaledInner s y z := by
  haveI := Γ.fintypeE
  simp only [DualGraph.scaledInner, Finsupp.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

public theorem DegenerationData.pairing_symm (Δ : DegenerationData)
    (m n : Δ.E →₀ ℤ) (s : Δ.S) :
    Δ.pairing m n s = Δ.pairing n m s := by
  haveI := Δ.fintypeE
  unfold DegenerationData.pairing
  apply Finset.prod_congr rfl
  intro e _
  rw [mul_comm (m e) (n e)]

public theorem DegenerationData.pairing_add_left (Δ : DegenerationData)
    (m₁ m₂ n : Δ.E →₀ ℤ) (s : Δ.S) (hs : ∀ e, Δ.t e s ≠ 0) :
    Δ.pairing (m₁ + m₂) n s = Δ.pairing m₁ n s * Δ.pairing m₂ n s := by
  haveI := Δ.fintypeE
  unfold DegenerationData.pairing
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  rw [Finsupp.add_apply, add_mul, zpow_add₀ (hs e)]

/-- Constant maps lie in `ker δ`: `δ(const a) = 1`. -/
public theorem DualGraph.cechBoundary_const (Γ : DualGraph) (M : Type*) [CommGroup M]
    (a : M) :
    Γ.cechBoundary M (fun _ => a) = 1 := by
  ext e
  rw [DualGraph.cechBoundary_apply]
  simp

/-- `|V^Q| = |V| + |E|`. -/
public theorem DualGraph.subdivide_vertCard (Γ : DualGraph) :
    Γ.subdivide.vertCard = Γ.vertCard + Γ.edgeCard := by
  simp [DualGraph.subdivide, DualGraph.vertCard, DualGraph.edgeCard,
    Fintype.card_sum]

/-- `|E^Q| = 2|E|`. -/
public theorem DualGraph.subdivide_edgeCard (Γ : DualGraph) :
    Γ.subdivide.edgeCard = 2 * Γ.edgeCard := by
  simp only [DualGraph.subdivide, DualGraph.edgeCard, Fintype.card_prod,
    Fintype.card_bool]
  ring
