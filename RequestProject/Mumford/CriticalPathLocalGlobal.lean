module

public import RequestProject.Mumford.GlobalMumford

/-!
# Corrected Mumford line: local orders imply a genuine global integral trivialization

This is the **minimal local-to-global consumer** for the frozen DRR
normalization. Reuse the project-native generic Mumford line and
discriminant divisor machinery instead of introducing another
Mumford dictionary, an opaque Mumford isomorphism, a rationalized
Picard-class relation, or a new determinant formalism.

Write the uncorrected Mumford difference line in the form
`lineSpan J μ`, where `μ` is the *actual chosen nonzero generic
comparison section*. The discriminant line is `divisorLine K δ`.
The corrected Mumford difference is

  lineSpan J μ ⊗ dualLattice (divisorLine K δ).

The already proved `sectionOrd_mumford_correction` shows that the
corrected generic section has order
  ord_v(μ) - δ_v.
The already proved `eq_span_iff_forall_sectionOrd_eq_zero` says that
vanishing of these orders at EVERY finite prime makes that section
an integral generator. We combine those two results here and obtain
an ACTUAL R-linear isomorphism with R, not just equality in Pic R.

**Unproved geometric producers, deliberately NOT declared as axioms:**
(1) realize `J, μ, δ` as the determinant/Deligne/discriminant lines
of the original projective flat arithmetic surface;
(2) construct the generic Mumford section on the smooth generic fibre;
(3) derive `ord_v(μ) = δ_v` from actual local geometry (for semistable
nodes first, then for the frozen general lci correction).
The rank-one generic-fibre fact `hTensor` is elementary linear algebra,
not a Mumford normalization assumption.

Thus this theorem closes the *formal descent step*, while leaving
the actual Mumford geometry as a precise, auditable frontier.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct nonZeroDivisors
open IsDedekindDomain FractionalIdeal Module

namespace ArithCoh.Mumford.CriticalPath

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

/-- The original uncorrected generic Mumford difference lattice,
tensored with the inverse discriminant line. No replacement model. -/
noncomputable def correctedMumfordLine
    (J : FractionalIdeal R⁰ K) (μ : V)
    (δ : HeightOneSpectrum R →₀ ℤ) :
    Submodule R (V ⊗[K] Module.Dual K K) :=
  tensorLattice K (lineSpan (J : Submodule R K) μ)
    (dualLattice K (divisorLine K δ))

/-- The actual correction of the chosen generic Mumford section. -/
noncomputable def correctedMumfordSection (μ : V) :
    V ⊗[K] Module.Dual K K :=
  μ ⊗ₜ[K] (LinearMap.id : Module.Dual K K)

theorem correctedMumfordSection_ne_zero {μ : V} (hμ : μ ≠ 0) :
    correctedMumfordSection (K := K) μ ≠ 0 := by
  unfold correctedMumfordSection
  have hid : (LinearMap.id : Module.Dual K K) ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h (1 : K)
    simpa using hh
  exact tmul_ne_zero_of_ne_zero (K := K) hμ hid

/-- This is an invertible rank-one integral lattice because both
factors are the original invertible lattices. -/
theorem correctedMumfordLine_isLineLattice
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    {μ : V} (hμ : μ ≠ 0)
    (δ : HeightOneSpectrum R →₀ ℤ) :
    IsLineLattice K (correctedMumfordLine J μ δ) := by
  unfold correctedMumfordLine
  exact (isLineLattice_lineSpan hJ hμ).tensorLattice
    ((isLineLattice_divisorLine (K := K) δ).dualLattice (Module.finrank_self K))

/-- The geometric target is now exactly the order of the uncorrected
section, with the discriminant correction subtracted. -/
theorem correctedMumfordSection_order
    (v : HeightOneSpectrum R)
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    {μ : V} (hμ : μ ≠ 0)
    (δ : HeightOneSpectrum R →₀ ℤ) :
    sectionOrd K v (correctedMumfordLine J μ δ)
      (correctedMumfordSection (K := K) μ) =
        sectionOrd K v (lineSpan (J : Submodule R K) μ) μ - δ v := by
  simpa only [correctedMumfordLine, correctedMumfordSection] using
    (sectionOrd_mumford_correction (K := K) v hJ hμ δ)

/-- **Local-to-global Mumford critical lemma.** Suppose the chosen
genuine generic Mumford comparison has exactly the geometric
discriminant multiplicity at each height-one prime.
Then it generates the full corrected integral difference lattice.
No powered trivialization, odd comparison, or 2-primary input is used.
No equality of Picard classes is assumed. -/
theorem correctedMumfordLine_eq_span_of_orders
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    {μ : V} (hμ : μ ≠ 0)
    (δ : HeightOneSpectrum R →₀ ℤ)
    (hTensor : Module.finrank K (V ⊗[K] Module.Dual K K) = 1)
    (hOrders : ∀ v : HeightOneSpectrum R,
      sectionOrd K v (lineSpan (J : Submodule R K) μ) μ = δ v) :
    correctedMumfordLine J μ δ = R ∙ correctedMumfordSection (K := K) μ := by
  apply (eq_span_iff_forall_sectionOrd_eq_zero hTensor
    (correctedMumfordLine_isLineLattice hJ hμ δ)
    (correctedMumfordSection_ne_zero hμ)).2
  intro v
  rw [correctedMumfordSection_order v hJ hμ δ, hOrders v]
  exact sub_self _

/-- An ACTUAL canonical-on-the-given-section integral line isomorphism.
This is stronger than a Picard-class equality and preserves the
chosen generic normalization. -/
noncomputable def correctedMumfordTrivialization
    {J : FractionalIdeal R⁰ K} (hJ : J ≠ 0)
    {μ : V} (hμ : μ ≠ 0)
    (δ : HeightOneSpectrum R →₀ ℤ)
    (hTensor : Module.finrank K (V ⊗[K] Module.Dual K K) = 1)
    (hOrders : ∀ v : HeightOneSpectrum R,
      sectionOrd K v (lineSpan (J : Submodule R K) μ) μ = δ v) :
    correctedMumfordLine J μ δ ≃ₗ[R] R :=
  latticeEquivOfGenerator K
    (correctedMumfordLine_eq_span_of_orders hJ hμ δ hTensor hOrders)
    (correctedMumfordSection_ne_zero hμ)

end ArithCoh.Mumford.CriticalPath
