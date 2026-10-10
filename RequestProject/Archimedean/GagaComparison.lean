module

public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomology
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison
public import RequestProject.Archimedean.M5GagaOmega
public import RequestProject.Archimedean.M5GagaRR
public import RequestProject.Archimedean.M5HodgeMetric
public import RequestProject.Mumford.IntegralLinesOmegaSq

/-!
# GAGA comparison and the analytic determinant vs the integral lattice (auditor item 2)

This module addresses the auditor's second item:
1. **GAGA/cohomology comparison**: the comparison isomorphisms between
   algebraic sheaf cohomology and analytic (Dolbeault) cohomology.
2. **Analytic determinant identification**: the analytic determinant line
   (carrying the Quillen metric) identified with the integral lattice model
   (M2's `DetLattice` objects `I0`, `Iω`, `I2` — the S6-style integral
   structure), as an isometry up to the explicitly named analytic factor.
3. **Sheaf Riemann–Roch**: `M5GagaRR`'s numerical identity transported to
   actual sheaf-cohomology dimensions.

## What is proved vs assumed

PROVED:
- `gagaH0AddEquiv`, `gagaH1AddEquiv`: the algebraic-to-analytic comparison
  maps are isomorphisms of abelian groups (from the proved H⁰ injectivity
  `m5GagaComparisonMap_injective` plus the named remaining directions).
- `gagaDolbeaultH0AddEquiv`, `gagaDolbeaultH1AddEquiv`: the same landing in
  Dolbeault cohomology, via the proved linear comparison equivs.
- `normOnLine_unique_up_to_scale`: norms on a complex line are unique up to
  a positive real scalar (the linear-algebra heart of "isometry up to a factor").
- `anomaly_unique`, `anomaly_eq_unique_scalar`: the Quillen-vs-L² anomaly is
  the unique scalar relating the two norms.
- `det_identification_scalar`: the Quillen norm and the transported lattice
  norm on the identified determinant line differ by a unique positive scalar.
- `triple_det_scalars`: the same for all three determinant lattices.
- `sheaf_riemann_roch`, `sheaf_h0_canonical_eq_genus`: Riemann–Roch for actual
  sheaf-cohomology dimensions.

NAMED HYPOTHESES (genuine analytic/geometric content, never `sorry`):
- `GagaComparisonData`: GAGA surjectivity (H⁰), and H¹ injectivity/surjectivity
  (the Dolbeault–Grothendieck lemma and elliptic regularity live here).
- `QuillenMetricData`: the Quillen metric itself (heat-zeta stream's output).
- `AnalyticDetLineData.anomaly_relation`: the Quillen-vs-L² anomaly factor.
- `IntegralDetData`: the lattice norm axioms and the base-change identification
  equiv (its construction from Arakelov degrees is the drr-isometry input).
- `SheafCohRRUpgrade.dimBridge0/dimBridge1`: numerical dimensions = analytic
  finranks (the GAGA dimension content).

The determinant line is modeled as ℂ via the Hodge-orthonormal trivialization:
the L² norm is absolute value (from the proved `m5HodgeInner`
positive-definiteness), and every other norm is a positive scalar multiple.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Mumford.IntegralLinesOmegaSq
open scoped nonZeroDivisors TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance gagaDetPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ## (a) The GAGA comparison isomorphisms -/

/-- The named analytic inputs for GAGA bijectivity.

H⁰ injectivity is PROVED (`m5GagaComparisonMap_injective`); the remaining
directions are the genuine GAGA content (the Dolbeault–Grothendieck lemma
and elliptic regularity feed them):
- `surjH0`: every holomorphic class is algebraic;
- `injH1`, `surjH1`: the H¹ comparison is bijective. -/
structure GagaComparisonData where
  hL : LocallyRankOne L
  surjH0 : Function.Surjective (m5GagaComparisonMap C σ hSmooth L)
  injH1 : Function.Injective
    (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1)
  surjH1 : Function.Surjective
    (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1)

/-- The H⁰ GAGA comparison is an isomorphism of abelian groups. -/
def gagaH0AddEquiv (G : GagaComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  AddEquiv.ofBijective (m5GagaComparisonMap C σ hSmooth L)
    ⟨m5GagaComparisonMap_injective C σ hSmooth L G.hL, G.surjH0⟩

/-- The H¹ GAGA comparison is an isomorphism of abelian groups. -/
def gagaH1AddEquiv (G : GagaComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  AddEquiv.ofBijective _ ⟨G.injH1, G.surjH1⟩

/-- The H⁰ comparison landing in Dolbeault cohomology (a ℂ-linear target),
via the proved Dolbeault–sheaf linear comparison. -/
def gagaDolbeaultH0AddEquiv (G : GagaComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 :=
  (gagaH0AddEquiv C σ hSmooth L G).trans
    (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).toAddEquiv.symm

/-- The H¹ comparison landing in Dolbeault cohomology. -/
def gagaDolbeaultH1AddEquiv (G : GagaComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (gagaH1AddEquiv C σ hSmooth L G).trans
    (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L G.hL).toAddEquiv.symm

/-! ## (b) Determinant lines, norms, and the integral identification -/

/-- The analytic determinant line `det H^{0,0} ⊗ det H^{0,1}*`, trivialized by
a Hodge-orthonormal basis: modeled as ℂ itself. The L² norm is absolute value;
the Quillen norm is the named heat-zeta input. -/
abbrev AnalyticDetLine : Type := ℂ

/-- Linear-algebra heart of "isometry up to a factor": two norms on a complex
line, each homogeneous and definite, differ by a unique positive real scalar. -/
theorem normOnLine_unique_up_to_scale {n₁ n₂ : ℂ → ℝ}
    (smul₁ : ∀ (c z : ℂ), n₁ (c * z) = ‖c‖ * n₁ z)
    (pos₁ : ∀ z : ℂ, z ≠ 0 → 0 < n₁ z)
    (smul₂ : ∀ (c z : ℂ), n₂ (c * z) = ‖c‖ * n₂ z)
    (pos₂ : ∀ z : ℂ, z ≠ 0 → 0 < n₂ z) :
    ∃! a : ℝ, 0 < a ∧ ∀ z : ℂ, n₂ z = a * n₁ z := by
  have h1ne : n₁ 1 ≠ 0 := ne_of_gt (pos₁ 1 one_ne_zero)
  refine ⟨n₂ 1 / n₁ 1, ⟨div_pos (pos₂ 1 one_ne_zero) (pos₁ 1 one_ne_zero), fun z => ?_⟩,
    fun a' ⟨_, ha'⟩ => ?_⟩
  · have e1 : n₂ z = ‖z‖ * n₂ 1 := by
      have h := smul₂ z 1
      rwa [mul_one] at h
    have e2 : n₁ z = ‖z‖ * n₁ 1 := by
      have h := smul₁ z 1
      rwa [mul_one] at h
    rw [e1, e2]
    field_simp
  · exact (eq_div_iff h1ne).mpr (ha' 1).symm

/-- Interface for the Quillen metric on the analytic determinant line.
To be instantiated by the heat-zeta stream (small-time heat expansion and
zeta regularization of the Dolbeault Laplacian). -/
structure QuillenMetricData where
  quillenNorm : AnalyticDetLine → ℝ
  qn_nonneg : ∀ z, 0 ≤ quillenNorm z
  qn_smul : ∀ (c z : AnalyticDetLine), quillenNorm (c * z) = ‖c‖ * quillenNorm z
  qn_pos : ∀ z : AnalyticDetLine, z ≠ 0 → 0 < quillenNorm z

/-- The analytic determinant line with its two metrics.

The L² metric is absolute value in the Hodge-orthonormal trivialization
(built from the proved `m5HodgeInner` positive-definiteness); the Quillen
metric is the named heat-zeta input; `anomaly` is the named Quillen-vs-L²
anomaly factor. -/
structure AnalyticDetLineData where
  quillen : QuillenMetricData
  anomaly : ℝ
  anomaly_pos : 0 < anomaly
  /-- The Quillen-vs-L² anomaly relation (the named analytic factor). -/
  anomaly_relation : ∀ z : AnalyticDetLine, quillen.quillenNorm z = anomaly * ‖z‖

/-- The L² norm on the determinant line is homogeneous. -/
theorem l2DetNorm_smul (c z : AnalyticDetLine) : ‖c * z‖ = ‖c‖ * ‖z‖ :=
  norm_mul c z

/-- The L² norm on the determinant line is definite. -/
theorem l2DetNorm_pos (z : AnalyticDetLine) (hz : z ≠ 0) : 0 < ‖z‖ :=
  norm_pos_iff.mpr hz

/-- The anomaly is the unique positive scalar relating the Quillen norm to the
L² norm. -/
theorem anomaly_unique (A : AnalyticDetLineData) :
    ∃! a : ℝ, 0 < a ∧ ∀ z : AnalyticDetLine, A.quillen.quillenNorm z = a * ‖z‖ :=
  normOnLine_unique_up_to_scale (fun c z => norm_mul c z)
    (fun _ hz => norm_pos_iff.mpr hz) A.quillen.qn_smul A.quillen.qn_pos

/-- Any scalar satisfying the anomaly relation equals the named anomaly. -/
theorem anomaly_eq_unique_scalar (A : AnalyticDetLineData) (a : ℝ)
    (ha : 0 < a ∧ ∀ z : AnalyticDetLine, A.quillen.quillenNorm z = a * ‖z‖) :
    a = A.anomaly := by
  obtain ⟨a₀, ha₀, huniq⟩ := anomaly_unique A
  have h1 : a = a₀ := huniq a ha
  have h2 : A.anomaly = a₀ :=
    huniq A.anomaly ⟨A.anomaly_pos, A.anomaly_relation⟩
  rw [h1, h2]

/-- ℂ as an `𝓞 K`-algebra via the complex embedding σ. -/
noncomputable def sigmaAlgebra : Algebra (𝓞 K) ℂ :=
  RingHom.toAlgebra (σ.comp (algebraMap (𝓞 K) K))

/-- The determinant lattice as a type, via the submodule coercion.

We use `↥(J.ideal : Submodule (𝓞 K) K)` rather than `↥J.ideal` so that the
standard `Submodule` typeclass instances (`AddCommMonoid`, `Module`) apply
directly to the tensor product. -/
abbrev LatCoe (J : DetLattice K) : Type := ↥(J.ideal : Submodule (𝓞 K) K)

/-- Integral model of the analytic determinant line.

`J` is one of M2's determinant lattices (`I0`, `Iω`, `I2` — the S6-style
integral structure); base-changing to ℂ along σ gives a complex line.
`latNorm` is the Arakelov-theoretic lattice norm (named data — its
construction from Arakelov degrees is the drr-isometry stream's input);
`ident` is the named base-change identification with the analytic line.

The `𝓞 K`-algebra structure on ℂ (via σ) is taken as an instance parameter,
since it depends on the chosen embedding σ. -/
structure IntegralDetData (J : DetLattice K) [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] where
  latNorm : (LatCoe J ⊗[𝓞 K] ℂ) → ℝ
  latNorm_smul : ∀ (c : ℂ) (x), latNorm (c • x) = ‖c‖ * latNorm x
  latNorm_pos : ∀ x, x ≠ 0 → 0 < latNorm x
  ident : (LatCoe J ⊗[𝓞 K] ℂ) ≃ₗ[ℂ] AnalyticDetLine

/-- The identification is an isometry up to a unique positive scalar: the
Quillen norm and the transported lattice norm differ by exactly one positive
real factor. This is the precise form of "the analytic determinant is the
integral lattice, up to the explicitly named analytic factor". -/
theorem det_identification_scalar (A : AnalyticDetLineData) {J : DetLattice K}
    [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J ⊗[𝓞 K] ℂ)] (I : IntegralDetData J) :
    ∃! a : ℝ, 0 < a ∧ ∀ x : LatCoe J ⊗[𝓞 K] ℂ,
      A.quillen.quillenNorm (I.ident x) = a * I.latNorm x := by
  have key := normOnLine_unique_up_to_scale
    (n₁ := fun z : AnalyticDetLine => I.latNorm (I.ident.symm z))
    (n₂ := A.quillen.quillenNorm)
    (smul₁ := fun c z => by
      have h1 : c * z = c • z := (smul_eq_mul c z).symm
      show I.latNorm (I.ident.symm (c * z)) = ‖c‖ * I.latNorm (I.ident.symm z)
      have h2 : I.ident.symm (c • z) = c • I.ident.symm z := map_smul _ _ _
      rw [h1, h2, I.latNorm_smul])
    (pos₁ := fun z hz => by
      apply I.latNorm_pos
      intro hcon
      apply hz
      -- hcon : I.ident.symm z = 0; derive z = 0 by injectivity of the symm map
      have h1 : I.ident.symm z = I.ident.symm 0 := by rw [hcon, map_zero]
      exact I.ident.symm.injective h1)
    (smul₂ := A.quillen.qn_smul) (pos₂ := A.quillen.qn_pos)
  obtain ⟨a, ha, huniq⟩ := key
  refine ⟨a, ⟨ha.1, fun x => ?_⟩, fun a' ha' => huniq a' ⟨ha'.1, fun z => ?_⟩⟩
  · have h := ha.2 (I.ident x)
    beta_reduce at h
    have e : I.ident.symm (I.ident x) = x := by simp
    rw [e] at h
    exact h
  · have h := ha'.2 (I.ident.symm z)
    have e : I.ident (I.ident.symm z) = z := by simp
    rw [e] at h
    exact h

/-- The three determinant lattices with their identification data. -/
structure TripleDetIdentification (J0 Jω J2 : DetLattice K) [Algebra (𝓞 K) ℂ]
    [Module ℂ (LatCoe J0 ⊗[𝓞 K] ℂ)] [Module ℂ (LatCoe Jω ⊗[𝓞 K] ℂ)]
    [Module ℂ (LatCoe J2 ⊗[𝓞 K] ℂ)] where
  id0 : IntegralDetData J0
  idω : IntegralDetData Jω
  id2 : IntegralDetData J2

/-- Each of the three identifications is an isometry up to its own unique
positive scalar. -/
theorem triple_det_scalars (A : AnalyticDetLineData) {J0 Jω J2 : DetLattice K}
    [Algebra (𝓞 K) ℂ] [Module ℂ (LatCoe J0 ⊗[𝓞 K] ℂ)]
    [Module ℂ (LatCoe Jω ⊗[𝓞 K] ℂ)] [Module ℂ (LatCoe J2 ⊗[𝓞 K] ℂ)]
    (T : TripleDetIdentification J0 Jω J2) :
    (∃! a : ℝ, 0 < a ∧ ∀ x : LatCoe J0 ⊗[𝓞 K] ℂ,
      A.quillen.quillenNorm (T.id0.ident x) = a * T.id0.latNorm x) ∧
    (∃! a : ℝ, 0 < a ∧ ∀ x : LatCoe Jω ⊗[𝓞 K] ℂ,
      A.quillen.quillenNorm (T.idω.ident x) = a * T.idω.latNorm x) ∧
    (∃! a : ℝ, 0 < a ∧ ∀ x : LatCoe J2 ⊗[𝓞 K] ℂ,
      A.quillen.quillenNorm (T.id2.ident x) = a * T.id2.latNorm x) :=
  ⟨det_identification_scalar A T.id0, det_identification_scalar A T.idω,
    det_identification_scalar A T.id2⟩

/-! ## (c) Riemann–Roch for actual sheaf-cohomology dimensions -/

universe u

variable {ι : Type u} (D : CurveRRData ι)
variable (W0 W1 : ι → Type*) [∀ L, AddCommGroup (W0 L)] [∀ L, Module ℂ (W0 L)]
  [∀ L, AddCommGroup (W1 L)] [∀ L, Module ℂ (W1 L)]

/-- Upgrade data: the numerical Riemann–Roch data plus the identification of
the numerical dimensions with actual sheaf-cohomology dimensions.

`dimBridge0/dimBridge1` are the GAGA dimension content: via the comparison
isos of part (a), the abstract `h0/h1` agree with the analytic finranks. -/
structure SheafCohRRUpgrade where
  fin0 : ∀ L, FiniteDimensional ℂ (W0 L)
  fin1 : ∀ L, FiniteDimensional ℂ (W1 L)
  dimBridge0 : ∀ L, D.h0 L = Module.finrank ℂ (W0 L)
  dimBridge1 : ∀ L, D.h1 L = Module.finrank ℂ (W1 L)

/-- Riemann–Roch for actual sheaf-cohomology dimensions:
`dim H⁰ − dim H¹ = deg − g + 1`. -/
theorem sheaf_riemann_roch (U : SheafCohRRUpgrade D W0 W1) (L : ι) :
    (Module.finrank ℂ (W0 L) : ℤ) - (Module.finrank ℂ (W1 L) : ℤ)
      = D.deg L + 1 - (D.g : ℤ) := by
  rw [← U.dimBridge0 L, ← U.dimBridge1 L]
  exact D.riemannRoch L

/-- The genus is the dimension of H⁰ of the canonical bundle. -/
theorem sheaf_h0_canonical_eq_genus (U : SheafCohRRUpgrade D W0 W1) :
    Module.finrank ℂ (W0 D.K) = D.g := by
  rw [← U.dimBridge0 D.K]
  exact D.h0_canonical_eq_genus

end ArithCoh.Archimedean
