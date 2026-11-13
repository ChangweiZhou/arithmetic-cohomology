import FaltingsRRFinalTheorem
import FaltingsArakelovPrincipalPoints
import FaltingsRRLineBundleFinalAssembly

/-! # M5ce (numeric part, R00): κ_ω = (·, K̂) and invariance of χ under principal divisors

* `ArakelovOmegaLogRatioConstant c`: at every place `w`, the Green-vs-residue log ratio
  `actualRROmegaGreenResidueLogRatio` (the summand of the horizontal correction δ(E) of
  `actualRRLineBundleCanonicalPairing`) equals one constant `c w` at every complex point of every
  horizontal prime. This is the analytic content of "the residue metric is admissible": the
  ratio of the Green metric of `O(omega_rel)` (transported by `eOmega`) and the residue metric
  of `ω` is a positive function on `X_w` whose `log` has `Δ_F = deg(omega_rel_K) − (2g − 2) = 0`,
  hence is constant on the connected `X_w`.
* `arakelovCanonicalDivisor omega_rel c = omega_rel + Σ_w c_w F_w` is `K̂` with `Ô(K̂) = ω̂`.
* **(a)** `actualRRLineBundleCanonicalPairing_eq_pair`: given `ArakelovOmegaLogRatioConstant c`,
  `κ_ω(D) = (D, K̂)` for every `D`.
* **(b)** `actualRRGreenHaarChi_add_principal`: with (a), and `(div̂ f, ·) = 0` (M5b), the χ of
  Faltings' RR satisfies `χ(D + div̂ f) = χ(D)`;
  `actualRRGreenHaarChi_add_principal_of_localStructure` takes the M5b open Props
  (`ArakelovPrincipalLocalStructure`, `ArakelovPrincipalFiniteProduct`, the in-support rows) as
  hypotheses under their exact names.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

attribute [local instance] coordinateAlgebra
local instance m5ceGenericField (E : RelEffCartierDivisor C.f) [IsIntegral E.D] :
    Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance m5ceGenericFinite (E : RelEffCartierDivisor C.f) [IsIntegral E.D] :
    FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance m5ceGenericSeparable (E : RelEffCartierDivisor C.f) [IsIntegral E.D] :
    Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

/-- **Named Prop (the analytic step of M5ce (a))**: the Green-vs-residue log ratio is the
constant `c w` at every complex point of every horizontal prime over `w`. -/
def ArakelovOmegaLogRatioConstant (c : InfinitePlace K → ℝ) : Prop :=
  ∀ (p : RR.Prime C₀) (hp : (C.f p.1).asIdeal = ⊥) (w : InfinitePlace K) (j),
    actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected
      omega_rel eOmega p hp w j = c w

/-- The Arakelov canonical divisor `K̂ = omega_rel + Σ_w c_w F_w`. -/
def arakelovCanonicalDivisor (c : InfinitePlace K → ℝ) : RR.Divisor C₀ :=
  omega_rel + ∑ w : InfinitePlace K, infiniteFibre (RR.Prime C₀) (InfinitePlace K) w (c w)

/-- `#E_w(ℂ) = deg p` for the support index of the horizontal correction. -/
theorem m5ce_supportIndex_card (p : RR.Prime C₀) (hp : (C.f p.1).asIdeal = ⊥) (σ : K →+* ℂ) :
    letI : IsIntegral (RR.horizontalCartier C₀ hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
    letI : Fintype (actualHorizontalResidueSupportIndex C
        (RR.horizontalCartier C₀ hregular hdim p hp) σ) := Fintype.ofFinite _
    (Fintype.card (actualHorizontalResidueSupportIndex C
        (RR.horizontalCartier C₀ hregular hdim p hp) σ) : ℝ) =
      RR.primeGenericDegree C₀ hregular hdim p := by
  haveI : IsIntegral (RR.horizontalCartier C₀ hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
  letI : Fintype (actualHorizontalResidueSupportIndex C
      (RR.horizontalCartier C₀ hregular hdim p hp) σ) := Fintype.ofFinite _
  rw [RR.primeGenericDegree_eq_unitRank C₀ hregular hdim p hp, ← Nat.card_eq_fintype_card]
  have h := Nat.card_congr (actualRRRestrictionUnitPointIndexEquiv C₀
    (RR.horizontalCartier C₀ hregular hdim p hp) σ)
  rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- Under the constancy, `δ(E_p) = Σ_w mult_w · c_w · deg p` (and `0 = deg p` vertically). -/
theorem m5ce_primeTraceDefect (c : InfinitePlace K → ℝ)
    (hc : ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P A hConnected omega_rel eOmega c)
    (p : RR.Prime C₀) :
    actualRRPrimeTraceDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega p =
      ∑ w : InfinitePlace K, c w * (w.mult : ℝ) * RR.primeGenericDegree C₀ hregular hdim p := by
  unfold actualRRPrimeTraceDefect
  split_ifs with hp
  · unfold actualRRTraceAdjunctionDefect
    refine Finset.sum_congr rfl fun w _ => ?_
    haveI : IsIntegral (RR.horizontalCartier C₀ hregular hdim p hp).D :=
      RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
    letI : Fintype (actualHorizontalResidueSupportIndex C
        (RR.horizontalCartier C₀ hregular hdim p hp) w.embedding) := Fintype.ofFinite _
    have hcard := m5ce_supportIndex_card C hregular hdim p hp w.embedding
    simp only [hc p hp w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hcard]
    ring
  · rw [RR.primeGenericDegree_vertical C₀ hregular hdim p hp]
    simp only [mul_zero, Finset.sum_const_zero]

/-- `(D, Σ_w c_w F_w) = Σ_w c_w mult_w deg D_K`. -/
theorem m5ce_pair_fibres (c : InfinitePlace K → ℝ) (D : RR.Divisor C₀) :
    (actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).pair D (∑ w : InfinitePlace K, infiniteFibre (RR.Prime C₀) (InfinitePlace K) w (c w)) =
      ∑ w : InfinitePlace K, c w * (w.mult : ℝ) *
        D.1.sum (fun p n => (n : ℝ) * RR.primeGenericDegree C₀ hregular hdim p) := by
  have hsum : ∀ s : Finset (InfinitePlace K),
      (actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).pair D (∑ w ∈ s, infiniteFibre (RR.Prime C₀) (InfinitePlace K) w (c w)) =
        ∑ w ∈ s, (actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).pair D (infiniteFibre (RR.Prime C₀) (InfinitePlace K) w (c w)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, AdditiveIntersection.zero_right]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, (actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).add_right, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ArakelovPairingSpec.actual_fibre_right C₀ hregular hdim hSmooth P A hConnected D w (c w)]
  rfl

/-- **M5ce (a)**: if the Green-vs-residue log ratio is constant at each place (the analytic
content of admissibility), then `κ_ω(D) = (D, K̂)` with `K̂ = omega_rel + Σ_w c_w F_w`. -/
theorem actualRRLineBundleCanonicalPairing_eq_pair (c : InfinitePlace K → ℝ)
    (hc : ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P A hConnected omega_rel eOmega c)
    (D : RR.Divisor C₀) :
    actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hConnected omega_rel eOmega D =
      (actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).pair D (arakelovCanonicalDivisor C omega_rel c) := by
  unfold actualRRLineBundleCanonicalPairing arakelovCanonicalDivisor
  rw [(actualRRIntersection C₀ hregular hdim hSmooth P A hConnected).add_right, m5ce_pair_fibres]
  congr 1
  simp_rw [m5ce_primeTraceDefect C hregular hdim hSmooth P A hConnected omega_rel eOmega c hc]
  unfold Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-! ### (b): invariance of χ under principal divisors -/

variable (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI

/-- **M5ce (b)**: given (a) (`ArakelovOmegaLogRatioConstant`) and the M5b vanishing
`(div̂ f, E) = 0` for all `E`, `χ(D + div̂ f) = χ(D)` for Faltings' χ. -/
theorem actualRRGreenHaarChi_add_principal (c : InfinitePlace K → ℝ)
    (hc : ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P A hCon omega_rel eOmega c)
    (F : RR.Divisor C₀)
    (hF : ∀ E : RR.Divisor C₀, (actualRRIntersection C₀ hregular hdim hSmooth P A hCon).pair F E = 0)
    (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos (D + F) =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos D := by
  have hRR := fun E => RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel
    eOmega hGI E
  rw [hRR (D + F), hRR D,
    actualRRLineBundleCanonicalPairing_eq_pair C hregular hdim hSmooth P A hCon omega_rel eOmega
      c hc,
    actualRRLineBundleCanonicalPairing_eq_pair C hregular hdim hSmooth P A hCon omega_rel eOmega
      c hc]
  set J := actualRRIntersection C₀ hregular hdim hSmooth P A hCon
  have h1 : J.pair (D + F) (D + F) = J.pair D D := by
    rw [J.add_right, AdditiveIntersection.add_left, AdditiveIntersection.add_left, hF, hF,
      J.symm D F, hF]
    ring
  have h2 : J.pair (D + F) (arakelovCanonicalDivisor C omega_rel c) =
      J.pair D (arakelovCanonicalDivisor C omega_rel c) := by
    rw [AdditiveIntersection.add_left, hF, add_zero]
  rw [h1, h2]

/-- **M5ce (b)** for `F = div̂ f`, with the M5b open Props as hypotheses under their exact
names (`ArakelovPrincipalLocalStructure`, `ArakelovPrincipalFiniteProduct`, the in-support rows
of `arakelovPrincipal_pair_eq_zero_of_localStructure`). -/
theorem actualRRGreenHaarChi_add_principal_of_localStructure (c : InfinitePlace K → ℝ)
    (hc : ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P A hCon omega_rel eOmega c)
    (f : C.X.functionFieldˣ)
    (hL : RR.ArakelovPrincipalLocalStructure C₀ hregular hdim hSmooth P A hCon f)
    (hFp : RR.ArakelovPrincipalFiniteProduct C₀ hregular hdim f)
    (hS : ∀ p : RR.Prime C₀, (C.f p.1).asIdeal = ⊥ →
      p ∈ (RR.actualRRFiniteOrdDivisor C₀ hregular f).support →
        RR.arakelovPrincipalRow C₀ hregular hdim hSmooth P A hCon f p = 0)
    (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos
        (D + RR.arakelovPrincipal C₀ hregular hSmooth P A f) =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos D :=
  actualRRGreenHaarChi_add_principal C hregular hdim hSmooth P A omega_rel eOmega hGI ν0 hν0Hom
    hν0Pos c hc _ (fun E => RR.arakelovPrincipal_pair_eq_zero_of_localStructure C₀ hregular hdim
      hSmooth P A hCon (ArakelovPairingSpec.actual C₀ hregular hdim hSmooth P A hCon) f hL hFp hS E)
    D

end ArithCoh.Faltings.RiemannRochConstruction
