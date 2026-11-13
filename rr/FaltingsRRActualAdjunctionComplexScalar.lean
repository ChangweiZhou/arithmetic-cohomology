import FaltingsRRActualAdjunctionPointCoordinate
import FaltingsRRActualAdjunctionUnitPoint
import FaltingsRRActualResiduePairingMatrix
import FaltingsRRActualAdjunctionOriginalRows

/-! PRIVATE INCOMPLETE SOURCE CONSUMER / UNCOMPILED.
The imported original-row application now has a concrete source body. Its
remaining unresolved import is the actual four trace-adjoint equations and
their literal cone exponents. The two original arithmetic insertion
readbacks, three paired image-row determinants, and actual Serre coefficient
applications have source bodies. Nothing here is compiler-accepted, and no
compatibility hypothesis replaces an unresolved original trace producer.

The scalar extraction below is complete: it cancels genuine nonzero integral
lambda and quotient-lattice elements, not assumed free integral bases.
The coordinate used here is the existing arithmetic lambda lattice coordinate,
not a metric. The final result retains the SAME R_eta and Q_unit.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped Classical TensorProduct Topology
local macro "resPointLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resPointLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resPointLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (resPointLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resPointLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resPointLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (resPointLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
local instance : Fintype J := Fintype.ofFinite _
local notation "hS" => arithmeticSerreTarget_locallyRankOne C _ (E).cartier
local notation "n" => (originalSupportedCanonicalDetData C₀ E S hS).rank
local notation "b" => originalSupportedCanonicalPointBasis C₀ E S hS w.embedding
local notation "c[" j "]" => actualRRHorizontalCanonicalResiduePointCoordinate
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p hp omega_rel eOmega
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "a[" j "]" => actualRRHorizontalCanonicalResiduePointWeight
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "ha[" j "]" => actualRRHorizontalCanonicalResiduePointWeight_pos
  C hregular hdim hSmooth w (P w) (A w) (hConnected w) p omega_rel
    (primeHorizontalOriginalPoint C₀ E w.embedding j)
local notation "η[" j "]" => actualRRHorizontalCanonicalResidueVector C hregular hdim hSmooth
  P A hConnected omega_rel eOmega hcanonical w p hp j
local notation "G[" j "]" => actualRRHorizontalCanonicalResidueMultiplier C hregular hdim hSmooth
  P A hConnected w p hp j
local notation "e" => actualRRSupportFramePointIndex C₀ E w.embedding S hS
  (fun j => c[j]) (fun j => a[j]) (fun j => ha[j])



local instance : Algebra (𝓞 K) ℂ :=
  (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf (E).ι
local notation "hO" => locallyRankOne_unit C.X
local notation "M" => commonCechFiniteModel C₀ I (E).cartier
local notation "p₀" => integralDeterminantData R K (M).P0
local notation "p₁" => integralDeterminantData R K (M).P1
local notation "eI" => originalArithmeticPointLambdaEquiv C I (E).cartier w.embedding

/-- Terminal actual scalar extraction. The row call below is
the concrete two-original-row application, with three paired image-row
determinants and the actual S6 coefficients. Its aggregate trace import is
still pending; it is not an input to this theorem. -/
theorem actualRRAdjunctionCanonicalScalar_residueDet :
    ‖w.embedding (originalAdjunctionCanonicalScalar C E hO)‖ =
      ‖(actualRRHorizontalCanonicalResidueEvaluationMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp).det‖ *
      actualRRRestrictionUnitFrameNorm C₀ E w.embedding := by
  obtain ⟨x, u, v, hx, hu, hv⟩ :=
    originalAdjunctionCanonical_nonzero_generators C E w.embedding
  let l := originalAdjunctionIdealPointCoordinate C E w.embedding
  let z := eI ((1 : ℂ) ⊗ₜ[R] x)
  have hz : l z ≠ 0 := (l.map_ne_zero_iff).mpr hx
  let mass : ℝ := ‖w.embedding (u : K)‖ * ‖w.embedding (v : K)‖ * ‖l z‖
  have hmass : mass ≠ 0 :=
    mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv))
      (norm_ne_zero_iff.mpr hz)
  let out := eI (((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
    ((1 : ℂ) ⊗ₜ[R]
      ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm u) ⊗ₜ[R] v)))
  have hc : ‖l out‖ = ‖w.embedding (originalAdjunctionCanonicalScalar C E hO)‖ * mass := by
    have h := originalAdjunctionCanonicalScalar_point_stabilized C E hO w.embedding x u v
    change out = (w.embedding (originalAdjunctionCanonicalScalar C E hO) *
      w.embedding (u : K) * w.embedding (v : K)) • z at h
    rw [h, map_smul, smul_eq_mul, norm_mul, norm_mul, norm_mul]
    dsimp only [mass]
    ring
  -- Concrete actual-row producer, not a supplied norm/isometry. Its trace
  -- dependencies remain explicitly unresolved until their source bodies exist.
  -- Its source expands originalAdjunctionIntegralStabilized, applies the two
  -- originalArithmeticInsertion_point equations and the two proved actual
  -- originalPointSerreLambda_coefficient_norm equations, then applies the
  -- three originalDualRowPairing_determinants and their scalar cancellation.
  have hr := originalAdjunctionIntegralStabilized_originalRows_norm
    C hregular hdim hSmooth P A hConnected omega_rel eOmega hcanonical w p hp x u v
  change ‖l out‖ =
    ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp
        (actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
          P A hConnected omega_rel eOmega hcanonical w p hp)).det‖ * mass at hr
  have hscalar : ‖w.embedding (originalAdjunctionCanonicalScalar C E hO)‖ =
      ‖(actualRRCanonicalSignedResiduePairingMatrix C hregular hdim hSmooth
        P A hConnected omega_rel eOmega hcanonical w p hp
          (actualRRCanonicalResidueConeExponent C hregular hdim hSmooth
            P A hConnected omega_rel eOmega hcanonical w p hp)).det‖ := by
    exact (mul_right_cancel₀ hmass) (hc.symm.trans hr)
  rw [hscalar, actualRRCanonicalSignedResiduePairingMatrix_det_norm]

end ArithCoh.Faltings.RiemannRochConstruction
