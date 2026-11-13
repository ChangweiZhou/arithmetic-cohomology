import FaltingsRRVerticalNativeTwoRowIndices
import FaltingsRRVerticalCartierEulerReadback
import Mathlib.NumberTheory.NumberField.FinitePlaces

/- SOURCE ONLY / UNCOMPILED. The actual native canonical correction follows
from the TWO original Cartier six-term identities, the actual ambient S3B
naturality square, ordinary O_K-dual image-index equality, and full H1 torsion
cardinality. Neither a supported-duality premise nor a canonical-degree value
is supplied. The final degree is the independently defined finite-zero-scheme
geometric degree, read back through the existing native curve Euler theorem. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.Calculus
local macro "canonicalNativeDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

abbrev nativeCanonicalOriginalQuotientH (q : ℕ) :=
  verticalCartierQ C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalUnit C) (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) q
abbrev nativeCanonicalDualQuotientH (q : ℕ) :=
  verticalCartierQ C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalDualLine C hregular hdim x v hx)
    (arithmeticSerreTarget_locallyRankOne C _ _) q

/-- Exact multiplicative Euler cancellation of the TWO native supported rows.
Both actual Q1 groups, including on singular positive-genus V, are retained. -/
theorem nativeCanonicalCartier_card_product :
    Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 0) *
        Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 0) =
      Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 1) *
        Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 1) := by
  let C0 := C.toProjectiveFlatRelativeCurve
  let O := nativeCanonicalUnit C
  let hO := ArithCoh.DRR.Divisor.locallyRankOne_unit C.X
  let S := nativeCanonicalDualLine C hregular hdim x v hx
  let hS := arithmeticSerreTarget_locallyRankOne C _
    (nativeCanonicalIdeal_rankOne C hregular hdim x v hx)
  let A := nativeCanonicalOriginalIndex0 C hregular hdim x v hx
  let B := nativeCanonicalOriginalIndex1 C hregular hdim x v hx
  let tI := Nat.card (verticalCartierTorA C0 hregular hdim x v hx O hO)
  let tO := Nat.card (verticalCartierTorB C0 hregular hdim x v hx O hO)
  let qO0 := Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 0)
  let qO1 := Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 1)
  let qD0 := Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 0)
  let qD1 := Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 1)
  have hOrow : A * tI * qO1 = B * tO * qO0 :=
    verticalCartier_finite_index_identity C0 hregular hdim x v hx O hO
  have hDrow := verticalCartier_finite_index_identity C0 hregular hdim x v hx S hS
  have hindices := nativeCanonicalCartier_indices_swap C hregular hdim x v hx
  have htorsion := nativeCanonicalCartier_torsion_swap C hregular hdim x v hx
  change nativeCanonicalDualIndex0 C hregular hdim x v hx * _ * qD1 =
    nativeCanonicalDualIndex1 C hregular hdim x v hx * _ * qD0 at hDrow
  rw [hindices.1, hindices.2, htorsion.1, htorsion.2] at hDrow
  change B * tO * qD1 = A * tI * qD0 at hDrow
  letI := verticalCartier_coker0_finite C0 hregular hdim x v hx O hO
  have hA : 0 < A := Nat.card_pos
  let I := nativeCanonicalIdeal C x v hx
  let hI := nativeCanonicalIdeal_rankOne C hregular hdim x v hx
  letI := originalArithmeticHqTorsion_finite C0 I hI 1
  let e := actualIsoHR C0 _ I (nativeCanonicalOriginalKernelIso C hregular hdim x v hx) 1
  letI : Finite (verticalCartierTorA C0 hregular hdim x v hx O hO) :=
    Finite.of_equiv _ (actualAmbientTorsionEquiv e).symm.toEquiv
  have htI : 0 < tI := Nat.card_pos
  have hc : (A * tI) * (qO1 * qD1) = (A * tI) * (qO0 * qD0) := by
    calc
      _ = (A * tI * qO1) * qD1 := by ring
      _ = (B * tO * qO0) * qD1 := by rw [hOrow]
      _ = (B * tO * qD1) * qO0 := by ring
      _ = (A * tI * qD0) * qO0 := by rw [hDrow]
      _ = _ := by ring
  have he := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA htI) hc
  change qD0 * qO0 = qD1 * qO1
  rw [Nat.mul_comm qD0 qO0, Nat.mul_comm qD1 qO1]
  exact he.symm

/-- The actual supported canonical quotient has the negative log Euler of
O_V; this is deduced from finite positive cardinalities, not postulated. -/
theorem nativeCanonicalCartier_logEuler_neg :
    Real.log (Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 0) : ℝ) -
        Real.log (Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 1) : ℝ) =
      -(Real.log (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 0) : ℝ) -
        Real.log (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 1) : ℝ)) := by
  have hO (q : ℕ) : (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx q) : ℝ) ≠ 0 := by
    letI := verticalCartier_Q_finite C.toProjectiveFlatRelativeCurve hregular hdim x v hx
      (nativeCanonicalUnit C) (ArithCoh.DRR.Divisor.locallyRankOne_unit C.X) q
    exact_mod_cast (Nat.card_pos.ne' : Nat.card
      (nativeCanonicalOriginalQuotientH C hregular hdim x v hx q) ≠ 0)
  have hD (q : ℕ) : (Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx q) : ℝ) ≠ 0 := by
    letI := verticalCartier_Q_finite C.toProjectiveFlatRelativeCurve hregular hdim x v hx
      (nativeCanonicalDualLine C hregular hdim x v hx)
      (arithmeticSerreTarget_locallyRankOne C _ _) q
    exact_mod_cast (Nat.card_pos.ne' : Nat.card
      (nativeCanonicalDualQuotientH C hregular hdim x v hx q) ≠ 0)
  have h := congrArg (fun n : ℕ => Real.log (n : ℝ))
    (nativeCanonicalCartier_card_product C hregular hdim x v hx)
  simp only [Nat.cast_mul] at h
  rw [Real.log_mul (hD 0) (hO 0), Real.log_mul (hD 1) (hO 1)] at h
  linarith

section GeometricDegree
variable (p : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "vₚ" => (canonicalNativeDegree% actualRRVerticalPlace) (C₀) p hp
local notation "hxₚ" => (canonicalNativeDegree% actualRRVerticalPlace_image) (C₀) p hp
local notation "Vₚ" => (canonicalNativeDegree% actualRRNativeVerticalScheme) (C₀) p hp
local notation "iₚ" => originalVerticalComponentImmersion (C₀) p (vₚ) (hxₚ)
local notation "Sₚ" => nativeCanonicalDualLine C hregular hdim p (vₚ) (hxₚ)
local notation "hSₚ" => arithmeticSerreTarget_locallyRankOne C _
  (nativeCanonicalIdeal_rankOne C hregular hdim p (vₚ) (hxₚ))
local notation "Wₚ" => (Scheme.Modules.pullback (iₚ)).obj (Sₚ)
local notation "hWₚ" => pullback_locallyRankOne (iₚ) (Sₚ) (hSₚ)
local notation "Oₚ" => SheafOfModules.unit (Vₚ).ringCatSheaf
local notation "χW" => originalVerticalComponent_anyLine_eulerDimension (C₀) p (vₚ) (hxₚ) (Wₚ) (hWₚ)
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension (C₀) p (vₚ) (hxₚ)
  (Oₚ) (originalUnit_locallyRankOne _)

/-- Native vertical canonical Euler correction, for the actual restriction
of Serre(I_V)=omegaAdj(V). No smoothness of V is used. -/
theorem nativeCanonicalRestriction_euler : (χW) = -(χO) := by
  have h := nativeCanonicalCartier_logEuler_neg C hregular hdim p (vₚ) (hxₚ)
  change Real.log (Nat.card (verticalCartierQ (C₀) hregular hdim p (vₚ) (hxₚ)
      (Sₚ) (hSₚ) 0) : ℝ) - Real.log (Nat.card (verticalCartierQ (C₀) hregular hdim p (vₚ) (hxₚ)
      (Sₚ) (hSₚ) 1) : ℝ) = _ at h
  rw [verticalCartier_quotient_logEuler,
    verticalCartier_unit_quotient_logEuler (C₀) hregular hdim p hp] at h
  have hn : Real.log (Ideal.absNorm (vₚ).asIdeal : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm (vₚ))).ne'
  have he : (χW : ℝ) = -(χO : ℝ) := by
    apply mul_right_cancel₀ hn
    simpa only [neg_mul] using h
  exact_mod_cast he

/-- Independently geometric native degree of omegaAdj(V)|V, using the existing
finite-zero-scheme definition, is minus twice the actual native unit Euler. -/
theorem nativeCanonicalRestriction_geometricDegree :
    (canonicalNativeDegree% actualRRNativeLineDegree) (C₀) p hp (Wₚ) (hWₚ) =
      -2 * (χO) := by
  have h := (canonicalNativeDegree% actualRRNativeLineDegree_euler) (C₀) p hp (Wₚ) (hWₚ)
  rw [nativeCanonicalRestriction_euler C hregular hdim p hp] at h
  omega

end GeometricDegree
end ArithCoh.Faltings.RiemannRochConstruction
