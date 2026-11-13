import FaltingsRRVerticalCanonicalCardProduct

/- The actual native canonical correction follows
from the TWO original Cartier six-term identities, the actual ambient S3B
naturality square, ordinary O_K-dual image-index equality, and full H1 torsion
cardinality. Neither a supported-duality premise nor a canonical-degree value
is supplied. The final degree is the independently defined finite-zero-scheme
geometric degree, read back through the existing native curve Euler theorem. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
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

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalCartier_logEuler_neg"
  err.flush


/-- The actual supported canonical quotient has the negative log Euler of
O_V; this is deduced from finite positive cardinalities, not postulated. -/
theorem nativeCanonicalCartier_logEuler_neg :
    Real.log (Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 0) : ℝ) -
        Real.log (Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 1) : ℝ) =
      -(Real.log (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 0) : ℝ) -
        Real.log (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 1) : ℝ)) := by
  have hO (q : ℕ) : (Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx q) : ℝ) ≠ 0 := by
    letI := verticalCartier_Q_finite C.toProjectiveFlatRelativeCurve hregular hdim x v hx
      (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X) q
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
local notation "vₚ" => (canonicalNativeDegree% actualRRVerticalPlace) (C.toProjectiveFlatRelativeCurve) p hp
local notation "hxₚ" => (canonicalNativeDegree% actualRRVerticalPlace_image) (C.toProjectiveFlatRelativeCurve) p hp
local notation "Vₚ" => (canonicalNativeDegree% actualRRNativeVerticalScheme) (C.toProjectiveFlatRelativeCurve) p hp
local notation "iₚ" => originalVerticalComponentImmersion (C.toProjectiveFlatRelativeCurve) p (vₚ) (hxₚ)
local notation "Sₚ" => nativeCanonicalDualLine C hregular hdim p (vₚ) (hxₚ)
local notation "hSₚ" => arithmeticSerreTarget_locallyRankOne C _
  (nativeCanonicalIdeal_rankOne C hregular hdim p (vₚ) (hxₚ))
local notation "Wₚ" => CategoryTheory.Functor.obj (Scheme.Modules.pullback (iₚ)) (Sₚ)
local notation "hWₚ" => pullback_locallyRankOne (iₚ) (Sₚ) (hSₚ)
local notation "Oₚ" => SheafOfModules.unit (Scheme.ringCatSheaf
  (originalVerticalComponentScheme C.toProjectiveFlatRelativeCurve p (vₚ) (hxₚ)))
local notation "χW" => originalVerticalComponent_anyLine_eulerDimension (C.toProjectiveFlatRelativeCurve) p (vₚ) (hxₚ) (Wₚ) (hWₚ)
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension (C.toProjectiveFlatRelativeCurve) p (vₚ) (hxₚ)
  (Oₚ) (originalUnit_locallyRankOne _)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalRestriction_euler"
  err.flush


/-- Native vertical canonical Euler correction, for the actual restriction
of Serre(I_V)=omegaAdj(V). No smoothness of V is used. -/
theorem nativeCanonicalRestriction_euler : (χW) = -(χO) := by
  have h := nativeCanonicalCartier_logEuler_neg C hregular hdim p (vₚ) (hxₚ)
  change Real.log (Nat.card (verticalCartierQ (C.toProjectiveFlatRelativeCurve) hregular hdim p (vₚ) (hxₚ)
      (Sₚ) (hSₚ) 0) : ℝ) - Real.log (Nat.card (verticalCartierQ (C.toProjectiveFlatRelativeCurve) hregular hdim p (vₚ) (hxₚ)
      (Sₚ) (hSₚ) 1) : ℝ) = _ at h
  rw [verticalCartier_quotient_logEuler,
    verticalCartier_unit_quotient_logEuler (C.toProjectiveFlatRelativeCurve) hregular hdim p hp] at h
  have hn : Real.log (Ideal.absNorm (vₚ).asIdeal : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm (vₚ))).ne'
  have he : (χW : ℝ) = -(χO : ℝ) := by
    apply mul_right_cancel₀ hn
    simpa only [neg_mul] using h
  exact_mod_cast he

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalRestriction_geometricDegree"
  err.flush


/-- Independently geometric native degree of omegaAdj(V)|V, using the existing
finite-zero-scheme definition, is minus twice the actual native unit Euler. -/
theorem nativeCanonicalRestriction_geometricDegree :
    (canonicalNativeDegree% actualRRNativeLineDegree) (C.toProjectiveFlatRelativeCurve) p hp (Wₚ) (hWₚ) =
      -2 * (χO) := by
  have h := (canonicalNativeDegree% actualRRNativeLineDegree_euler) (C.toProjectiveFlatRelativeCurve) p hp (Wₚ) (hWₚ)
  change (χW) - (χO) =
    (canonicalNativeDegree% actualRRNativeLineDegree) (C.toProjectiveFlatRelativeCurve) p hp (Wₚ) (hWₚ) at h
  rw [nativeCanonicalRestriction_euler C hregular hdim p hp] at h
  calc
    (canonicalNativeDegree% actualRRNativeLineDegree) (C.toProjectiveFlatRelativeCurve) p hp (Wₚ) (hWₚ) =
        -(χO) - (χO) := h.symm
    _ = -2 * (χO) := by ring

end GeometricDegree
end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits.  -/
#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_logEuler_neg
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_logEuler_neg
#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalRestriction_euler
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalRestriction_euler
#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalRestriction_geometricDegree
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalRestriction_geometricDegree
