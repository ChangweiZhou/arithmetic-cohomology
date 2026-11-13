import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import FaltingsRRVerticalNativeTwoRowIndices
import FaltingsRRVerticalCartierEulerReadback
import Mathlib.NumberTheory.NumberField.FinitePlaces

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
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalOriginalQuotientH"
  err.flush


abbrev nativeCanonicalOriginalQuotientH (q : ℕ) :=
  verticalCartierQ C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalUnit C) (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X) q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalDualQuotientH"
  err.flush

abbrev nativeCanonicalDualQuotientH (q : ℕ) :=
  verticalCartierQ C.toProjectiveFlatRelativeCurve hregular hdim x v hx
    (nativeCanonicalDualLine C hregular hdim x v hx)
    (arithmeticSerreTarget_locallyRankOne C _ _) q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalCanonicalCorrection.nativeCanonicalCartier_card_product"
  err.flush


/-- Exact multiplicative Euler cancellation of the TWO native supported rows.
Both actual Q1 groups, including on singular positive-genus V, are retained. -/
theorem nativeCanonicalCartier_card_product :
    Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 0) *
        Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 0) =
      Nat.card (nativeCanonicalDualQuotientH C hregular hdim x v hx 1) *
        Nat.card (nativeCanonicalOriginalQuotientH C hregular hdim x v hx 1) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT PROOF ENTERED"
    err.flush
  let C0 := C.toProjectiveFlatRelativeCurve
  let O := nativeCanonicalUnit C
  let hO := ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X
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
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT ALIASES COMPLETE"
    err.flush
  have hOrow : A * tI * qO1 = B * tO * qO0 :=
    verticalCartier_finite_index_identity C0 hregular hdim x v hx O hO
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT ORIGINAL ROW COMPLETE"
    err.flush
  have hDrow := verticalCartier_finite_index_identity C0 hregular hdim x v hx S hS
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT DUAL ROW COMPLETE"
    err.flush
  have hindices := nativeCanonicalCartier_indices_swap C hregular hdim x v hx
  have htorsion := nativeCanonicalCartier_torsion_swap C hregular hdim x v hx
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT SWAP PRODUCERS COMPLETE"
    err.flush
  change nativeCanonicalDualIndex0 C hregular hdim x v hx * _ * qD1 =
    nativeCanonicalDualIndex1 C hregular hdim x v hx * _ * qD0 at hDrow
  rw [hindices.1, hindices.2, htorsion.1, htorsion.2] at hDrow
  change B * tO * qD1 = A * tI * qD0 at hDrow
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT DUAL ROW NORMALIZED"
    err.flush
  letI := verticalCartier_coker0_finite C0 hregular hdim x v hx O hO
  have hA : 0 < A := Nat.card_pos
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT INDEX POSITIVITY COMPLETE"
    err.flush
  let I := nativeCanonicalIdeal C x v hx
  let hI := nativeCanonicalIdeal_rankOne C hregular hdim x v hx
  letI := originalArithmeticHqTorsion_finite C0 I hI 1
  let e := actualIsoHR C0 _ I (nativeCanonicalOriginalKernelIso C hregular hdim x v hx) 1
  letI : Finite (verticalCartierTorA C0 hregular hdim x v hx O hO) :=
    Finite.of_equiv _ (actualAmbientTorsionEquiv e).symm.toEquiv
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT TORSION FINITE COMPLETE"
    err.flush
  have htI : 0 < tI := Nat.card_pos
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT TORSION POSITIVITY COMPLETE"
    err.flush
  have hc : (A * tI) * (qO1 * qD1) = (A * tI) * (qO0 * qD0) := by
    calc
      _ = (A * tI * qO1) * qD1 := by ring
      _ = (B * tO * qO0) * qD1 := by rw [hOrow]
      _ = (B * tO * qD1) * qO0 := by ring
      _ = (A * tI * qD0) * qO0 := by rw [hDrow]
      _ = _ := by ring
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "CARD PRODUCT ALGEBRA COMPLETE"
    err.flush
  have he := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA htI) hc
  change qD0 * qO0 = qD1 * qO1
  simpa only [Nat.mul_comm] using he.symm


end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_card_product
#print axioms ArithCoh.Faltings.RiemannRochConstruction.nativeCanonicalCartier_card_product
