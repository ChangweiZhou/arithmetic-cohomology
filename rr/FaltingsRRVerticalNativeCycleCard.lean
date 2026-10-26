import FaltingsRRActualDistinctPrimeMeeting
import FaltingsRRVerticalPrimeCycleFinite
import FaltingsRRVerticalNativeSectionDegree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineLogEuler

/-! The independently defined degree of the
literal native distinct-prime meeting cycle is converted to the logarithm
of its SAME full coordinate ring. No reduction/nilpotent deletion, residue
replacement, or Euler definition of degree occurs. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open scoped Classical
local macro "verticalCycleCard%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeCycleAffine
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalCycleMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (verticalCycleCard% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (q : (verticalCycleCard% actualRRPrime) C) (hpq : p ≠ q)
local notation "Z" => (verticalCycleCard% actualRRNativeVerticalPrimeCycle) C p hp q
local notation "a" => (verticalCycleCard% actualRRNativeVerticalPrimeCycleInclusion) C p hp q
local notation "W" => (verticalCycleMeeting% actualRRPrimeMeeting) C p q
local notation "v" => (verticalCycleCard% actualRRVerticalPlace) C p hp
local notation "hx" => (verticalCycleCard% actualRRVerticalPlace_image) C p hp

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalNativeCycleCard.:"
  err.flush

local instance : IsClosedImmersion a :=
  (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isClosedImmersion) C p hp q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalNativeCycleCard.:"
  err.flush

local instance : IsAffine Z :=
  (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalNativeCycleCard.actualRRVerticalMeeting_isAffine"
  err.flush

include hdim hp hpq in
/-- Affineness and finite full coordinate ring on the same p×q carrier. -/
theorem actualRRVerticalMeeting_isAffine : IsAffine W := by
  letI : IsAffine Z :=
    (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
  let e : Z ≅ W := (verticalCycleCard% actualRRNativeVerticalPrimeCycleIso) C p hp q
  exact isAffine_of_isAffineHom e.inv


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalNativeCycleCard.actualRRVerticalMeeting_sectionsFinite"
  err.flush

include hdim hp hpq in
theorem actualRRVerticalMeeting_sectionsFinite : Finite Γ(W,⊤) := by
  letI : IsAffine Z :=
    (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
  letI : Finite Γ(Z,⊤) :=
    originalVerticalComponent_affineClosedCycle_sectionsFinite C p v hx Z a
  let e : Z ≅ W := (verticalCycleCard% actualRRNativeVerticalPrimeCycleIso) C p hp q
  let eΓ : Γ(W,⊤) ≃+* Γ(Z,⊤) :=
    (Scheme.Γ.mapIso e.op).commRingCatIsoToRingEquiv
  exact Finite.of_equiv Γ(Z,⊤) eΓ.symm.toEquiv


#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalNativeCycleCard.actualRRNativeVerticalCycle_degree_log_card"
  err.flush

include hdim hp hpq in
/-- Independent finite-k coordinate dimension, times log|k|, is the actual
log cardinality of the original scheme-theoretic meeting coordinate ring. -/
theorem actualRRNativeVerticalCycle_degree_log_card :
    letI : IsAffine Z :=
      (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
    (originalVerticalComponent_affineCycle_degree C p v hx Z a : ℝ) *
      Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ) = Real.log (Nat.card Γ(W,⊤) : ℝ) := by
  letI : IsAffine Z :=
    (verticalCycleCard% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  let g := a ≫ originalVerticalComponentToResidueField C p v hx
  letI : Algebra k Γ(Z,⊤) := (baseHom g).toAlgebra
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Finite Γ(Z,⊤) :=
    originalVerticalComponent_affineClosedCycle_sectionsFinite C p v hx Z a
  letI : Module.Finite k Γ(Z,⊤) := Module.Finite.of_finite
  have hcard : Nat.card Γ(Z,⊤) = Nat.card k ^ Module.finrank k Γ(Z,⊤) :=
    Module.natCard_eq_pow_finrank
  have hn : Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) = Nat.card k := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (originalFinitePrime_schemeResidueCard v).symm
  let e : Z ≅ W := (verticalCycleCard% actualRRNativeVerticalPrimeCycleIso) C p hp q
  let eΓ : Γ(W,⊤) ≃+* Γ(Z,⊤) :=
    (Scheme.Γ.mapIso e.op).commRingCatIsoToRingEquiv
  rw [Nat.card_congr eΓ.toEquiv, hcard, hn]
  change (Module.finrank k Γ(Z,⊤) : ℝ) * Real.log (Nat.card k : ℝ) = _
  rw [Nat.cast_pow, Real.log_pow]
end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits for exact proof-variable binders. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalMeeting_isAffine
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalMeeting_isAffine
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalMeeting_sectionsFinite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalMeeting_sectionsFinite
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativeVerticalCycle_degree_log_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativeVerticalCycle_degree_log_card
