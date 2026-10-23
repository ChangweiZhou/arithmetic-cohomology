import FaltingsRROriginalPullbackSurfaceQuotient

/-! The complete accepted quotient constructor with an explicit source
Scheme parameter. Named source abbreviations are eliminated only abstractly,
not inside the actual second-ideal readback's dependent carrier. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN COMPLETE QUOTIENT WITH ABSTRACT NAMED SOURCE SCHEME"
  err.flush : IO Unit)

/-- Exact accepted476 quotient, retaining literal Z in its input and output.
The source identity and first projection are discharged before applying476. -/
def originalNamedClosedImmersionPullback_surfaceQuotientEquivStalk
    {X P Q Z : Scheme.{0}} (ip : P ⟶ X) (iq : Q ⟶ X)
    [IsClosedImmersion ip] [IsClosedImmersion iq]
    (h : HasPullback ip iq)
    (hZ : Z = (@pullback Scheme _ P Q X ip iq h : Scheme))
    (f : Z ⟶ P)
    (hf : HEq f (@pullback.fst Scheme _ P Q X ip iq h))
    (i : Z ⟶ X) (hi : i = f ≫ ip)
    (z : Z) (zq : Q)
    (hq : zq = @pullback.snd Scheme _ P Q X ip iq h
      (Eq.rec (motive := fun (W : Scheme.{0}) _ => ↥W) z hZ))
    (I J : Ideal (X.presheaf.stalk (i z)))
    (hI : HEq I (RingHom.ker (ip.stalkMap (f z)).hom))
    (e : iq zq = i z)
    (hJ : J = (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    (X.presheaf.stalk (i z) ⧸ (I ⊔ J)) ≃+* Z.presheaf.stalk z := by
  subst Z
  have hf' : f = @pullback.fst Scheme _ P Q X ip iq h := eq_of_heq hf
  exact originalClosedImmersionPullback_surfaceQuotientEquivStalk
    ip iq h f hf' i hi z zq hq I J hI e hJ

#eval (do
  let err ← IO.getStderr
  err.putStrLn "COMPLETE ABSTRACT NAMED SOURCE QUOTIENT DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalNamedClosedImmersionPullback_surfaceQuotientEquivStalk
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalNamedClosedImmersionPullback_surfaceQuotientEquivStalk
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalNamedClosedImmersionPullback_surfaceQuotientEquivStalk
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
