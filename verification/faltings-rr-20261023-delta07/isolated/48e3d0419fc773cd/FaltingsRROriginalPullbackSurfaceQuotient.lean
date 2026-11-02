import FaltingsRROriginalPullbackStalkKernel

/- The complete existing surface-quotient constructor is checked before the
original primes are substituted. This removes only the standalone concrete
kernel/pullback-witness conversion boundary. The same two immersion kernels,
original quotient maps, and full (possibly nonreduced) meeting stalk remain. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Faltings.Calculus
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN COMPLETE ABSTRACT ORIGINAL SURFACE QUOTIENT"
  err.flush : IO Unit)

/-- The original quotient-by-two-kernels construction, with all point and
pullback witness identifications discharged on abstract schemes. Actual
applications must supply the existing first and second ideal readbacks. -/
def originalClosedImmersionPullback_surfaceQuotientEquivStalk
    {X P Q : Scheme.{0}} (ip : P ⟶ X) (iq : Q ⟶ X)
    [IsClosedImmersion ip] [IsClosedImmersion iq]
    (h : HasPullback ip iq)
    (f : (@pullback Scheme _ P Q X ip iq h : Scheme) ⟶ P)
    (hf : f = @pullback.fst Scheme _ P Q X ip iq h)
    (i : (@pullback Scheme _ P Q X ip iq h : Scheme) ⟶ X)
    (hi : i = f ≫ ip)
    (z : (@pullback Scheme _ P Q X ip iq h : Scheme)) (zq : Q)
    (hq : zq = @pullback.snd Scheme _ P Q X ip iq h z)
    (I J : Ideal (X.presheaf.stalk (i z)))
    (hI : HEq I (RingHom.ker (ip.stalkMap (f z)).hom))
    (e : iq zq = i z)
    (hJ : J = (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    (X.presheaf.stalk (i z) ⧸ (I ⊔ J)) ≃+*
      (@pullback Scheme _ P Q X ip iq h : Scheme).presheaf.stalk z := by
  have hh : h = Scheme.Pullback.instHasPullback ip iq := Subsingleton.elim _ _
  cases hh
  subst f
  subst i
  subst zq
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ABSTRACT QUOTIENT ORIGINAL MAP AND POINT IDENTITIES ELIMINATED"
    err.flush
  have hIeq : I = RingHom.ker (ip.stalkMap (pullback.fst ip iq z)).hom :=
    eq_of_heq hI
  subst I
  have hkernel := originalClosedImmersionPullback_firstStalkKernel ip iq z e
  have hkernelJ : RingHom.ker ((pullback.fst ip iq).stalkMap z).hom =
      J.map (ip.stalkMap (pullback.fst ip iq z)).hom := by
    rw [hJ]
    exact hkernel
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ABSTRACT QUOTIENT ACCEPTED363 AND ORIGINAL SECOND IDEAL READBACK COMPOSED"
    err.flush
  have hsurj : Function.Surjective (ip.stalkMap (pullback.fst ip iq z)).hom :=
    ip.stalkMap_surjective _
  have hsurj' : Function.Surjective ((pullback.fst ip iq).stalkMap z).hom :=
    (pullback.fst ip iq).stalkMap_surjective z
  exact (quotientKerSupEquivQuotientMap
    (ip.stalkMap (pullback.fst ip iq z)).hom hsurj J).trans
      ((Ideal.quotEquivOfEq hkernelJ.symm).trans
        (RingHom.quotientKerEquivOfSurjective hsurj'))

#eval (do
  let err ← IO.getStderr
  err.putStrLn "COMPLETE ABSTRACT ORIGINAL SURFACE QUOTIENT DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalClosedImmersionPullback_surfaceQuotientEquivStalk
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalClosedImmersionPullback_surfaceQuotientEquivStalk
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalClosedImmersionPullback_surfaceQuotientEquivStalk
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
