import FaltingsRRActualDistinctPrimeReadback

/-! The two already-checked aliases are transported on abstract carriers,
before substituting the original scheme/stalk objects. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ABSTRACT DEPENDENT TRANSPORT ALIAS READBACK"
  err.flush : IO Unit)

/-- Equality of an input point and equality of its named value suffice.
The two proofs of the same final point equality are proof-irrelevant. -/
theorem originalDependentTransport_readback
    {A B : Type*} (f : A → B) (F : B → Type*)
    {a a' : A} {b : B} (ha : a = a')
    (e : f a = b) (e' : f a' = b)
    (I : F (f a)) (J : (t : A) → F (f t))
    (hI : I = J a) : (e ▸ I) = (e' ▸ J a') := by
  cases ha
  cases hI
  rfl

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ABSTRACT DEPENDENT TRANSPORT ALIAS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalDependentTransport_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalDependentTransport_readback
