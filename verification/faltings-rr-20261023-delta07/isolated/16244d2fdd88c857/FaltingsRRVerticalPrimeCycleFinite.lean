import FaltingsRRActualNativeCycleAffine

/-! Expose the existing original native-cycle
proper-plus-quasi-finite proof's finite-morphism conclusion, instead of only
its final affine conclusion. No reducedness or Cartesian kernel claim. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "nativeCycle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeCycleAffine
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalPrimeCycleFinite.actualRRNativeVerticalPrimeCycle_isFinite"
  err.flush


theorem actualRRNativeVerticalPrimeCycle_isFinite
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : (nativeCycle% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (q : (nativeCycle% actualRRPrime) C) (hpq : p ≠ q) :
    IsFinite (((nativeCycle% actualRRNativeVerticalPrimeCycleInclusion) C p hp q) ≫
      originalVerticalComponentToResidueField C p
        ((nativeCycle% actualRRVerticalPlace) C p hp) ((nativeCycle% actualRRVerticalPlace_image) C p hp)) := by
  let Z := (nativeCycle% actualRRNativeVerticalPrimeCycle) C p hp q
  let a := (nativeCycle% actualRRNativeVerticalPrimeCycleInclusion) C p hp q
  let f := originalVerticalComponentToResidueField C p
    ((nativeCycle% actualRRVerticalPlace) C p hp) ((nativeCycle% actualRRVerticalPlace_image) C p hp)
  let g := a ≫ f
  letI : IsClosedImmersion a := (nativeCycle% actualRRNativeVerticalPrimeCycle_isClosedImmersion) C p hp q
  letI : IsProper f := originalVerticalComponentToResidueField_isProper C p
    ((nativeCycle% actualRRVerticalPlace) C p hp) ((nativeCycle% actualRRVerticalPlace_image) C p hp)
  letI : IsProper g := inferInstance
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian g
  have hzero : topologicalKrullDim Z ≤ 0 :=
    (IsHomeomorph.topologicalKrullDim_eq _
      ((nativeCycle% actualRRNativeVerticalPrimeCycleIso) C p hp q).hom.homeomorph.isHomeomorph).trans_le
        ((nativeCycle% actualRRDistinctPrimeMeeting_zeroDim) C hdim p q hpq)
  letI : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero hzero
  letI : LocallyQuasiFinite g :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr (by
      intro b
      rw [isDiscrete_iff_discreteTopology]
      infer_instance)
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRNativeVerticalPrimeCycle_isFinite
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRNativeVerticalPrimeCycle_isFinite
