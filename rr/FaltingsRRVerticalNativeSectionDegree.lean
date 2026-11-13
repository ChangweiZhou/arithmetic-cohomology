import FaltingsRRVerticalNativeDegreeTensor

/-! The fixed independent native degree is evaluated
on the actual finite zero scheme of ANY original nonzero section. The section
zero scheme, local frames and cancellation are constructed by the existing
native producer. This is not a degree definition by Euler characteristic. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped Classical
local macro "nativeSectionDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "V" => (nativeSectionDegree% actualRRNativeVerticalScheme) C p hp
local notation "v" => (nativeSectionDegree% actualRRVerticalPlace) C p hp
local notation "hx" => (nativeSectionDegree% actualRRVerticalPlace_image) C p hp

/-- The zero scheme is the SAME finiteFrameSectionZeroScheme produced by the
original nonzero-section theorem, and its degree is coordinate dimension. -/
theorem actualRRNativeLineDegree_sectionZero
    (L : (V).Modules) (hL : LocallyRankOne L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    let hz := originalVerticalComponent_section_exists_finiteRegularZeroScheme C p v hx L hL s hs
    let U := Classical.choose hz
    let A := Classical.choose (Classical.choose_spec hz)
    let Z := finiteFrameSectionZeroScheme L U A s
    let a := finiteFrameSectionZeroImmersion L U A s
    let f := originalVerticalComponentToResidueField C p v hx
    letI : IsClosedImmersion a := finiteFrameSectionZeroImmersion_isClosed L U A s
    letI : IsFinite (a ≫ f) := (Classical.choose_spec (Classical.choose_spec hz)).1
    letI : IsAffine Z := isAffine_of_isAffineHom (a ≫ f)
    (nativeSectionDegree% actualRRNativeLineDegree) C p hp L hL =
      (originalVerticalComponent_affineCycle_degree C p v hx Z a : ℤ) := by
  let hz := originalVerticalComponent_section_exists_finiteRegularZeroScheme C p v hx L hL s hs
  let U := Classical.choose hz
  let A := Classical.choose (Classical.choose_spec hz)
  let Z := finiteFrameSectionZeroScheme L U A s
  let a := finiteFrameSectionZeroImmersion L U A s
  let f := originalVerticalComponentToResidueField C p v hx
  letI : IsClosedImmersion a := finiteFrameSectionZeroImmersion_isClosed L U A s
  letI : IsFinite (a ≫ f) := (Classical.choose_spec (Classical.choose_spec hz)).1
  letI : IsAffine Z := isAffine_of_isAffineHom (a ≫ f)
  letI : IsIntegral V := originalVerticalComponent_isIntegral C p v hx
  letI : (V).IsSeparated := originalVerticalComponent_isSeparated C p v hx
  have hI := nativeZeroIdeal_locallyRankOne L U A s hL hs
  let e := (nativeSectionDegree% actualRRNativePositiveSectionKernelIso) C p hp L hL U A s hs
  have he := (nativeSectionDegree% actualRRNativeEuler_iso) C p hp (twistDown a L)
    (SheafOfModules.unit (V).ringCatSheaf) (locallyRankOne_twistDown a L hI hL)
    (originalUnit_locallyRankOne V) e
  have hzEuler := originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    C p v hx Z a hI L hL
  have hdegree := (nativeSectionDegree% actualRRNativeLineDegree_euler) C p hp L hL
  change (nativeSectionDegree% actualRRNativeLineDegree) C p hp L hL =
    (originalVerticalComponent_affineCycle_degree C p v hx Z a : ℤ)
  omega

end ArithCoh.Faltings.RiemannRochConstruction
