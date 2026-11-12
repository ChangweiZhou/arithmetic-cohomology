import FaltingsLambdaBridgeStep
import FaltingsRRActualFiniteSignedOrderedDownNorm

/-! # λ-metric bridge, step (3) for the negative ordered horizontal insertion

The fold's negative horizontal step `FiniteSignedOrderedDownNorm.actualRROrderedDownNorm` (the
existing `pointDownNorm`, applied recursively in the ordered kernel `iteratedKernel N ss`, with
the suffix Green cores `actualRRDistinctSuffixPointCore`) is shown to produce, through GAGA, the
Theorem-1 system:

* `listDownDiv E ss` — the analytic divisor `E − Σ_{x ∈ ss} x`, built in the same order as the
  ordered kernel (`listDownDiv_eq : listDownDiv E ss = E − pointsDivisor ss`);
* **`actualRROrderedDownNorm_scalar_eq_system`**: if the GAGA scalar of the input norm `η` on
  `λ(N)` is the system value `ν E`, then the GAGA scalar of the fold's output on
  `λ(iteratedKernel N ss)` is `ν (E − Σ ss)`, for any Theorem-1 system `ν`.

Inputs: a GAGA comparison `G ps` at every suffix (`GagaAt`, items 1, 2), the step data of each
point sequence (`PointGagaStep`, item 3) and the fibre matching for the fold's suffix Green core
(item 4). Items 3, 4 are hypotheses here (not consequences of the existence of item 1, 2). -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge

namespace ArithCoh.Theta.LambdaLine

/-- `E − Σ_{x ∈ ss} x`, removing the points in the order of `iteratedKernel` (last point first). -/
def listDownDiv {X : Type*} (E : X →₀ ℤ) : List X → (X →₀ ℤ)
  | [] => E
  | p :: ps => subPt (listDownDiv E ps) p

theorem listDownDiv_eq {X : Type*} (E : X →₀ ℤ) (ss : List X) :
    listDownDiv E ss = E - pointsDivisor ss := by
  induction ss with
  | nil => simp [listDownDiv]
  | cons p ps ih =>
    rw [listDownDiv, ih, pointsDivisor_cons, subPt, sub_add_eq_sub_sub, sub_right_comm]

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))
local instance : EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives (TopCat.of (Spec (CommRingCat.of ℂ)))

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  (d : InsertionData (ComplexRationalPoint C σ) AL AΩ)
  (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  (cN : ∀ q : ComplexRationalPoint C σ,
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
  (E : ComplexRationalPoint C σ →₀ ℤ)

/-- GAGA comparisons along the ordered kernel: at the suffix `ps`, for the line
`iteratedKernel N ps` and the analytic divisor `E − Σ ps`. -/
abbrev OrderedGaga :=
  ∀ ps : List (ComplexRationalPoint C σ),
    d.GagaAt (listDownDiv E ps)
      (pointH C σ (iteratedKernel (complexFibreMap C σ) N ps) 0)
      (pointH C σ (iteratedKernel (complexFibreMap C σ) N ps) 1)

/-- **Step (3) for the negative ordered horizontal insertion.** Through GAGA (with step data and
fibre matching at every step), the fold's ordered downward norm on `λ(N(−Σ ss))` has scalar
`ν (E − Σ ss)` whenever the input norm on `λ(N)` has scalar `ν E`, for every Theorem-1 system `ν`. -/
theorem actualRROrderedDownNorm_scalar_eq_system {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : d.IsSystem νs) (G : OrderedGaga C σ d N E)
    (S : ∀ (p : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)),
      InsertionData.PointGagaStep (listDownDiv E ps) p
        (iteratedKernel (complexFibreMap C σ) N ps)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps) (G ps) (G (p :: ps)))
    (h4 : ∀ (p : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)) (hp : p ∉ ps),
      coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A
          hConnected N cN ps p hp)
        (pointQuotientDetFibreEquiv C σ p (iteratedKernel (complexFibreMap C σ) N ps)
          (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps)
          ((topExteriorTransport (S p ps).eQ).symm (detVector oneBasis))) =
        d.κ (listDownDiv E ps) p)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ N)
    (h0 : (G []).scalar η.val = νs E) :
    ∀ (ss : List (ComplexRationalPoint C σ)) (hs : ss.Nodup),
      (G ss).scalar (FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A
        hConnected N hN cN η ss hs).val = νs (listDownDiv E ss)
  | [], _ => h0
  | p :: ps, hs => by
    let M := iteratedKernel (complexFibreMap C σ) N ps
    let hM := iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps
    letI : FiniteDimensional ℂ (pointH C σ M 0) :=
      complexFibre_line_cohomology_finite C σ M hM 0
    letI : FiniteDimensional ℂ (pointH C σ M 1) :=
      complexFibre_line_cohomology_finite C σ M hM 1
    have ih := actualRROrderedDownNorm_scalar_eq_system hνs G S h4 η h0 ps
      (List.nodup_cons.mp hs).2
    exact InsertionData.pointDownNorm_scalar_eq_system (listDownDiv E ps) p M hM hνs
      (G ps) (G (p :: ps)) (S p ps) _ _
      (FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A
        hConnected N hN cN η ps (List.nodup_cons.mp hs).2).property.1
      (fun z v => coreNorm_smul _ z v)
      (fun v hv => ActualDoubleDownNorm.coreNorm_pos _ v hv)
      (h4 p ps (List.nodup_cons.mp hs).1) ih

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Theta.LambdaLine.listDownDiv_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRROrderedDownNorm_scalar_eq_system
