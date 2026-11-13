import FaltingsLambdaBridgeStep
import FaltingsRRActualFiniteSignedOrderedDownNorm
import FaltingsRRActualFiniteSignedOrderedUpNorm

/-! # λ-metric bridge, step (3) for the ordered horizontal insertions (both signs)

The fold's horizontal steps insert the complex points of a horizontal prime one at a time:
`FiniteSignedOrderedDownNorm.actualRROrderedDownNorm` (negative coefficient: the existing
`pointDownNorm`, recursively in the ordered kernel `iteratedKernel N ss`) and
`FiniteSignedOrderedUpNorm.actualRROrderedUpNorm` (positive coefficient: the existing `pointUpNorm`
along the dependent `Fin.induction` of RequestProject/Faltings/OriginalPrimeOrderedNormFamily.lean,
with its equality casts), both with the suffix Green cores `actualRRDistinctSuffixPointCore`. Through
GAGA both produce the Theorem-1 system:

* `listDownDiv E ss` — the analytic divisor `E − Σ_{x ∈ ss} x`, built in the order of the ordered
  kernel (`listDownDiv_eq : listDownDiv E ss = E − pointsDivisor ss`);
* **`actualRROrderedDownNorm_scalar_eq_system`**: if the GAGA scalar of the input norm `η` on
  `λ(N)` is `ν E`, the GAGA scalar of the fold's output on `λ(iteratedKernel N ss)` is
  `ν (E − Σ ss)`, for every Theorem-1 system `ν`;
* `OrderedGaga.scalar_eqMp`, `OrderedGaga.scalar_eqMp_packet`: the fold's `Eq.mp` casts preserve
  the GAGA scalar;
* **`actualRRListUpNorm_scalar_eq_system`**: every stage `j` of the upward `Fin.induction` has
  scalar `ν (E − Σ ss.drop j)` if the input has scalar `ν (E − Σ ss)` (uses the existing
  `actualRRFinInduction_property` and `actualRRListFinSuccessor_val`);
* **`actualRROrderedUpNorm_scalar_eq_system`**: the fold's output on `λ(N)` has scalar `ν E`
  whenever its input on `λ(N(−Σ_p))` has scalar `ν (E − Σ_p)`.

Inputs (the same families serve both directions): a GAGA comparison `G ps` at every suffix
(`GagaAt`, items 1, 2), the step data of each point sequence (`PointGagaStep`, item 3) and the fibre
matching for the fold's suffix Green core (item 4). Items 3, 4 are hypotheses here (they are not
consequences of the existence of items 1, 2).

Engineering note: the upward theorem is stated for lists of `FamilySection (complexFibreMap C σ)`
(the fold's own element type); stating it for `ComplexRationalPoint` lists makes the `Fin` bounds
`List.length` at two different (defeq) element types, and the resulting unification unfolds the
Ext group structures (it does not finish within 200k heartbeats). The two upward theorems carry
`maxHeartbeats 4000000`. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.FiniteHermitian ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge

local macro "orderedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "orderedIso%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Theta.LambdaLine

/-- The type of a term (used to state properties of the fold's dependent recursion with the
fold's own elaborated carrier types). -/
abbrev bridgeTypeOf {α : Sort _} (_ : α) : Sort _ := α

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
variable [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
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

include hSmooth in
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
    have key := InsertionData.pointDownNorm_scalar_eq_system (listDownDiv E ps) p M hM hνs
      (G ps) (G (p :: ps)) (S p ps) _ _
      (FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A
        hConnected N hN cN η ps (List.nodup_cons.mp hs).2).property.1
      (fun z v => coreNorm_smul _ z v)
      (fun v hv => ActualDoubleDownNorm.coreNorm_pos _ v hv)
      (h4 p ps (List.nodup_cons.mp hs).1) ih
    have hval : (FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A
        hConnected N hN cN η (p :: ps) hs).val = pointDownNorm C σ p M hM
        (FiniteSignedOrderedDownNorm.actualRROrderedDownNorm C σ hSmooth P A
          hConnected N hN cN η ps (List.nodup_cons.mp hs).2).val
        (coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth P A
          hConnected N cN ps p (List.nodup_cons.mp hs).1)) := by
      dsimp only
    rw [hval]
    exact key

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- **The fold's equality casts preserve the GAGA scalar** (homogeneous norms). -/
theorem OrderedGaga.scalar_eqMp (G : OrderedGaga C σ d N E)
    {l l' : List (ComplexRationalPoint C σ)} (h : l = l')
    (η : {ν : pointLambda C σ (iteratedKernel (complexFibreMap C σ) N l) → ℝ //
      ∀ (c : ℂ) x, ν (c • x) = ‖c‖ * ν x}) :
    (G l').scalar (Eq.mp (congrArg
      (fun M : (complexFibre C σ).Modules =>
        {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) y, ν (c • y) = ‖c‖ * ν y})
      (congrArg (iteratedKernel (complexFibreMap C σ) N) h)) η).val = (G l).scalar η.val := by
  subst h
  rfl

omit [SmoothOfRelativeDimension 1 (complexFibreMap C σ)] in
/-- **The fold's equality casts preserve the GAGA scalar** (norm packets). -/
theorem OrderedGaga.scalar_eqMp_packet (G : OrderedGaga C σ d N E)
    {l : List (ComplexRationalPoint C σ)} (h : l = [])
    (h' : iteratedKernel (complexFibreMap C σ) N l = N)
    (η : FiniteSignedNormCore.actualRRNormPacket C σ (iteratedKernel (complexFibreMap C σ) N l)) :
    (G []).scalar (Eq.mp (congrArg (FiniteSignedNormCore.actualRRNormPacket C σ) h') η).val =
      (G l).scalar η.val := by
  subst h
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
include hSmooth in
/-- **Step (3) along the `Fin.induction` of the positive ordered insertion** (abstract list). Every
stage `j` of the fold's upward recursion has GAGA scalar `ν (E − Σ ss.drop j)`. -/
theorem actualRRListUpNorm_scalar_eq_system {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : d.IsSystem νs) (G : OrderedGaga C σ d N E)
    (S : ∀ (p : ComplexRationalPoint C σ) (ps : List (ComplexRationalPoint C σ)),
      InsertionData.PointGagaStep (listDownDiv E ps) p
        (iteratedKernel (complexFibreMap C σ) N ps)
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ps) (G ps) (G (p :: ps)))
    (ss : List (FamilySection (complexFibreMap C σ)))
    (κ : ∀ i : Fin ss.length,
      GeometricComplexPointFibre
        ((orderedNorm% primeHorizontalListSuffixLine) C σ N ss (i.val + 1))
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i).val → ℝ)
    (hκ : ∀ i (z : ℂ) v, κ i (z • v) = ‖z‖ * κ i v)
    (h4 : ∀ i : Fin ss.length,
      κ i (pointQuotientDetFibreEquiv C σ ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i)
          (iteratedKernel (complexFibreMap C σ) N (ss.drop (i.val + 1)))
          (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (ss.drop (i.val + 1)))
          ((topExteriorTransport (S ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) (ss.drop (i.val + 1))).eQ).symm
            (detVector oneBasis))) =
        d.κ (listDownDiv E (ss.drop (i.val + 1))) ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i))
    (ν : pointLambda C σ (iteratedKernel (complexFibreMap C σ) N ss) → ℝ)
    (hν : ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a)
    (h0 : (G ss).scalar ν = νs (listDownDiv E ss)) :
    ∀ j : Fin (ss.length + 1),
      (G (ss.drop j.val)).scalar
        ((orderedNorm% primeHorizontalListUpNorm) C σ hSmooth N hN ss ν hν κ j).val =
        νs (listDownDiv E (ss.drop j.val)) := by
  have hz : (G (ss.drop (0 : Fin (ss.length + 1)).val)).scalar
      ((orderedNorm% primeHorizontalListInitialNorm) C σ N ss ν hν).val =
      νs (listDownDiv E (ss.drop (0 : Fin (ss.length + 1)).val)) := h0
  have hs : ∀ (i : Fin ss.length)
      (ξ : bridgeTypeOf
        ((orderedNorm% primeHorizontalListUpNorm) C σ hSmooth N hN ss ν hν κ i.castSucc)),
      (G (ss.drop i.castSucc.val)).scalar ξ.val =
        νs (listDownDiv E (ss.drop i.castSucc.val)) →
      (G (ss.drop i.succ.val)).scalar
        ((orderedNorm% primeHorizontalListFinSuccessor) C σ hSmooth N hN ss κ i ξ).val =
        νs (listDownDiv E (ss.drop i.succ.val)) := by
    intro i ξ hi
    have hdrop : (ss.drop i.val : List (ComplexRationalPoint C σ)) =
        ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) ::
          (ss.drop (i.val + 1) : List (ComplexRationalPoint C σ)) :=
      List.drop_eq_getElem_cons i.isLt
    letI : FiniteDimensional ℂ
        (pointH C σ (iteratedKernel (complexFibreMap C σ) N (ss.drop (i.val + 1))) 0) :=
      complexFibre_line_cohomology_finite C σ _
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (ss.drop (i.val + 1))) 0
    letI : FiniteDimensional ℂ
        (pointH C σ (iteratedKernel (complexFibreMap C σ) N (ss.drop (i.val + 1))) 1) :=
      complexFibre_line_cohomology_finite C σ _
        (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (ss.drop (i.val + 1))) 1
    have hlow : (G (((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) :: ss.drop (i.val + 1))).scalar
        ((orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ).val =
        νs (listDownDiv E (((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) :: ss.drop (i.val + 1))) := by
      have hc := OrderedGaga.scalar_eqMp C σ d N E G hdrop ξ
      refine hc.trans (hi.trans ?_)
      exact congrArg (fun l => νs (listDownDiv E l)) hdrop
    have key := InsertionData.pointUpNorm_scalar_eq_system
      (listDownDiv E (ss.drop (i.val + 1))) ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i)
      (iteratedKernel (complexFibreMap C σ) N (ss.drop (i.val + 1)))
      (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN (ss.drop (i.val + 1))) hνs
      (G (ss.drop (i.val + 1))) (G (((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) :: ss.drop (i.val + 1)))
      (S ((orderedNorm% primeHorizontalListSuffixPoint) C σ ss i) (ss.drop (i.val + 1)))
      ((orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ).val (κ i)
      ((orderedNorm% primeHorizontalListInputNorm) C σ N ss i ξ).property (hκ i) (h4 i) hlow
    have hval := FiniteSignedOrderedUpNorm.actualRRListFinSuccessor_val C σ hSmooth N hN ss κ i ξ
    rw [hval]
    exact key
  exact FiniteSignedOrderedUpNorm.actualRRFinInduction_property
    (M := fun j : Fin (ss.length + 1) => bridgeTypeOf
      ((orderedNorm% primeHorizontalListUpNorm) C σ hSmooth N hN ss ν hν κ j))
    (fun j ξ => (G (ss.drop j.val)).scalar ξ.val = νs (listDownDiv E (ss.drop j.val)))
    ((orderedNorm% primeHorizontalListInitialNorm) C σ N ss ν hν)
    ((orderedNorm% primeHorizontalListFinSuccessor) C σ hSmooth N hN ss κ) hz hs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
include hSmooth in
/-- **Step (3) for the positive ordered horizontal insertion.** Through GAGA (with step data and
fibre matching at every step), the fold's ordered upward norm along the complex points of a
horizontal prime `Ec` has GAGA scalar `ν E` on `λ(N)` whenever its input on
`λ(N(−Σ_{x ∈ Ec(ℂ)} x))` has scalar `ν (E − Σ x)`, for every Theorem-1 system `ν`. -/
theorem actualRROrderedUpNorm_scalar_eq_system {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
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
    (Ec : RelEffCartierDivisor C.f) [IsIntegral Ec.D]
    (η : FiniteSignedNormCore.actualRRNormPacket C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C Ec σ)))
    (h0 : (G (primeHorizontalOrderedPoints C Ec σ)).scalar η.val =
      νs (listDownDiv E (primeHorizontalOrderedPoints C Ec σ))) :
    (G []).scalar (FiniteSignedOrderedUpNorm.actualRROrderedUpNorm C σ hSmooth P A hConnected
      Ec N hN cN η).val = νs E := by
  let ss := primeHorizontalOrderedPoints C Ec σ
  have hss := (orderedIso% primeHorizontalOrderedPoints_nodup) C Ec σ
  have hnot : ∀ i : Fin ss.length, ss[i.val] ∉ ss.drop (i.val + 1) := by
    intro i hm
    obtain ⟨j, hj, hji⟩ := List.mem_drop_iff_getElem.mp hm
    have hij : i.val + 1 + j = i.val := (List.Nodup.getElem_inj_iff hss).mp hji
    omega
  have hall := actualRRListUpNorm_scalar_eq_system C σ hSmooth d N hN E hνs G S ss
    (fun i => coreNorm (FiniteSignedSuffixPointCore.actualRRDistinctSuffixPointCore C σ hSmooth
      P A hConnected N cN (ss.drop (i.val + 1)) ss[i.val] (hnot i)))
    (fun i z v => coreNorm_smul _ z v)
    (fun i => h4 ss[i.val] (ss.drop (i.val + 1)) (hnot i)) η.val η.property.1 h0
    ⟨ss.length, Nat.lt_succ_self _⟩
  refine Eq.trans ?_ (hall.trans ?_)
  · exact OrderedGaga.scalar_eqMp_packet C σ d N E G
      (l := ss.drop (⟨ss.length, Nat.lt_succ_self _⟩ : Fin (ss.length + 1)).val)
      List.drop_length
      (congrArg (iteratedKernel (complexFibreMap C σ) N) (List.drop_length (l := ss))) _
  · change νs (listDownDiv E (ss.drop ss.length)) = νs E
    rw [List.drop_length]
    rfl

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Theta.LambdaLine.listDownDiv_eq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRROrderedDownNorm_scalar_eq_system
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OrderedGaga.scalar_eqMp
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRListUpNorm_scalar_eq_system
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRROrderedUpNorm_scalar_eq_system
