import FaltingsRRActualFiniteSignedNorm
import RequestProject.Faltings.OriginalPrimeOrderedQuotientSquare

/-! SOURCE ONLY / UNCOMPILED. Apply the existing single-point inverse law to
exactly the fin09 finite recursion used by finite06. No Green cancellation,
point order invariant, or independent norm family is proved or assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "cancelNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cancelOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cancelPoints%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cancelNormEq%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes ++ `eq_def))
local macro "cancelOrderedEq%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPrimeOrderedNormFamily
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes ++ `eq_def))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The positive head packet, taken downward along the SAME original support,
returns its actual lower packet. This is only backward Fin induction of
`pointDownNorm_upNorm`; all fibre metrics and casts are those in finite06. -/
theorem actualRROrderedDownNorm_up
    (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (cN : ∀ q : ComplexRationalPoint C σ,
      InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (η : (cancelNorm% actualRRNormPacket) C σ
      (iteratedKernel (complexFibreMap C σ) N (primeHorizontalOrderedPoints C E σ))) :
    ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
      ((cancelNorm% actualRROrderedUpNorm) C σ hSmooth P A hConnected E N hN cN η)
      (primeHorizontalOrderedPoints C E σ)
      ((cancelPoints% primeHorizontalOrderedPoints_nodup) C E σ)).val = η.val := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let ss := primeHorizontalOrderedPoints C E σ
  have hss := (cancelPoints% primeHorizontalOrderedPoints_nodup) C E σ
  let κ := fun i : Fin ss.length => coreNorm
    ((cancelNorm% actualRRDistinctSuffixPointCore) C σ hSmooth P A hConnected N cN
      (ss.drop (i.val + 1)) ss[i.val] (by
        intro hm
        obtain ⟨j, hj, hji⟩ := List.mem_drop_iff_getElem.mp hm
        have hij : i.val + 1 + j = i.val := (List.Nodup.getElem_inj_iff hss).mp hji
        omega))
  let up := primeHorizontalOrderedUpNorm C E σ hSmooth N hN η.val η.property.1 κ
  let ηB := (cancelNorm% actualRROrderedUpNorm) C σ hSmooth P A hConnected E N hN cN η
  have hmpN : ∀ (M M' : (complexFibre C σ).Modules) (e : M = M')
      (r : (cancelNorm% actualRRNormPacket) C σ M),
      HEq (Eq.mp (congrArg ((cancelNorm% actualRRNormPacket) C σ) e) r).val r.val := by
    intro M M' e r
    subst e
    rfl
  have hmpS : ∀ (M M' : (complexFibre C σ).Modules) (e : M = M')
      (r : {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a}),
      HEq (Eq.mp (congrArg (fun M : (complexFibre C σ).Modules =>
        {ν : pointLambda C σ M → ℝ // ∀ (c : ℂ) a, ν (c • a) = ‖c‖ * ν a}) e) r).val
        r.val := by
    intro M M' e r
    subst e
    rfl
  have hreverse : ∀ j : Fin (ss.length + 1),
      ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
        ηB (ss.drop j.val) (hss.drop (i := j.val))).val = (up j).val := by
    refine Fin.reverseInduction ?_ (fun i ih => ?_)
    · have h1 : ∀ (L : List (ComplexRationalPoint C σ)) (hL : L = []) (h : L.Nodup),
          HEq ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
            ηB L h).val ηB.val := by
        intro L hL h
        subst hL
        rfl
      apply eq_of_heq
      refine HEq.trans (h1 _ List.drop_length _) ?_
      exact hmpN _ _ (by simp only [List.drop_length, iteratedKernel]) _
    · let p := ss[i.val]
      let M := iteratedKernel (complexFibreMap C σ) N (ss.drop (i.val + 1))
      let hM := iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN
        (ss.drop (i.val + 1))
      letI : FiniteDimensional ℂ (pointH C σ M 0) :=
        complexFibre_line_cohomology_finite C σ M hM 0
      letI : FiniteDimensional ℂ (pointH C σ M 1) :=
        complexFibre_line_cohomology_finite C σ M hM 1
      have hκ : ∀ x, x ≠ 0 → 0 < κ i x := ActualDoubleDownNorm.coreNorm_pos _
      have hd := congrArg
        (fun ν : pointLambda C σ M → ℝ => pointDownNorm C σ p M hM ν (κ i)) ih
      have h2 : ∀ (L : List (ComplexRationalPoint C σ)) (hL : L = p :: ss.drop (i.val + 1))
          (h : L.Nodup),
          HEq ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
            ηB L h).val
            (pointDownNorm C σ p M hM ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A
              hConnected N hN cN ηB (ss.drop (i.val + 1)) (hss.drop (i := i.val + 1))).val
              (κ i)) := by
        intro L hL h
        subst hL
        rw [cancelNormEq% actualRROrderedDownNorm,
          FiniteSignedOrderedDownNorm.actualRROrderedDownNorm.eq_2]
      simp only [up, primeHorizontalOrderedUpNorm, cancelOrderedEq% primeHorizontalListUpNorm,
        Fin.induction_succ, cancelOrderedEq% primeHorizontalListFinSuccessor,
        cancelOrderedEq% primeHorizontalListNormSuccessor,
        cancelOrderedEq% primeHorizontalOrderedPointUpNorm_receiver, id_eq] at hd
      rw [pointDownNorm_upNorm C σ p M hM _ (κ i) hκ] at hd
      apply eq_of_heq
      refine HEq.trans (h2 _ (List.drop_eq_getElem_cons i.isLt) _) ?_
      refine HEq.trans (heq_of_eq hd) ?_
      exact hmpS _ _ ((cancelOrdered% primeHorizontalListSuffix_eq) C σ N ss i) _
  have hzero := hreverse 0
  have h0 : ∀ (L : List (ComplexRationalPoint C σ)) (hL : L = ss) (h : L.Nodup),
      HEq ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
        ηB L h).val
        ((cancelNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN cN
          ηB ss hss).val := by
    intro L hL h
    subst hL
    exact HEq.rfl
  simp only [up, primeHorizontalOrderedUpNorm, cancelOrderedEq% primeHorizontalListUpNorm,
    Fin.induction_zero, cancelOrderedEq% primeHorizontalListInitialNorm] at hzero
  apply eq_of_heq
  refine HEq.trans (h0 (ss.drop 0) List.drop_zero (hss.drop (i := 0))).symm ?_
  refine HEq.trans (heq_of_eq hzero) ?_
  exact hmpS _ _ (congrArg (iteratedKernel (complexFibreMap C σ) N)
    (List.drop_zero (l := ss)).symm) _
end ArithCoh.Faltings.RiemannRochConstruction
