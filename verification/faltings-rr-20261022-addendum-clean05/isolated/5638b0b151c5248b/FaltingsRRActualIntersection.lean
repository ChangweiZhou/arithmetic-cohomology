import FaltingsRRActualRestrictionGreenFrame
import FaltingsRRActualVerticalSelfRestrictionDegree
import FaltingsRRActualDistinctPrimeMeeting
import FaltingsActualNativeSignedEuler
import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing
import FaltingsRRActualIntersectionDonorPrefix
import RequestProject.Archimedean.ComplexFibreGreenReciprocity

/-! PRIVATE actual-prime application of the existing intersection
constructor. Every finite local ideal, finite support, Green value, and diagonal
is computed from the original surface. No free prime kernel, self value, or
pairing is an input. The local-ideal identification with restricted norm degree
is a separate horizontal/vertical increment application, not asserted here.
This is not a replacement intersection theory or a new symmetry argument:
its symmetry is commutativity of the same ideal sum, pullback symmetry on the
already finite meeting, and the existing original Green reciprocity. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open scoped Classical BigOperators
local macro "intersectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (intersectionLines% actualRRPrime) C

/-- One affine neighborhood of x, shared by both prime ideals at x. -/
private def actualRRStalkChart (x : C.X) : {U : C.X.affineOpens // x ∈ U.1} := by
  have h : ∃ U : C.X.affineOpens, x ∈ U.1 := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
      C.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U,hU⟩,hx⟩
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Localization of the ORIGINAL prime-closure ideal, in that fixed chart. -/
private def actualRRPrimeIdealAt (p : Prime) (x : C.X) :
    Ideal (C.X.presheaf.stalk x) :=
  let U := actualRRStalkChart C x
  (((intersectionLines% actualRRPrimeClosureIdeal) C p).ideal U.val).map
    (C.X.presheaf.germ U.val.1 x U.property).hom

private theorem actualRRMeetingRange_symm (p q : Prime) :
    Set.range ((intersectionMeeting% actualRRPrimeMeetingImmersion) C p q) =
      Set.range ((intersectionMeeting% actualRRPrimeMeetingImmersion) C q p) := by
  let i := (intersectionMeeting% actualRRPrimeImmersion) C p
  let j := (intersectionMeeting% actualRRPrimeImmersion) C q
  have h : (pullbackSymmetry i j).hom ≫ (pullback.fst j i ≫ j) =
      pullback.fst i j ≫ i := by
    rw [← Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.condition.symm
  have h' : (pullbackSymmetry j i).hom ≫ (pullback.fst i j ≫ i) =
      pullback.fst j i ≫ j := by
    rw [← Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.condition.symm
  apply Set.Subset.antisymm
  · rintro x ⟨z,rfl⟩
    refine ⟨(pullbackSymmetry i j).hom z, ?_⟩
    exact congrArg (fun f => f z) h
  · rintro x ⟨z,rfl⟩
    refine ⟨(pullbackSymmetry j i).hom z, ?_⟩
    exact congrArg (fun f => f z) h'

private theorem actualRRMeetingSupport_symm (p q : Prime) (hpq : p ≠ q) :
    (intersectionMeeting% actualRRDistinctPrimeMeeting_support) C hdim p q hpq =
      (intersectionMeeting% actualRRDistinctPrimeMeeting_support) C hdim q p hpq.symm := by
  apply Finset.coe_injective
  rw [(intersectionMeeting% actualRRDistinctPrimeMeeting_support_coe),
    (intersectionMeeting% actualRRDistinctPrimeMeeting_support_coe)]
  exact actualRRMeetingRange_symm C p q

/-- Actual finite Cartier quotient length, with the original residue weight. -/
def actualRRDistinctPrimeFiniteIntersection (p q : Prime) (hpq : p ≠ q) : ℝ :=
  ∑ x ∈ (intersectionMeeting% actualRRDistinctPrimeMeeting_support) C hdim p q hpq,
    ((Module.length (C.X.presheaf.stalk x)
      ((C.X.presheaf.stalk x) ⧸ (actualRRPrimeIdealAt C p x ⊔
        actualRRPrimeIdealAt C q x))).toNat : ℝ) *
      Real.log (surfacePointResidueCard C.X x : ℝ)

private theorem actualRRDistinctPrimeFiniteIntersection_symm
    (p q : Prime) (hpq : p ≠ q) :
    actualRRDistinctPrimeFiniteIntersection C hdim p q hpq =
      actualRRDistinctPrimeFiniteIntersection C hdim q p hpq.symm := by
  unfold actualRRDistinctPrimeFiniteIntersection
  rw [actualRRMeetingSupport_symm C hdim p q hpq]
  apply Finset.sum_congr rfl
  intro x hx
  rw [sup_comm (actualRRPrimeIdealAt C p x) (actualRRPrimeIdealAt C q x)]

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- Same normalized Green potential over the two actual split horizontal
supports. The log-potential is minus log of the multiplicative Green function. -/
def actualRRPrimeGreenIntersection (p q : Prime) (w : InfinitePlace K) : ℝ :=
  if hp : (C.f p.1).asIdeal = ⊥ then
    if hq : (C.f q.1).asIdeal = ⊥ then
      let E := (intersectionLines% actualRRHorizontalCartier) C hregular hdim p hp
      let F := (intersectionLines% actualRRHorizontalCartier) C hregular hdim q hq
      letI : IsIntegral E.D := (intersectionLines% actualRRPrimeClosure_isIntegral) C p
      letI : IsIntegral F.D := (intersectionLines% actualRRPrimeClosure_isIntegral) C q
      ((primeHorizontalOrderedPoints C E w.embedding).map fun x =>
        ((primeHorizontalOrderedPoints C F w.embedding).map fun y =>
          (complexFibreNormalizedLogPotential C w.embedding hSmooth
            (P w) (A w) (hConnected w) x y).re).sum).sum
    else 0
  else 0

private theorem actualRRPrimeGreenIntersection_symm (p q : Prime) (w : InfinitePlace K) :
    actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w =
      actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected q p w := by
  unfold actualRRPrimeGreenIntersection
  split_ifs with hp hq hq' hp' <;> try rfl
  · have hg (x y : ComplexRationalPoint C w.embedding) :
        (complexFibreNormalizedLogPotential C w.embedding hSmooth
          (P w) (A w) (hConnected w) x y).re =
        (complexFibreNormalizedLogPotential C w.embedding hSmooth
          (P w) (A w) (hConnected w) y x).re := by
      by_cases hxy : x = y
      · subst y; rfl
      · exact congrArg Complex.re
          (complexFibreNormalizedLogPotential_reciprocity C w.embedding hSmooth
            (P w) (A w) (hConnected w) x y hxy)
    have hs (L T : List (ComplexRationalPoint C w.embedding))
        (f : ComplexRationalPoint C w.embedding → ComplexRationalPoint C w.embedding → ℝ) :
        (L.map (fun x => (T.map (fun y => f x y)).sum)).sum =
          (T.map (fun y => (L.map (fun x => f x y)).sum)).sum := by
      induction L with
      | nil => simp
      | cons x xs ih =>
          simpa only [List.map_cons, List.sum_cons, List.sum_map_add] using
            congrArg ((T.map (fun y => f x y)).sum + ·) ih
    refine (hs _ _ _).trans ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact hg x y
  all_goals contradiction

/-- Both diagonal branches use the actual restricted O(p), never a free
self value or the invalid length O/(I_p+I_p). -/
def actualRRPrimeIntersectionKernel (p q : Prime) : ℝ :=
  if hpq : p = q then
    if hp : (C.f p.1).asIdeal = ⊥ then
      actualRRHorizontalSelfRestrictionDegree C hregular hdim hSmooth P A hConnected p hp
    else actualRRVerticalSelfRestrictionDegree C hregular hdim p hp
  else actualRRDistinctPrimeFiniteIntersection C hdim p q hpq +
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w

private theorem actualRRPrimeIntersectionKernel_symm (p q : Prime) :
    actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p q =
      actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected q p := by
  by_cases hpq : p = q
  · subst q; rfl
  · simp only [actualRRPrimeIntersectionKernel, dif_neg hpq, dif_neg (Ne.symm hpq)]
    rw [actualRRDistinctPrimeFiniteIntersection_symm C hdim p q hpq]
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    rw [actualRRPrimeGreenIntersection_symm C hregular hdim hSmooth P A hConnected p q w]

/-- Literal existing finite-kernel/infinite-fibre construction on actual
primes, actual Cartier lengths, actual Green values, and actual restrictions. -/
def actualRRIntersection : AdditiveIntersection ((intersectionLines% actualRRDivisor) C) :=
  arakelovInfinityExtension
    (finiteKernelAdditiveIntersection
      (actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected)
      (actualRRPrimeIntersectionKernel_symm C hregular hdim hSmooth P A hConnected))
    (finiteGenericDegreeHom ((intersectionEuler% actualRRPrimeGenericDegree) C hregular hdim))
end ArithCoh.Faltings.RiemannRochConstruction
