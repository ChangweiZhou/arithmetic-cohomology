import FaltingsRRActualCanonicalResidueMetric
import FaltingsRRActualUnitOrderedGreenFactor
import RequestProject.Archimedean.ComplexFibreGreenReciprocity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! PRIVATE SOURCE ASSEMBLY, UNCOMPILED. This is the actual product of the
other-point Green multipliers in the residue fibres. It uses the EXISTING
original Green reciprocity and the SAME unit insertion factor. It neither
constructs a metric nor proves a new order-independence theorem. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical BigOperators
local macro "resProdLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resProdFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resProdOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resProdNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Pt" => ComplexRationalPoint C σ
local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "G" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-- The product of the actual other-point multipliers, without a diagonal
Green value (which would be zero). -/
def actualRRResidueOtherGreenProduct (ss : List Pt) : ℝ :=
  (ss.map (fun q => (ss.map (fun r => if r = q then 1 else G r q)).prod)).prod

private theorem actualRRResidueOtherGreenProduct_cons
    (p : Pt) (ss : List Pt) (hp : p ∉ ss) :
    actualRRResidueOtherGreenProduct C σ hSmooth P A hConnected (p :: ss) =
      ((ss.map (fun q => G q p)).prod)^2 *
        actualRRResidueOtherGreenProduct C σ hSmooth P A hConnected ss := by
  classical
  let H : Pt → ℝ := fun q => (ss.map (fun r => if r = q then 1 else G r q)).prod
  have hhead : (ss.map (fun q => if q = p then 1 else G q p)).prod =
      (ss.map (fun q => G q p)).prod := by
    congr 1
    apply List.map_congr_left
    intro q hq
    rw [if_neg (fun h : q = p => hp (h ▸ hq))]
  have htail :
      (ss.map (fun q => ((p :: ss).map (fun r => if r = q then 1 else G r q)).prod)).prod =
      (ss.map (fun q => G p q)).prod * (ss.map H).prod := by
    have he : ss.map (fun q => ((p :: ss).map (fun r => if r = q then 1 else G r q)).prod) =
        ss.map (fun q => G p q * H q) := by
      apply List.map_congr_left
      intro q hq
      simp only [List.map_cons, List.prod_cons, if_neg (fun h : p = q => hp (h ▸ hq)), H]
    rw [he, List.prod_map_mul]
  have hsym : (ss.map (fun q => G p q)).prod = (ss.map (fun q => G q p)).prod := by
    congr 1
    apply List.map_congr_left
    intro q _
    exact complexFibreMultiplicativeGreen_reciprocity C σ hSmooth P A hConnected p q
  change ((p :: ss).map (fun q => ((p :: ss).map
    (fun r => if r = q then 1 else G r q)).prod)).prod = _
  rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, if_pos rfl, one_mul,
    hhead, htail, hsym]
  change _ = _ * (ss.map H).prod
  ring

/-- The determinant multiplier of the residue fibres is V^(-2), not one.
This is only finite multiplication of the existing symmetry identity. -/
theorem actualRRResidueOtherGreenProduct_eq_unitFactor
    (ss : List Pt) (hs : ss.Nodup) :
    actualRRResidueOtherGreenProduct C σ hSmooth P A hConnected ss =
      (actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss)⁻¹ ^ 2 := by
  induction ss with
  | nil => simp [actualRRResidueOtherGreenProduct]
  | cons p ss ih =>
      rw [actualRRResidueOtherGreenProduct_cons C σ hSmooth P A hConnected
        p ss (List.nodup_cons.mp hs).1, ih (List.nodup_cons.mp hs).2,
        actualRRUnitOrderedGreenFactor_cons, mul_inv_rev, inv_inv, mul_pow]
      ring

private theorem actualRRResidueOtherGreenProduct_eq_finProd (l : List Pt) :
    (∏ j : Fin l.length, ∏ k : Fin l.length,
      if l.get k = l.get j then 1 else G (l.get k) (l.get j)) =
      actualRRResidueOtherGreenProduct C σ hSmooth P A hConnected l := by
  have hprod (f : Pt → ℝ) : (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem_eq_map l f)
  rw [actualRRResidueOtherGreenProduct, ← hprod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact hprod (fun r => if r = l.get j then 1 else G r (l.get j))

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (resProdLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resProdLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (resProdLines% actualRRPrimeClosure_isIntegral) C p
local notation "ss" => primeHorizontalOrderedPoints C E σ

/-- The exact original support-indexed product used in the residue determinant.
No replacement support enumeration or off-diagonal kernel is inserted. -/
theorem actualRRHorizontalResidueGreenProduct_eq_unitFactor :
    (∏ j : Fin (ss).length,
      ((resProdFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := σ) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected) j)) =
      (actualRRUnitOrderedGreenFactor C σ hSmooth P A hConnected ss)⁻¹ ^ 2 := by
  have hdef := fun j => (resProdFibre% actualRRHorizontalAffine_otherOriginalGreenProduct.eq_1)
    C p hdim hp σ hregular hSmooth P A hConnected j
  rw [Finset.prod_congr rfl (fun j _ => hdef j)]
  exact (actualRRResidueOtherGreenProduct_eq_finProd C σ hSmooth P A hConnected ss).trans
    (actualRRResidueOtherGreenProduct_eq_unitFactor C σ hSmooth P A hConnected ss
      ((resProdNodup%) C E σ))

end ArithCoh.Faltings.RiemannRochConstruction
