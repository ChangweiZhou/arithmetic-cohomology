import FaltingsRRActualPrimePositiveCancellation
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! SOURCE ONLY / UNCOMPILED. The original fixed-prime positive insertion
has exactly its original ideal's Cartier equation in the fixed inverse frame.
This is an application of the accepted cancellation and tensor-kernel
normalizations, not a new section, norm, Cartier framework, or supplied square. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped Classical TensorProduct
local macro "positiveEquationLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "positiveEquationCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (positiveEquationLines% actualRRPrime) C)
  (M : C.X.Modules) (hM : LocallyRankOne M)
local notation "Iₚ" => (positiveEquationLines% actualRRPrimeNegative) C p
local notation "Pₚ" => (positiveEquationLines% actualRRPrimePositive) C hregular hdim p
local notation "hIₚ" => (positiveEquationLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hPₚ" => (positiveEquationLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "iₚ" => (positiveEquationLines% actualRRPrimeImmersion) C p
local notation "cI" => commonFrames (Iₚ) (Iₚ) (hIₚ) (hIₚ)

/-- Exact map already used by the singleton canonical-section owner. -/
def actualRRFixedPositiveInsertion : M ⟶ sheafTensor (Pₚ) M :=
  ((positiveEquationCancel% actualRRPositiveCancellation) C hregular hdim p M hM).inv ≫
    (insertionSequence (iₚ) (sheafTensor (Pₚ) M)).f

/-- The section is multiplied by the ORIGINAL ideal generator, with no
unit ambiguity. Both the generator and inverse frame are fixed by cI. -/
theorem actualRRFixedPositiveInsertion_section_equation
    (j t : C.X) (W : C.X.Opens) (hW : W ≤ (cI).U j)
    (hWV : W ≤ (positiveEquationCancel% actualRRPositiveCancellationCover)
      C hregular hdim p M hM t)
    (z : Γ(M, W)) :
    let g : Γ(Iₚ, W) := (((cI).B j).e W hW).symm 1
    let q : Γ(Pₚ, W) := (chartSections (cocycleInv (cI).cocG) j hW).symm 1
    (actualRRFixedPositiveInsertion C hregular hdim p M hM).app W z =
      (show Γ(C.X, W) from (immersionIdealInclusion (iₚ)).app W g) •
        sheafTensorSection (Pₚ) M W (q ⊗ₜ[Γ(C.X, W)] z) := by
  let g : Γ(Iₚ, W) := (((cI).B j).e W hW).symm 1
  let q : Γ(Pₚ, W) := (chartSections (cocycleInv (cI).cocG) j hW).symm 1
  let J := twistDownIdealTensorIso (iₚ) (sheafTensor (Pₚ) M)
    (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM)
  let e := (positiveEquationCancel% actualRRPositiveCancellation) C hregular hdim p M hM
  let b := sheafTensorSection (Pₚ) M W (q ⊗ₜ[Γ(C.X, W)] z)
  let a := J.hom.app W (sheafTensorSection (Iₚ) (sheafTensor (Pₚ) M) W
    (g ⊗ₜ[Γ(C.X, W)] b))
  have he : e.hom.app W a = z := by
    have h := (positiveEquationCancel% actualRRPositiveCancellation_section_coordinates)
      C hregular hdim p M hM j t W hW hWV g q z
    simpa only [g, q, LinearEquiv.apply_symm_apply, one_mul, one_smul] using h
  have hinv : e.inv.app W z = a := by
    rw [← he]
    exact congrArg (fun f => f.app W a) e.hom_inv_id
  change (insertionSequence (iₚ) (sheafTensor (Pₚ) M)).f.app W
    (e.inv.app W z) = _
  rw [hinv]
  exact twistDownIdealTensorIso_section_mul (iₚ) (sheafTensor (Pₚ) M)
    (sheafTensor_locallyRankOne (Pₚ) M (hPₚ) hM) W g b

end ArithCoh.Faltings.RiemannRochConstruction
