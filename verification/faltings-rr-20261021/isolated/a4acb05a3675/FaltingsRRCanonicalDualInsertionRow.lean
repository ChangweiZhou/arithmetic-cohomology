import FaltingsRRInverseIdealIso
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.Curves.ModuleAbSheaf
import Lean.Util.CollectAxioms

/- Private actual Cartier-row application, SOURCE ONLY / UNCOMPILED.
The first arrow is literally the existing S6 inverse-ideal map. The second
is literally the original pullback/pushforward unit. No supplied exact row,
trace scalar, supported-duality equivalence, or cone homotopy is a premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (ι : D ⟶ C.X)
  (hI : LocallyRankOne (immersionIdealSheaf ι))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

/-- The dual insertion row retains the two original arrows. The proof hO
only certifies the structure sheaf is a line; all such proofs are equal. -/
def canonicalDualInsertionRow : ShortComplex C.X.Modules :=
  ShortComplex.mk
    (arithmeticSerreTargetMap C hI hO (immersionIdealInclusion ι))
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf ι) hI))
    (arithmeticSerreTargetMap_ideal_comp_restriction_zero C ι hI)

/-- The exact original kernel factor, not an abstract line isomorphism,
identifies this row with the literal insertion sequence. -/
def canonicalDualInsertionRowIso :
    canonicalDualInsertionRow C ι hI hO ≅
      insertionSequence ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI) := by
  letI := arithmeticSerreTargetIdealKernelMap_isIso C ι hI
  let M := arithmeticSerreTarget C (immersionIdealSheaf ι) hI
  let e := asIso (arithmeticSerreTargetIdealKernelMap C ι hI)
  refine ShortComplex.isoMk e (Iso.refl M) (Iso.refl (restrictQuot ι M)) ?_ ?_
  · change e.hom ≫ kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M) =
      arithmeticSerreTargetMap C hI hO (immersionIdealInclusion ι) ≫ 𝟙 M
    exact (arithmeticSerreTargetIdealKernelMap_comp_inclusion C ι hI).trans
      (Category.comp_id _).symm
  · change (𝟙 M) ≫ (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M =
      (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M ≫ 𝟙 (restrictQuot ι M)
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Exactness of the literal dual Cartier row, for horizontal or vertical
closed Cartier immersions alike. Quotient H1 has not been removed. -/
theorem canonicalDualInsertionRow_shortExact [IsClosedImmersion ι] :
    (canonicalDualInsertionRow C ι hI hO).ShortExact := by
  let M := arithmeticSerreTarget C (immersionIdealSheaf ι) hI
  have hM : LocallyRankOne M := arithmeticSerreTarget_locallyRankOne C _ hI
  have hEpi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M) :=
    closedImmersion_unit_epi ι M hM
  have hS : (insertionSequence ι M).ShortExact :=
    ShortComplex.ShortExact.mk'
      (ShortComplex.kernelSequence_exact
        ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M))
      inferInstance hEpi
  exact ShortComplex.shortExact_of_iso
    (canonicalDualInsertionRowIso C ι hI hO).symm hS

/-- The actual O_D action on the supported quotient, before cohomology.
It is not a chosen perfect pairing or a standard-norm identification. -/
def canonicalSupportedProduct (W : C.X.Opens) (a : Γ(D, ι ⁻¹ᵁ W))
    (w : Γ(restrictQuot ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI), W)) :
    Γ(restrictQuot ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI), W) :=
  a • (show Γ((Scheme.Modules.pullback ι).obj
    (arithmeticSerreTarget C (immersionIdealSheaf ι) hI), ι ⁻¹ᵁ W) from w)


/-- The product of original scalar and line lifts lies over the actual
supported product, using the original adjunction unit and O_D action. -/
theorem canonicalSupportedProduct_lift (W : C.X.Opens)
    (a : Γ(D, ι ⁻¹ᵁ W))
    (w : Γ(restrictQuot ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI), W))
    (b : Γ(C.X, W))
    (v : Γ(arithmeticSerreTarget C (immersionIdealSheaf ι) hI, W))
    (hb : ι.app W b = a)
    (hv : ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)).app W v = w) :
    ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)).app W (b • v) =
        canonicalSupportedProduct C ι hI W a w := by
  rw [Scheme.Modules.Hom.app_smul, hv, pushforward_smul, hb]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.canonicalDualInsertionRow_shortExact,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalSupportedProduct_lift] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
