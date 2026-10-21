import LocalSourceAssemblyCoricScalarRoots
import LocalSourceAssemblyNativeCoreBaseChange

/-!+# Original point-ideal binding for coric localization

Use the CONSTRUCTED native-core ring base change. Actual local coordinate
evaluation at the SAME algebraic-constant image e(a), pulled back along the
original core localization, has kernel exactly the ORIGINAL pointIdeal a.
Conversely any actual local point whose contraction is closed admits such an
original a, by the complete polynomial-root transport. Thus no independent
global/local point matching is assumed.

The remaining native root-stack argument must derive closedness and strict
criticality of this contraction; this file does not turn that geometric
obligation into an assumed completed critical-point diagram. UNVERIFIED.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoricPointIdeals

open NumberField Polynomial Iut.Anabelian
open ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoric
open LocalSourceAssemblyCoricSupport LocalSourceAssemblyCoricLocalization
open LocalSourceAssemblyCoricScalarRoots LocalSourceAssemblyNativeCoreBaseChange

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27
local notation "Ω" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
local notation "A" => ConstantsClosure h27 D

/-- Kernel at an actual geometric coordinate of the ORIGINAL localized core.
This is a coordinate-ring evaluation, not a total function-field evaluation. -/
def localPointIdeal (x : Ω) : Ideal (LocalCoreRing D w) :=
  RingHom.ker ((Polynomial.evalRingHom x).comp
    (coordinateInClosure h27 D S c w (coreCoordinateBaseChange h27 D S w)))

/-- The ORIGINAL global point ideal is forced by the same actual localization
and constant embedding; no extra global/local point correspondence is input. -/
theorem localPointIdeal_pullback (a : A) :
    (localPointIdeal h27 D S c w (constantEmbedding D w a)).comap
        (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)) =
      pointIdeal h27 D S c a := by
  ext r
  change (coordinateInClosure h27 D S c w (coreCoordinateBaseChange h27 D S w)
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) r)).eval
      (constantEmbedding D w a) = 0 ↔
    (c r).eval₂ (algebraMap (WholeField D) A) a = 0
  rw [coordinateInClosure_global, polynomialAt_eval]
  constructor
  · intro h
    exact (constantEmbedding D w).injective (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

/-- If the ACTUAL local point contracts to a closed point of the original
descended core, its coordinate is the image of an ORIGINAL algebraic constant,
and the full original point ideal is identified simultaneously. -/
theorem localPoint_lifts (x : Ω)
    (hclosed : ((localPointIdeal h27 D S c w x).comap
      (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w))).IsMaximal) :
    ∃ a : A, constantEmbedding D w a = x ∧
      pointIdeal h27 D S c a =
        (localPointIdeal h27 D S c w x).comap
          (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)) := by
  let p := (localPointIdeal h27 D S c w x).comap
    (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w))
  have hp : p.IsMaximal := hclosed
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp S.core.not_isField
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have hP : c r ≠ 0 := fun h => hr0 (c.injective (h.trans (map_zero _).symm))
  have hroot : (polynomialAt D w (c r)).eval x = 0 := by
    change (coordinateInClosure h27 D S c w (coreCoordinateBaseChange h27 D S w)
      (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) r)).eval x = 0 at hr
    rwa [coordinateInClosure_global] at hr
  obtain ⟨a, _, hax⟩ := (polynomialAt_root_iff D w (c r) hP x).mp hroot
  refine ⟨a, hax, ?_⟩
  rw [← hax]
  exact (localPointIdeal_pullback h27 D S c w a).symm

end Iut.SourceFaithful.LocalSourceAssemblyCoricPointIdeals

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricPointIdeals.localPointIdeal_pullback
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricPointIdeals.localPoint_lifts
