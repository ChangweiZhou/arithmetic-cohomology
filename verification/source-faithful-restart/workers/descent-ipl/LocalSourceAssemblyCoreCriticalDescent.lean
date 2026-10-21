import LocalSourceAssemblyCoreNativeSquare
import LocalSourceAssemblyNativeCoreCritical
import LocalSourceAssemblyCoreDescentClosedPoints
import LocalSourceAssemblyCoricPointIdeals

/-! Actual strictly-critical local points descend through the SAME original
native and Fmod core maps. Combine proved native ramification, the constructed
entire ideal square and number-field descent. Closedness and criticality are
derived, not extra point-matching hypotheses. ALL actual local critical values
of an original coric function then retain their nonzero finite-order property.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreCriticalDescent

open Iut.Anabelian NumberField AffOrbicurve Polynomial
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyCoreNativeSquare LocalSourceAssemblyNativeCoreCritical
open LocalSourceAssemblyCoreDescentClosedPoints LocalSourceAssemblyCoricPointIdeals
open LocalSourceAssemblyCoricScalarRoots LocalSourceAssemblyCoricSupport

attribute [local instance] Classical.propDecidable

section BotCoordinate
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]

private def botCoordinate (M : AddSubgroup E.toAffine.Point) (hM : M = ⊥) :
    (Genuine.realize E 1 M true).A ≃ₐ[k] Polynomial k := by
  rw [hM]
  exact nativeCoordinate E

private theorem multiplicity_botCoordinate (M : AddSubgroup E.toAffine.Point) (hM : M = ⊥)
    (q : Ideal (Genuine.realize E 1 M true).A) [q.IsMaximal] :
    (Genuine.realize E 1 M true).mult q =
      (hemi E).mult (q.comap (botCoordinate E M hM).symm.toRingHom) := by
  subst M
  exact multiplicity_polynomial E q

private theorem hemi_mult_curve_eq {E' : WeierstrassCurve k} [E'.IsElliptic]
    (h : E = E') (q : Ideal (Polynomial k)) : (hemi E).mult q = (hemi E').mult q := by
  subst E'
  rfl

end BotCoordinate

/-- The literal original native local core, retaining its root-stack orders. -/
abbrev LocalizedCore (D : Iut.InitialThetaData.{u}) (w : FinitePlace (WholeField D)) :=
  Genuine.realize (originalLocalCore D w).E (originalLocalCore D w).level
    (originalLocalCore D w).M (originalLocalCore D w).pm

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)

local instance : Algebra D.F Kw := (initialCompletionValue h27 D w).toAlgebra
local instance : SMul D.F Kw := (initialCompletionValue h27 D w).toAlgebra.toSMul
local instance : Module D.F Kw := (initialCompletionValue h27 D w).toAlgebra.toModule
local instance : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
local instance : SMul (WholeField D) Kw := (finiteValue D w).toAlgebra.toSMul
local instance : Module (WholeField D) Kw := (finiteValue D w).toAlgebra.toModule

private theorem originalLocalCore_bot : (originalLocalCore D w).M = ⊥ := by
  simp only [originalLocalCore, Iut.localize, Orbicurve.baseChange,
    Iut.OrbicurveDataSection.CK, Iut.OrbicurveDataSection.CF,
    Orbicurve.pmQuotient, Orbicurve.oncePunctured, AddSubgroup.map_bot]

private theorem local_multiplicity (q : Ideal (LocalCoreRing D w)) [q.IsMaximal] :
    (LocalizedCore D w).mult q =
      (hemi (originalLocalCore D w).E).mult
        (q.comap (localNativeCoordinate h27 D w).symm.toRingHom) :=
  multiplicity_botCoordinate (originalLocalCore D w).E (originalLocalCore D w).M
    (originalLocalCore_bot h27 D w) q

private theorem polynomial_contraction (q : Ideal (LocalCoreRing D w)) :
    (q.comap (localNativeCoordinate h27 D w).symm.toRingHom).comap
        (Polynomial.mapRingHom (initialCompletionValue h27 D w)) =
      polynomialIdeal D.E (q.comap (nativeCoreMap h27 D w)) := by
  ext P
  change (localNativeCoordinate h27 D w).symm
      (P.map (initialCompletionValue h27 D w)) ∈ q ↔
    (localNativeCoordinate h27 D w).symm
      ((nativeCoordinate D.E ((nativeCoordinate D.E).symm P)).map
        (initialCompletionValue h27 D w)) ∈ q
  rw [AlgEquiv.apply_symm_apply]

/-- Criticality and closedness descend to the ORIGINAL global native core,
using the ACTUAL native ring map, without an extra multiplicity premise. -/
theorem native_critical_descent (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : (LocalizedCore D w).mult q ≠ 1) :
    (q.comap (nativeCoreMap h27 D w)).IsMaximal ∧
      (nativeCore h27 D).mult (q.comap (nativeCoreMap h27 D w)) ≠ 1 := by
  let p := q.comap (localNativeCoordinate h27 D w).symm.toRingHom
  letI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (localNativeCoordinate h27 D w).symm.surjective
  have he := hemi_mult_curve_eq (originalLocalCore D w).E (localCore_E h27 D w) p
  have hp : (LocalSourceAssemblyNativeHemiRamification.nativeLocalHemi
      (K := Kw) D.E).mult p ≠ 1 := by
    change (hemi (D.E.map (algebraMap D.F Kw))).mult p ≠ 1
    exact fun hz => hq ((local_multiplicity h27 D w q).trans (he.trans hz))
  have h := LocalSourceAssemblyNativeHemiRamification.native_critical_contraction
    (K := Kw) D.E p hp
  change ((q.comap (localNativeCoordinate h27 D w).symm.toRingHom).comap
    (Polynomial.mapRingHom (initialCompletionValue h27 D w))).IsMaximal ∧
    (hemi D.E).mult ((q.comap (localNativeCoordinate h27 D w).symm.toRingHom).comap
      (Polynomial.mapRingHom (initialCompletionValue h27 D w))) ≠ 1 at h
  rw [polynomial_contraction] at h
  have hm := (polynomialIdeal_maximal_iff D.E _).mp h.1
  letI := hm
  exact ⟨hm, fun hz => h.2 ((multiplicity_polynomial D.E _).symm.trans hz)⟩

/-- Every ACTUAL local strict critical point contracts to a closed strict
critical point of the SAME descended core; no independent matching is input. -/
theorem core_critical_descent (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : (LocalizedCore D w).mult q ≠ 1) :
    (q.comap (globalCoordinateValue h27 D S w
      (coreCoordinateBaseChange h27 D S w))).IsMaximal ∧
    S.core.mult (q.comap (globalCoordinateValue h27 D S w
      (coreCoordinateBaseChange h27 D S w))) ≠ 1 := by
  obtain ⟨hm, hc⟩ := native_critical_descent h27 D w q hq
  letI := hm
  have h := coordinate_strictCritical h27 D S (q.comap (nativeCoreMap h27 D w)) hc
  rwa [nativeCoreMap_contraction] at h

/-- ALL actual local strict critical values retain the original coric
nonzero/root-of-unity conditions, under the constructed localization. -/
theorem local_coric_critical_values (c : CoarseCoordinate h27 D S)
    (f : CoreFunctions h27 D S) (hf : KappaCoric h27 D S c f)
    (x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w))
    [hx : (localPointIdeal h27 D S c w x).IsMaximal]
    (hcrit : (LocalizedCore D w).mult (localPointIdeal h27 D S c w x) ≠ 1) :
    (numeratorAt h27 D S c w f).eval x ≠ 0 ∧
    (denominatorAt h27 D S c w f).eval x ≠ 0 ∧
    IsOfFinOrder ((numeratorAt h27 D S c w f).eval x /
      (denominatorAt h27 D S c w f).eval x) := by
  have h := core_critical_descent h27 D S w (localPointIdeal h27 D S c w x) hcrit
  obtain ⟨a, hax, ha⟩ := localPoint_lifts h27 D S c w x h.1
  have hac : strictlyCritical h27 D S c a := by
    change (pointIdeal h27 D S c a).IsMaximal ∧ S.core.mult (pointIdeal h27 D S c a) ≠ 1
    rw [ha]
    exact h
  rw [← hax]
  exact criticalValues_preserved h27 D S c w hf a hac

end Iut.SourceFaithful.LocalSourceAssemblyCoreCriticalDescent

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreCriticalDescent.native_critical_descent
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreCriticalDescent.core_critical_descent
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreCriticalDescent.local_coric_critical_values

