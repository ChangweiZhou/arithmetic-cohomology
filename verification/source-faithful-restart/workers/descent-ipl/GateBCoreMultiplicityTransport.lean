import LocalSourceAssemblyCoreCriticalDescent

/-! Full actual local-to-global core stabilizer transport. Reuse the checked
native hemi base-change theorem and original core descent square. Generic
contraction has stabilizer ONE; nongeneric contraction retains its EXACT
original stabilizer. No independently matched points or multiplicity premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateBCoreMultiplicityTransport
open Iut.Anabelian NumberField AffOrbicurve Polynomial
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange
open LocalSourceAssemblyCoreNativeSquare LocalSourceAssemblyNativeCoreCritical
open LocalSourceAssemblyCoreDescentClosedPoints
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


private theorem native_generic (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : q.comap (nativeCoreMap h27 D w) = ⊥) :
    (LocalizedCore D w).mult q = 1 := by
  let p := q.comap (localNativeCoordinate h27 D w).symm.toRingHom
  letI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (localNativeCoordinate h27 D w).symm.surjective
  have hpc := polynomial_contraction h27 D w q
  have hb : polynomialIdeal D.E (q.comap (nativeCoreMap h27 D w)) = ⊥ := by
    rw [hq]
    exact Ideal.comap_bot_of_injective _ (nativeCoordinate D.E).symm.injective
  have hp0 : p.comap (Polynomial.mapRingHom (initialCompletionValue h27 D w)) = ⊥ :=
    hpc.trans hb
  have hn := LocalSourceAssemblyNativeHemiRamification.native_stabilizer_generic
    (K := Kw) D.E p hp0
  have he := hemi_mult_curve_eq (originalLocalCore D w).E (localCore_E h27 D w) p
  exact (local_multiplicity h27 D w q).trans (he.trans hn)

private theorem native_nongeneric (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : q.comap (nativeCoreMap h27 D w) ≠ ⊥) :
    (q.comap (nativeCoreMap h27 D w)).IsMaximal ∧
      (LocalizedCore D w).mult q =
        (nativeCore h27 D).mult (q.comap (nativeCoreMap h27 D w)) := by
  let n := q.comap (nativeCoreMap h27 D w)
  haveI hn : n.IsMaximal := (Ideal.comap_isPrime _ _).isMaximal hq
  let p := q.comap (localNativeCoordinate h27 D w).symm.toRingHom
  letI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (localNativeCoordinate h27 D w).symm.surjective
  have hpn : polynomialIdeal D.E n ≠ ⊥ := by
    intro hz
    apply hq
    ext a
    constructor
    · intro ha
      change a = 0
      have hp : nativeCoordinate D.E a ∈ polynomialIdeal D.E n := by
        change (nativeCoordinate D.E).symm (nativeCoordinate D.E a) ∈ n
        rwa [AlgEquiv.symm_apply_apply]
      rw [hz, Ideal.mem_bot] at hp
      exact (map_eq_zero_iff _ (nativeCoordinate D.E).injective).mp hp
    · intro ha
      rw [Ideal.mem_bot] at ha
      rw [ha]
      exact n.zero_mem
  have hpc := polynomial_contraction h27 D w q
  have hp0 : p.comap (Polynomial.mapRingHom (initialCompletionValue h27 D w)) ≠ ⊥ :=
    fun h => hpn (hpc.symm.trans h)
  have hm := (LocalSourceAssemblyNativeHemiRamification.native_stabilizer_nongeneric
    (K := Kw) D.E p hp0).2
  change (hemi (D.E.map (algebraMap D.F Kw))).mult p =
    (hemi D.E).mult ((q.comap (localNativeCoordinate h27 D w).symm.toRingHom).comap
      (Polynomial.mapRingHom (initialCompletionValue h27 D w))) at hm
  rw [hpc] at hm
  have he := hemi_mult_curve_eq (originalLocalCore D w).E (localCore_E h27 D w) p
  exact ⟨hn, (local_multiplicity h27 D w q).trans
    (he.trans (hm.trans (multiplicity_polynomial D.E n).symm))⟩

/-- Every actual local core point with generic Fmod contraction has trivial
stabilizer. No arbitrary global multiplicity at the generic point is read. -/
theorem core_stabilizer_generic (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : q.comap (globalCoordinateValue h27 D S w
      (coreCoordinateBaseChange h27 D S w)) = ⊥) :
    (LocalizedCore D w).mult q = 1 := by
  letI : Algebra S.core.A (nativeCore h27 D).A := (coordinate h27 D S).toRingHom.toAlgebra
  letI : Algebra.IsIntegral S.core.A (nativeCore h27 D).A :=
    ⟨coordinate_isIntegral h27 D S⟩
  have hn : q.comap (nativeCoreMap h27 D w) = ⊥ := by
    apply Ideal.eq_bot_of_comap_eq_bot (R := S.core.A)
    change (q.comap (nativeCoreMap h27 D w)).comap (coordinate h27 D S).toRingHom = ⊥
    exact (nativeCoreMap_contraction h27 D S w q).trans hq
  exact native_generic h27 D w q hn

/-- Every nongeneric actual local point contracts to a closed point of the
SAME global core and has its EXACT stabilizer, derived from original descent. -/
theorem core_stabilizer_nongeneric (q : Ideal (LocalCoreRing D w)) [q.IsMaximal]
    (hq : q.comap (globalCoordinateValue h27 D S w
      (coreCoordinateBaseChange h27 D S w)) ≠ ⊥) :
    (q.comap (globalCoordinateValue h27 D S w
      (coreCoordinateBaseChange h27 D S w))).IsMaximal ∧
    (LocalizedCore D w).mult q = S.core.mult
      (q.comap (globalCoordinateValue h27 D S w
        (coreCoordinateBaseChange h27 D S w))) := by
  have hn : q.comap (nativeCoreMap h27 D w) ≠ ⊥ := by
    intro hz
    apply hq
    rw [← nativeCoreMap_contraction h27 D S w q, hz]
    exact Ideal.comap_bot_of_injective _ (coordinate_injective h27 D S)
  obtain ⟨hm, he⟩ := native_nongeneric h27 D w q hn
  letI := hm
  have hp := coordinate_closedPoint h27 D S (q.comap (nativeCoreMap h27 D w))
  rw [nativeCoreMap_contraction h27 D S w q] at hp
  have hs := S.multiplicities (q.comap (nativeCoreMap h27 D w)) hm
  change (nativeCore h27 D).mult (q.comap (nativeCoreMap h27 D w)) =
    S.core.mult ((q.comap (nativeCoreMap h27 D w)).comap
      (coordinate h27 D S).toRingHom) at hs
  rw [nativeCoreMap_contraction h27 D S w q] at hs
  exact ⟨hp, he.trans hs⟩

end Iut.SourceFaithful.GateBCoreMultiplicityTransport
#print axioms Iut.SourceFaithful.GateBCoreMultiplicityTransport.core_stabilizer_generic
#print axioms Iut.SourceFaithful.GateBCoreMultiplicityTransport.core_stabilizer_nongeneric
