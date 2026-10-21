import LocalSourceAssemblyNativeHemiRamification
import LocalSourceAssemblyNativeCoreBaseChange

/-! Actual native root-stack critical-point localization on the original
realized cores. The coordinate map is constructed from the original `isoHemi`
and scalar extension. Its entire ideal contraction square and stabilizer
comparison are derived from the checked SAME-x/y ramification theorem.
No critical-point or multiplicity compatibility is an additional input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical

open Iut.Anabelian AffOrbicurve Polynomial
open LocalSourceAssemblyNativeCoreBaseChange LocalSourceAssemblyNativeHemiRamification

section OneCore
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]
local notation "NativeCore" => Genuine.realize E 1 ⊥ true

def polynomialIdeal (q : Ideal (NativeCore).A) : Ideal (Polynomial k) :=
  q.comap (nativeCoordinate E).symm.toRingHom

private theorem polynomialIdeal_back (q : Ideal (NativeCore).A) :
    (polynomialIdeal E q).comap (nativeCoordinate E).toRingHom = q :=
  AffOrbicurve.comap_comap_symm (nativeCoordinate E).toRingEquiv q

instance polynomialIdeal_maximal (q : Ideal (NativeCore).A) [q.IsMaximal] :
    (polynomialIdeal E q).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ (nativeCoordinate E).symm.surjective

theorem polynomialIdeal_maximal_iff (q : Ideal (NativeCore).A) :
    (polynomialIdeal E q).IsMaximal ↔ q.IsMaximal := by
  constructor
  · intro h
    letI := h
    have hm : ((polynomialIdeal E q).comap (nativeCoordinate E).toRingHom).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (nativeCoordinate E).surjective
    rwa [polynomialIdeal_back] at hm
  · intro h
    letI := h
    infer_instance

/-- The actual `isoHemi` coordinate retains the original stabilizer. -/
theorem multiplicity_polynomial (q : Ideal (NativeCore).A) [q.IsMaximal] :
    (NativeCore).mult q = (hemi E).mult (polynomialIdeal E q) := by
  have h := Genuine.ramificationIdxIn_punctured_eq E (polynomialIdeal E q)
  change (hemi E).mult (polynomialIdeal E q) =
    (NativeCore).mult ((polynomialIdeal E q).comap (nativeCoordinate E).toRingHom) at h
  rw [polynomialIdeal_back] at h
  exact h.symm

end OneCore

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [CharZero K]
  (E : WeierstrassCurve k) [E.IsElliptic]
local notation "EK" => E.map (algebraMap k K)
local notation "NativeCore" => Genuine.realize E 1 ⊥ true
local notation "NativeLocalCore" => Genuine.realize EK 1 ⊥ true

/-- The native coordinate-ring localization, on the ORIGINAL realized cores. -/
def nativeMap : (NativeCore).A →+* (NativeLocalCore).A :=
  (nativeCoordinate EK).symm.toRingHom.comp
    ((Polynomial.mapRingHom (algebraMap k K)).comp (nativeCoordinate E).toRingHom)

theorem nativeMap_coordinate (x : (NativeCore).A) :
    nativeCoordinate EK (nativeMap (K := K) E x) =
      (nativeCoordinate E x).map (algebraMap k K) :=
  (nativeCoordinate EK).apply_symm_apply _

/-- The scalar polynomial contraction is the SAME whole native ideal
contraction, not an independently supplied correspondence of points. -/
theorem polynomialIdeal_contraction (q : Ideal (NativeLocalCore).A) :
    (polynomialIdeal EK q).comap (Polynomial.mapRingHom (algebraMap k K)) =
      polynomialIdeal E (q.comap (nativeMap (K := K) E)) := by
  ext P
  change (nativeCoordinate EK).symm (P.map (algebraMap k K)) ∈ q ↔
    (nativeCoordinate EK).symm
      ((nativeCoordinate E ((nativeCoordinate E).symm P)).map (algebraMap k K)) ∈ q
  rw [AlgEquiv.apply_symm_apply]

/-- EVERY actual strict native critical point contracts to a closed strict
critical point of the ORIGINAL global native core. -/
theorem native_critical_contraction (q : Ideal (NativeLocalCore).A) [q.IsMaximal]
    (hq : (NativeLocalCore).mult q ≠ 1) :
    (q.comap (nativeMap (K := K) E)).IsMaximal ∧
      (NativeCore).mult (q.comap (nativeMap (K := K) E)) ≠ 1 := by
  have hp : (nativeLocalHemi (K := K) E).mult (polynomialIdeal EK q) ≠ 1 := by
    change (hemi EK).mult (polynomialIdeal EK q) ≠ 1
    rw [← multiplicity_polynomial]
    exact hq
  have h := LocalSourceAssemblyNativeHemiRamification.native_critical_contraction
    (K := K) E (polynomialIdeal EK q) hp
  rw [polynomialIdeal_contraction] at h
  have hm := (polynomialIdeal_maximal_iff E _).mp h.1
  letI := hm
  exact ⟨hm, fun hz => h.2 ((multiplicity_polynomial E _).symm.trans hz)⟩

end Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical.multiplicity_polynomial
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical.nativeMap_coordinate
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical.polynomialIdeal_contraction
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreCritical.native_critical_contraction
