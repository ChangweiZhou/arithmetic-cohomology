import LocalTemperedNativeCoverTempered
import Iut.Anabelian.GenuineEtale
import Iut.Anabelian.Tempered

/-!
# The actual original scheme-cover map on tempered groups

Expose the checked native-cover construction on the original Orbicurve
objects and their original comparison maps. The positive-degree Cover data
are the existing data, not a compatibility premise or replacement model.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open TemperedFundamentalGroups Iut.Anabelian Iut.Anabelian.Genuine

namespace Iut.SourceFaithful.LocalTemperedNativeCoverOriginal

section Transport
variable {k : Type u} [Field k] {G : Type u} [Group G] [TopologicalSpace G]

/-- Transport the ORIGINAL full presentation as a whole, including all scalar
and tower proofs that are part of its affine object. -/
def presentationEquiv
    {q q' : Σ Y : AffineOrbifold k, {f : Y.etalePi1 →* G // Continuous f}}
    (h : q = q') : q.1.canonicalTemperedPi1 ≃ₜ* q'.1.canonicalTemperedPi1 := by
  cases h
  exact ContinuousMulEquiv.refl _

/-- Comparison is preserved under the SAME full presentation equality. This
is proved by equality induction, not supplied as an extra square premise. -/
theorem presentationEquiv_comparison
    {q q' : Σ Y : AffineOrbifold k, {f : Y.etalePi1 →* G // Continuous f}}
    (h : q = q') (a : q.1.canonicalTemperedPi1) :
    q'.2.1 (q'.1.temperedToEtale (canonicalValuationSubring k)
      (presentationEquiv h a)) =
      q.2.1 (q.1.temperedToEtale (canonicalValuationSubring k) a) := by
  cases h
  rfl
end Transport

variable {k : Type u} [Field k] [hchar : CharZero k]
include hchar

/-- Every actual pm=false isogeny cover induces an original continuous open
tempered embedding, with its original genuinePi1Cover comparison derived. -/
theorem exists_originalCoverMap {X Y : Orbicurve k} (c : Orbicurve.Cover X Y)
    (hX : X.pm = false) (hY : Y.pm = false) :
    ∃ f : X.temperedPi1 →* Y.temperedPi1,
      Continuous f ∧ Topology.IsOpenEmbedding f ∧
        ∀ sigma, Y.tempToEtale (f sigma) = genuinePi1Cover c (X.tempToEtale sigma) := by
  cases X with | @mk E hE ell M pm =>
  cases Y with | @mk E' hE' ell' M' pm' =>
  obtain ⟨h, n, hn, hell, hM, hpm⟩ := c
  change E = E' at h
  subst h
  change pm = false at hX
  change pm' = false at hY
  subst pm
  subst pm'
  have hmul : n * ell' = ell := hell
  have hsub : ∀ P ∈ M, n • P ∈ M' := hM
  let X : Orbicurve k := { E := E, level := ell, M := M, pm := false }
  let Y : Orbicurve k := { E := E, level := ell', M := M', pm := false }
  let hx := Orbicurve.temperedPresentation_of_charZero X
  let hy := Orbicurve.temperedPresentation_of_charZero Y
  let ex := presentationEquiv hx
  let ey := presentationEquiv hy
  let N := LocalTemperedNativeCoverTempered.nativeTemperedInclusion E
    (canonicalValuationSubring k) hn hmul hsub
  let f := ey.symm.toMulEquiv.toMonoidHom.comp (N.comp ex.toMulEquiv.toMonoidHom)
  have hN := LocalTemperedNativeCoverTempered.nativeTemperedInclusion_continuous E
    (canonicalValuationSubring k) hn hmul hsub
  have hNo := LocalTemperedNativeCoverTempered.nativeTemperedInclusion_isOpenEmbedding E
    (canonicalValuationSubring k) hn hmul hsub
  refine ⟨f, ey.symm.continuous.comp (hN.comp ex.continuous),
    ey.symm.toHomeomorph.isOpenEmbedding.comp
      (hNo.comp ex.toHomeomorph.isOpenEmbedding), ?_⟩
  intro sigma
  have hxc := presentationEquiv_comparison hx sigma
  have hyc := presentationEquiv_comparison hy (ey.symm (N (ex sigma)))
  change ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false))
      ((orbifold E ell' M' false).temperedToEtale (canonicalValuationSubring k)
        (ey (ey.symm (N (ex sigma))))) =
      Y.tempToEtale (ey.symm (N (ex sigma))) at hyc
  rw [ey.apply_symm_apply] at hyc
  calc
    _ = ((etaleEquiv E ell' M' false).trans (pi1EquivC E ell' M' false))
        ((orbifold E ell' M' false).temperedToEtale (canonicalValuationSubring k)
          (N (ex sigma))) := hyc.symm
    _ = pi1MapC E (((etaleEquiv E ell M false).trans (pi1EquivC E ell M false))
        ((orbifold E ell M false).temperedToEtale (canonicalValuationSubring k)
          (ex sigma))) :=
      LocalTemperedNativeCoverTempered.nativeTemperedInclusion_comparison E
        (canonicalValuationSubring k) hn hmul hsub (ex sigma)
    _ = _ := congrArg (pi1MapC E) hxc

end Iut.SourceFaithful.LocalTemperedNativeCoverOriginal

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverOriginal.presentationEquiv
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverOriginal.presentationEquiv_comparison
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverOriginal.exists_originalCoverMap
