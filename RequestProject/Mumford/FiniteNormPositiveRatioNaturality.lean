module

public import RequestProject.Mumford.FiniteNormPositiveCoordinateConjugacy
public import RequestProject.Mumford.FiniteNormPositiveRatioGenerator
public import RequestProject.DRR.PairingMaps.Naturality

/-!
# G1.9 — ACTUAL positive quotient/dual norm naturality from a multiplication square

The original Mumford finite-flat divisor uses the POSITIVE local norm
    ratioFromNormSquare(s) :
       X tensor (Dual Y) ≃ Y tensor (Dual Z),
where X=det(T), Y=det(P), Z=det(B) and s is the already constructed
geometric finite norm square. The existing native theorem
`localNormSquareAlongMultiplication_natural` controls s, but not
its POSITIVE quotient mate. In particular the negative Y^dual and
Z^dual factors cannot be dropped.

This module proves the necessary actual LINEAR MAP naturality, without
postulating a quotient-line comparison, using the earlier genuine
`ratioFromNormSquare_generator` and the cyclic
`tensorDualSelf_linearMap_ext` on the unit-frame tensor line.

Given an ACTUAL multiplication/norm square
  s.trans(congr v v) = (congr u w).trans(s')
between X⊗Z and Y⊗Y, with u:X≃X', v:Y≃Y', w:Z≃Z',
the positive quotient squares commute:
  ratio(s).trans(congr v (w.symm.dualMap))
    = (congr u (v.symm.dualMap)).trans(ratio(s')).

The key is to fix one REAL normalized source frame for the first
multiplication; the second is its transport by the actual maps.
The native squared determinant naturality forces its normalization,
and each positive ratio is then uniquely determined as an integral
R-linear map on the entire rank-one source/target lines.

No arbitrary normalization scalar and no Mumford isomorphism are
provided in the hypotheses. Downstream the original Cartier module
frames are already constructed by genuine `frameBasis` and the
actual geometric multiplication.

This is a source-level proof candidate. No Lean/Lake/Actions/axiom
audit was executed. G1.9 also requires the ORIGINAL outer
common-refinement arrows and their triple-overlap coherence.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section PositiveFunctoriality

variable {R : Type*} [CommRing R]
  {X Y Z X' Y' Z' : Type*}
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Invertible R Y]
  [AddCommGroup Z] [Module R Z] [Module.Invertible R Z]
  [AddCommGroup X'] [Module R X']
  [AddCommGroup Y'] [Module R Y'] [Module.Invertible R Y']
  [AddCommGroup Z'] [Module R Z'] [Module.Invertible R Z']

/-- The actual tensor/dual frame transforms CONTRAVARIANTLY
in its second argument. The underlying equality is checked on
the real induced dual functionals, not on Picard classes. -/
theorem positiveFrameTensor_transport
    (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    (u : X ≃ₗ[R] X') (v : Y ≃ₗ[R] Y') :
    (TensorProduct.congr u v.symm.dualMap)
       (positiveFrameTensor eX eY) =
    positiveFrameTensor (u.symm.trans eX) (v.symm.trans eY) := by
  unfold positiveFrameTensor
  simp only [TensorProduct.congr_tmul]
  congr 1
  · apply u.injective
    simp only [LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply]
  · apply LinearMap.ext
    intro y
    rfl

/-- Equality of R-linear line maps on the ACTUAL normalized
determinant/dual-frame generator implies equality on EVERY
element of the original positive quotient line. This is a
consequence of the prior cyclic tensor-dual source, not an
assumption that rank-one maps agree up to an unspecified scalar. -/
theorem positiveFrameTensor_linearEquiv_ext
    (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    {T : Type*} [AddCommGroup T] [Module R T]
    (f g : (X ⊗[R] Module.Dual R Y) ≃ₗ[R] T)
    (h : f (positiveFrameTensor eX eY) =
      g (positiveFrameTensor eX eY)) : f = g := by
  let q := positiveSourceCoordinates eX eY
  have hq :
      q.symm ((1 : R) ⊗ₜ[R] (LinearMap.id : Module.Dual R R)) =
        positiveFrameTensor eX eY := by
    have hh := positiveSourceCoordinates_frame eX eY
    apply q.injective
    simpa only [LinearEquiv.apply_symm_apply] using hh.symm
  have hmaps := tensorDualSelf_linearMap_ext
    (f.toLinearMap.comp q.symm.toLinearMap)
    (g.toLinearMap.comp q.symm.toLinearMap)
    (by simpa only [LinearMap.comp_apply, hq] using h)
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hmaps (q x)
  simpa only [LinearMap.comp_apply, LinearEquiv.symm_apply_apply]
    using hx

/-- A genuine norm square normalized in old actual frames is
normalized in the TRANSPORTED new frames as well; no new
choice of scalar is permitted. -/
theorem normalizedSquare_transport
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y)
    (s' : X' ⊗[R] Z' ≃ₗ[R] Y' ⊗[R] Y')
    (u : X ≃ₗ[R] X')
    (v : Y ≃ₗ[R] Y')
    (w : Z ≃ₗ[R] Z')
    (hSquare : s.trans (TensorProduct.congr v v) =
      (TensorProduct.congr u w).trans s')
    (eX : X ≃ₗ[R] R)
    (eY : Y ≃ₗ[R] R)
    (eZ : Z ≃ₗ[R] R)
    (hgen : s (eX.symm 1 ⊗ₜ[R] eZ.symm 1) =
      eY.symm 1 ⊗ₜ[R] eY.symm 1) :
    s' ((u.symm.trans eX).symm 1 ⊗ₜ[R]
          (w.symm.trans eZ).symm 1) =
       (v.symm.trans eY).symm 1 ⊗ₜ[R]
          (v.symm.trans eY).symm 1 := by
  have h := LinearEquiv.congr_fun hSquare
      (eX.symm 1 ⊗ₜ[R] eZ.symm 1)
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    hgen] at h
  simpa only [LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply] using h.symm

/-- **FULL positive-norm square naturality**, with BOTH
contravariant dual factors preserved. This is equality of the
ACTUAL integral R-linear quotient-norm equivalences, and
the only geometric compatibility input is the original
multiplication/norm square hSquare. An old genuinely
normalized frame makes the proof noncircular; all new
normalizations are forced by the given map square. -/
theorem ratioFromNormSquare_natural_of_normalizedFrame
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y)
    (s' : X' ⊗[R] Z' ≃ₗ[R] Y' ⊗[R] Y')
    (u : X ≃ₗ[R] X')
    (v : Y ≃ₗ[R] Y')
    (w : Z ≃ₗ[R] Z')
    (hSquare : s.trans (TensorProduct.congr v v) =
      (TensorProduct.congr u w).trans s')
    (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R)
    (eZ : Z ≃ₗ[R] R)
    (hgen : s (eX.symm 1 ⊗ₜ[R] eZ.symm 1) =
      eY.symm 1 ⊗ₜ[R] eY.symm 1) :
    (ratioFromNormSquare s).trans
      (TensorProduct.congr v w.symm.dualMap) =
    (TensorProduct.congr u v.symm.dualMap).trans
      (ratioFromNormSquare s') := by
  let eX' := u.symm.trans eX
  let eY' := v.symm.trans eY
  let eZ' := w.symm.trans eZ
  have hgen' : s' (eX'.symm 1 ⊗ₜ[R] eZ'.symm 1) =
      eY'.symm 1 ⊗ₜ[R] eY'.symm 1 :=
    normalizedSquare_transport s s' u v w hSquare eX eY eZ hgen
  have hnorm :
      ratioFromNormSquare s (positiveFrameTensor eX eY) =
        positiveFrameTensor eY eZ := by
    apply ratioFromNormSquare_generator s
      (eX.symm 1) (eY.symm 1) (eZ.symm 1)
      (eY.dualMap (LinearMap.id : Module.Dual R R))
      (eZ.dualMap (LinearMap.id : Module.Dual R R))
    · exact hgen
    · simp only [LinearEquiv.dualMap_apply,
        LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    · simp only [LinearEquiv.dualMap_apply,
        LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  have hnorm' :
      ratioFromNormSquare s' (positiveFrameTensor eX' eY') =
        positiveFrameTensor eY' eZ' := by
    apply ratioFromNormSquare_generator s'
      (eX'.symm 1) (eY'.symm 1) (eZ'.symm 1)
      (eY'.dualMap (LinearMap.id : Module.Dual R R))
      (eZ'.dualMap (LinearMap.id : Module.Dual R R))
    · exact hgen'
    · simp only [LinearEquiv.dualMap_apply,
        LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    · simp only [LinearEquiv.dualMap_apply,
        LinearMap.id_apply, LinearEquiv.apply_symm_apply]
  apply positiveFrameTensor_linearEquiv_ext eX eY
  simp only [LinearEquiv.trans_apply]
  rw [hnorm,
    positiveFrameTensor_transport eY eZ v w,
    positiveFrameTensor_transport eX eY u v,
    hnorm']

end PositiveFunctoriality

end ArithCoh.Mumford.FiniteNormSquare
