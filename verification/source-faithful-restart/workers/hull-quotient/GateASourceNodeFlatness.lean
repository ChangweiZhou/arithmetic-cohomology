import GateASourceNodeThicknessBridge
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Stability

/-! SOURCE ONLY. Honest base-change route from the checked algebraic node to
flatness of the literal restricted-series annulus. No completion equivalence,
formal Pic theorem or full radical-ring Noetherianity is assumed. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum Algebra.TensorProduct
universe u
namespace Iut.SourceFaithful.GateASourceNodeFlatness
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)
private abbrev S := MvPolynomial (Fin 2) R
private abbrev B := GateAKernels.NodeThickness.NodeChart q
private abbrev H := annulusRing R I

private theorem annulusIdeal_eq_map :
    annulusIdeal R I q = (GateAKernels.NodeThickness.nodeIdeal q).map
      (algebraMap (S R) (H R I)) := by
  rw [GateAKernels.NodeThickness.nodeIdeal, Ideal.map_span]
  simp only [Set.image_singleton]
  congr 1
  congr 1
  simp only [map_sub, map_mul, annulusRel, annulusX, annulusY,
    AdicCompletion.algebraMap_apply]
  rw [← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply R (S R) (H R I)]

/-- Canonical tensor quotient presentation of the SAME actual annulus.
The polynomial map and the period q are unchanged. -/
def nodeTensorAnnulus : (B R q) ⊗[S R] (H R I) ≃ₐ[S R] annulusAlgebra R I q := by
  let e := Algebra.TensorProduct.lid (S R) (H R I)
  refine (Algebra.TensorProduct.quotientTensorEquiv (R := S R)
    (S R) (H R I) (S R) (GateAKernels.NodeThickness.nodeIdeal q)).trans
    (Ideal.quotientEquivAlg _ _ e ?_)
  rw [Ideal.map_map]
  have he : e.toRingHom.comp (algebraMap (S R) ((S R) ⊗[S R] (H R I))) =
      algebraMap (S R) (H R I) := by
    ext s
    simp [e]
  rw [he]
  exact annulusIdeal_eq_map R I q

private theorem algebraicNode_flat_dedekind [IsDedekindDomain R] (hq : q ≠ 0) :
    Module.Flat R (B R q) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro a ha
  rw [Submodule.mem_torsion_iff] at ha
  obtain ⟨⟨r, hr⟩, hra⟩ := ha
  exact (Submodule.mem_bot R).mpr
    (GateAKernels.NodeThickness.nodeChart_smul_eq_zero (q := q) hq
      (nonZeroDivisors.ne_zero hr) hra)

/-- Actual completed annulus flatness, via algebraic-node flatness and
flat Noetherian completion, not by assuming the desired formal conclusion.
Dedekind suffices: no PID or local normalization instance is manufactured. -/
theorem actualAnnulus_flat [IsDedekindDomain R] (hq : q ≠ 0) :
    Module.Flat R (annulusAlgebra R I q) := by
  letI : Module.Flat R (B R q) := algebraicNode_flat_dedekind R q hq
  letI : Module.Flat (S R) (H R I) :=
    AdicCompletion.flat_of_isNoetherian
      (I.map (algebraMap R (MvPolynomial (Fin 2) R)))
  letI : Module.Flat (B R q) ((B R q) ⊗[S R] (H R I)) := inferInstance
  letI : Module.Flat R ((B R q) ⊗[S R] (H R I)) :=
    Module.Flat.trans R (B R q) _
  exact Module.Flat.of_linearEquiv
    ((nodeTensorAnnulus R I q).symm.toLinearEquiv.restrictScalars R)
end Iut.SourceFaithful.GateASourceNodeFlatness
#print axioms Iut.SourceFaithful.GateASourceNodeFlatness.nodeTensorAnnulus
#print axioms Iut.SourceFaithful.GateASourceNodeFlatness.actualAnnulus_flat
