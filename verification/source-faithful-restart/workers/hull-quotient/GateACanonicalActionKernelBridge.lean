import Iut.SourceFaithful.Algebra.NodeActionKernel
import GateACanonicalActionNode

/-! The returned K1 polynomial-node action is restricted into the SAME original
completed annulus. Completion uniqueness is proved with the existing restricted
series API, so no equivalence of two completion presentations is assumed. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionKernelBridge
open AlgebraicGeometry GateACuspThetaLimit
open GateACanonicalActionNode GateALevelNodeMap GateANodeCuspTheta
namespace K
export GateAKernels.Task1 (NodeRing coeff nx ny lift nodeMap comp_rel nodeMap_comp)
end K
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R)

def toAnnulus : K.NodeRing q →+* annulusAlgebra R I q :=
  K.lift (algebraMap R _) (overlapX R I q) (overlapY R I q)
    (overlapX_mul_overlapY R I q)

@[simp] theorem toAnnulus_coeff (r : R) :
    toAnnulus I q (K.coeff q r) = algebraMap R _ r :=
  GateAKernels.Task1.lift_coeff _ _ _ _ _
@[simp] theorem toAnnulus_x : toAnnulus I q (K.nx q) = overlapX R I q :=
  GateAKernels.Task1.lift_nx _ _ _ _
@[simp] theorem toAnnulus_y : toAnnulus I q (K.ny q) = overlapY R I q :=
  GateAKernels.Task1.lift_ny _ _ _ _

theorem nodeMap_restrict (φ : R →+* R) (hφ : I.map φ ≤ I)
    (a b : R) (hq : φ q = a*b*q) :
    (GateACanonicalActionNode.nodeMap I I φ hφ q q a b hq).comp (toAnnulus I q) =
      (toAnnulus I q).comp (K.nodeMap q φ a b hq.symm) := by
  apply GateAKernels.Task1.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, toAnnulus_coeff,
      GateACanonicalActionNode.nodeMap_constant, GateAKernels.Task1.nodeMap_coeff]
  · simp only [RingHom.comp_apply, toAnnulus_x,
      GateACanonicalActionNode.nodeMap_x, GateAKernels.Task1.nodeMap_nx, map_mul,
      toAnnulus_coeff]
  · simp only [RingHom.comp_apply, toAnnulus_y,
      GateACanonicalActionNode.nodeMap_y, GateAKernels.Task1.nodeMap_ny, map_mul,
      toAnnulus_coeff]

theorem annulus_ext (φ : R →+* R) (hφ : I.map φ ≤ I)
    {F G : annulusAlgebra R I q →+* annulusAlgebra R I q}
    (hF : ∀ r : R, F (algebraMap R _ r) = algebraMap R _ (φ r))
    (hG : ∀ r : R, G (algebraMap R _ r) = algebraMap R _ (φ r))
    (h : F.comp (toAnnulus I q) = G.comp (toAnnulus I q)) : F = G := by
  letI : IsAdicComplete (annulusIdealOfDefinition R I q) (annulusAlgebra R I q) :=
    (annulus_isAdicRing R I q I.fg_of_isNoetherianRing).toIsAdicComplete
  apply Ideal.Quotient.ringHom_ext
  have hF' : ∀ r : R, (F.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap R _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hF r]; rfl
  have hG' : ∀ r : R, (G.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap R _ (φ r) := fun r => by
    rw [RingHom.comp_apply, ← hG r]; rfl
  have cont : ∀ (H : annulusRing R I →+* annulusAlgebra R I q),
      (∀ r : R, H (algebraMap R (annulusRing R I) r) = algebraMap R _ (φ r)) →
      ∀ (m : ℕ) (a : annulusRing R I), a ∈ RestrictedPowerSeries.idealOfDefinition R I 2 ^ m →
        H a ∈ annulusIdealOfDefinition R I q ^ m := by
    intro H hH m a ha
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map] at ha
    rw [annulusIdealOfDefinition_eq]
    exact map_pow_mem _ _ H (map_extension_le I I φ hφ H hH) ha
  refine RestrictedPowerSeries.hom_ext (annulusIdealOfDefinition R I q)
    I.fg_of_isNoetherianRing (cont _ hF') (cont _ hG') (fun r => by rw [hF' r, hG' r]) ?_
  intro i
  fin_cases i
  · change F (overlapX R I q) = G (overlapX R I q)
    have hx := RingHom.congr_fun h (K.nx q)
    simpa only [RingHom.comp_apply, toAnnulus_x] using hx
  · change F (overlapY R I q) = G (overlapY R I q)
    have hy := RingHom.congr_fun h (K.ny q)
    simpa only [RingHom.comp_apply, toAnnulus_y] using hy

theorem completed_nodeMap_comp (φ ψ : R →+* R)
    (hφ : I.map φ ≤ I) (hψ : I.map ψ ≤ I)
    (a b d e : R) (h₁ : φ q = a*b*q) (h₂ : ψ q = d*e*q) :
    (GateACanonicalActionNode.nodeMap I I φ hφ q q a b h₁).comp
        (GateACanonicalActionNode.nodeMap I I ψ hψ q q d e h₂) =
      GateACanonicalActionNode.nodeMap I I (φ.comp ψ)
        (by rw [← Ideal.map_map]; exact (Ideal.map_mono hψ).trans hφ)
        q q (φ d*a) (φ e*b) (K.comp_rel h₁.symm h₂.symm).symm := by
  apply annulus_ext I q (φ.comp ψ)
    (by rw [← Ideal.map_map]; exact (Ideal.map_mono hψ).trans hφ)
  · intro r
    simp only [RingHom.comp_apply, GateACanonicalActionNode.nodeMap_constant]
  · intro r
    exact GateACanonicalActionNode.nodeMap_constant _ _ _ _ _ _ _ _ _ r
  · rw [RingHom.comp_assoc, nodeMap_restrict, ← RingHom.comp_assoc,
      nodeMap_restrict, RingHom.comp_assoc, K.nodeMap_comp, nodeMap_restrict]

end Iut.SourceFaithful.GateACanonicalActionKernelBridge
#print axioms Iut.SourceFaithful.GateACanonicalActionKernelBridge.toAnnulus
#print axioms Iut.SourceFaithful.GateACanonicalActionKernelBridge.nodeMap_restrict
#print axioms Iut.SourceFaithful.GateACanonicalActionKernelBridge.annulus_ext
#print axioms Iut.SourceFaithful.GateACanonicalActionKernelBridge.completed_nodeMap_comp
