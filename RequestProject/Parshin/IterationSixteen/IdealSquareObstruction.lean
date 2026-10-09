import RequestProject.Parshin.IterationSixteen.ProjectiveCritical
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen

abbrev NodeAmbient := MvPolynomial (Fin 2) ℤ

/-- Evaluation of the actual shifted chart polynomial, modulo p squared. -/
def nodeJetEvaluation (i : Fin 14) : NodeAmbient →+* ZMod (nodePrime i^2) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => 0)

def nodeJetReduction (i : Fin 14) : ZMod (nodePrime i^2) →+* ZMod (nodePrime i) :=
  ZMod.castHom (dvd_pow_self (nodePrime i) (by decide : (2:ℕ)≠0)) _

def nodeResidueEvaluation (i : Fin 14) : NodeAmbient →+* ZMod (nodePrime i) :=
  (nodeJetReduction i).comp (nodeJetEvaluation i)

/-- The genuine maximal ideal of the listed residual point, in translated
coordinates. It is defined by a residue map, not assumed to be maximal. -/
def nodePointIdeal (i : Fin 14) : Ideal NodeAmbient :=
  RingHom.ker (nodeResidueEvaluation i)

instance nodePointIdeal_maximal (i : Fin 14) : (nodePointIdeal i).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)

def shiftedNodeEquation (i : Fin 14) : NodeAmbient :=
  chartValue i ((nodeFirst i:NodeAmbient)+MvPolynomial.X 0)
    ((nodeSecond i:NodeAmbient)+MvPolynomial.X 1)

theorem node_jet_equation (i : Fin 14) :
    nodeJetEvaluation i (shiftedNodeEquation i)=
      chartValue i (nodeFirst i:ZMod (nodePrime i^2)) (nodeSecond i:ZMod (nodePrime i^2)) := by
  unfold shiftedNodeEquation
  rw [map_chartValue]
  simp [nodeJetEvaluation,MvPolynomial.eval₂_X]

/-- Actual mod-p-squared equation values, rather than a regularity flag. -/
theorem node_jet_nonzero (i : Fin 14) :
    nodeJetEvaluation i (shiftedNodeEquation i)≠0 := by
  rw [node_jet_equation]
  fin_cases i <;> decide

theorem shifted_equation_mem_point (i : Fin 14) :
    shiftedNodeEquation i∈nodePointIdeal i := by
  change nodeJetReduction i (nodeJetEvaluation i (shiftedNodeEquation i))=0
  rw [node_jet_equation,map_chartValue,map_intCast,map_intCast]
  exact (node_modular_certificates i).1

theorem jet_map_point_le (i : Fin 14) :
    Ideal.map (nodeJetEvaluation i) (nodePointIdeal i)≤
      Ideal.span ({(nodePrime i:ZMod (nodePrime i^2))}:Set (ZMod (nodePrime i^2))) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro q hq
  change nodeJetEvaluation i q∈Ideal.span {(nodePrime i:ZMod (nodePrime i^2))}
  change nodeJetReduction i (nodeJetEvaluation i q)=0 at hq
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (nodeJetEvaluation i q)
  rw [← ha,map_intCast] at hq
  obtain ⟨b,hb⟩ := (CharP.intCast_eq_zero_iff (ZMod (nodePrime i)) (nodePrime i) a).mp hq
  apply Ideal.mem_span_singleton.mpr
  refine ⟨(b:ZMod (nodePrime i^2)),?_⟩
  rw [← ha,hb,Int.cast_mul,Int.cast_natCast]

theorem jet_principal_square_zero (i : Fin 14) :
    (Ideal.span ({(nodePrime i:ZMod (nodePrime i^2))}:Set (ZMod (nodePrime i^2))))^2=⊥ := by
  rw [Ideal.span_singleton_pow]
  have hp : (nodePrime i:ZMod (nodePrime i^2))^2=0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero _ _
  simp [hp]

/-- The shifted actual equation belongs to the actual point maximal ideal
but not its square. Regularity of the geometric local hypersurface quotient
is a further theorem; it is not encoded as a hypothesis or conclusion here. -/
theorem shifted_equation_not_point_square (i : Fin 14) :
    shiftedNodeEquation i∉(nodePointIdeal i)^2 := by
  intro hf
  have hle : Ideal.map (nodeJetEvaluation i) ((nodePointIdeal i)^2)≤
      (Ideal.span ({(nodePrime i:ZMod (nodePrime i^2))}:Set (ZMod (nodePrime i^2))))^2 := by
    simp only [pow_two,Ideal.map_mul]
    exact Ideal.mul_mono (jet_map_point_le i) (jet_map_point_le i)
  rw [jet_principal_square_zero] at hle
  have hz := hle (Ideal.mem_map_of_mem (nodeJetEvaluation i) hf)
  exact node_jet_nonzero i (by simpa using hz)

end ArithCoh.Parshin.IterationSixteen
