module
public import RequestProject.Mumford.NodeBranchSwap

/-!
CP2: genuine nodal conormal and alternating-form branch-swap transport.
Work on the original NodeForms, nodeConormal and alt2Frame rather than
a new formal determinant line. This is a source candidate awaiting Lean.
-/
@[expose] public section
noncomputable section
open ArithCoh.Mumford
namespace ArithCoh.Mumford.NodeIntrinsicConormalSwap
variable (R : Type*) [CommRing R] (π : R)
abbrev τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- Semilinear swap on the actual rank-two ambient forms module. -/
def formsSwap (η : NodeForms R π) : NodeForms R π :=
  (formsBasis R π).equivFun.symm
    (fun i => NodeBranchSwap.nodeSwap R π ((formsBasis R π).equivFun η (τ i)))

theorem formsSwap_coord (η : NodeForms R π) (i : Fin 2) :
    (formsBasis R π).equivFun (formsSwap R π η) i =
      NodeBranchSwap.nodeSwap R π ((formsBasis R π).equivFun η (τ i)) := by
  simp only [formsSwap, LinearEquiv.apply_symm_apply]

theorem formsSwap_add (η ξ : NodeForms R π) :
    formsSwap R π (η + ξ) = formsSwap R π η + formsSwap R π ξ := by
  apply (formsBasis R π).equivFun.injective
  funext i
  simp only [formsSwap_coord, map_add, Pi.add_apply]

theorem formsSwap_smul (a : NodeRing R π) (η : NodeForms R π) :
    formsSwap R π (a • η) =
      NodeBranchSwap.nodeSwap R π a • formsSwap R π η := by
  apply (formsBasis R π).equivFun.injective
  funext i
  simp only [formsSwap_coord, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

theorem formsSwap_twice (η : NodeForms R π) :
    formsSwap R π (formsSwap R π η) = η := by
  apply (formsBasis R π).equivFun.injective
  funext i
  simp [formsSwap_coord, τ, Equiv.swap_apply_self,
    NodeBranchSwap.nodeSwap_twice]

theorem formsSwap_basis_zero :
    formsSwap R π ((formsBasis R π) 0) = (formsBasis R π) 1 := by
  apply (formsBasis R π).equivFun.injective
  funext i
  fin_cases i <;> simp [formsSwap_coord, τ, Module.Basis.equivFun_self]

theorem formsSwap_basis_one :
    formsSwap R π ((formsBasis R π) 1) = (formsBasis R π) 0 := by
  apply (formsBasis R π).equivFun.injective
  funext i
  fin_cases i <;> simp [formsSwap_coord, τ, Module.Basis.equivFun_self]

/-- The original conormal element 1 tensor df is invariant. -/
theorem formsSwap_nodeDf : formsSwap R π (nodeDf R π) = nodeDf R π := by
  rw [nodeDf_eq, formsSwap_add, formsSwap_smul, formsSwap_smul,
    formsSwap_basis_zero, formsSwap_basis_one,
    NodeBranchSwap.nodeSwap_x, NodeBranchSwap.nodeSwap_y]
  exact add_comm _ _

theorem formsSwap_mem_conormal (η : NodeForms R π)
    (hη : η ∈ nodeConormal R π) :
    formsSwap R π η ∈ nodeConormal R π := by
  rw [nodeConormal_eq_span, Submodule.mem_span_singleton] at hη
  obtain ⟨a, rfl⟩ := hη
  rw [formsSwap_smul, formsSwap_nodeDf]
  exact (nodeConormal R π).smul_mem _ (nodeDf_mem R π)

/-- Derived semilinear additive equivalence on the genuine conormal kernel. -/
def conormalSwap : nodeConormal R π ≃+ nodeConormal R π where
  toFun k := ⟨formsSwap R π k.1, formsSwap_mem_conormal R π k.1 k.2⟩
  invFun k := ⟨formsSwap R π k.1, formsSwap_mem_conormal R π k.1 k.2⟩
  left_inv k := Subtype.ext (formsSwap_twice R π k.1)
  right_inv k := Subtype.ext (formsSwap_twice R π k.1)
  map_add' k l := Subtype.ext (formsSwap_add R π k.1 l.1)

theorem conormalSwap_smul (a : NodeRing R π) (k : nodeConormal R π) :
    conormalSwap R π (a • k) =
      NodeBranchSwap.nodeSwap R π a • conormalSwap R π k :=
  Subtype.ext (formsSwap_smul R π a k.1)

theorem conormalSwap_generator :
    conormalSwap R π ⟨nodeDf R π, nodeDf_mem R π⟩ =
      ⟨nodeDf R π, nodeDf_mem R π⟩ :=
  Subtype.ext (formsSwap_nodeDf R π)

/-- The original ambient-to-Kähler map commutes with the genuine swap. -/
theorem nodeFormsMap_formsSwap (η : NodeForms R π) :
    nodeFormsMap R π (formsSwap R π η) =
      NodeBranchSwap.kahlerSwap R π (nodeFormsMap R π η) := by
  let b := formsBasis R π
  have hexpand : η = b.repr η 0 • b 0 + b.repr η 1 • b 1 := by
    calc
      η = ∑ i : Fin 2, b.repr η i • b i := (b.sum_repr η).symm
      _ = _ := by rw [Fin.sum_univ_two]
  conv_lhs => rw [hexpand]
  conv_rhs => rw [hexpand]
  simp only [formsSwap_add, formsSwap_smul, formsSwap_basis_zero,
    formsSwap_basis_one, map_add, map_smul,
    NodeBranchSwap.kahlerSwap_smul,
    nodeFormsMap_formsBasis_zero, nodeFormsMap_formsBasis_one,
    NodeBranchSwap.kahlerSwap_dx, NodeBranchSwap.kahlerSwap_dy]
  simp only [b, formsSwap_basis_zero, formsSwap_basis_one,
    nodeFormsMap_formsBasis_zero, nodeFormsMap_formsBasis_one,
    NodeBranchSwap.kahlerSwap_dx, NodeBranchSwap.kahlerSwap_dy]

theorem canonicalMap_formsSwap (hπ : ∀ r : R, π * r = 0 → r = 0)
    (η : NodeForms R π) :
    NodeBranchSwap.omegaSwap R π hπ
        (nodeCanonicalMap R π (nodeFormsMap R π η)) =
      nodeCanonicalMap R π (nodeFormsMap R π (formsSwap R π η)) := by
  rw [nodeFormsMap_formsSwap]
  exact NodeBranchSwap.nodeCanonicalMap_swap R π hπ (nodeFormsMap R π η)

private theorem ambientDet_two (η ξ : NodeForms R π) :
    (formsBasis R π).det ![η, ξ] =
      (formsBasis R π).repr η 0 * (formsBasis R π).repr ξ 1 -
        (formsBasis R π).repr η 1 * (formsBasis R π).repr ξ 0 := by
  simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]
  ring

theorem formsSwap_repr_zero (η : NodeForms R π) :
    (formsBasis R π).repr (formsSwap R π η) 0 =
      NodeBranchSwap.nodeSwap R π ((formsBasis R π).repr η 1) := by
  simpa only [Module.Basis.equivFun_apply, τ, Equiv.swap_apply_left] using
    (formsSwap_coord R π η (0 : Fin 2))

theorem formsSwap_repr_one (η : NodeForms R π) :
    (formsBasis R π).repr (formsSwap R π η) 1 =
      NodeBranchSwap.nodeSwap R π ((formsBasis R π).repr η 0) := by
  simpa only [Module.Basis.equivFun_apply, τ, Equiv.swap_apply_right] using
    (formsSwap_coord R π η (1 : Fin 2))

/-- Genuine determinant covariance on arbitrary original ambient forms. -/
theorem formsSwap_ambientDet_all (η ξ : NodeForms R π) :
    (formsBasis R π).det ![formsSwap R π η, formsSwap R π ξ] =
      -NodeBranchSwap.nodeSwap R π ((formsBasis R π).det ![η, ξ]) := by
  rw [ambientDet_two R π (formsSwap R π η) (formsSwap R π ξ),
      ambientDet_two R π η ξ]
  simp only [formsSwap_repr_zero, formsSwap_repr_one]
  rw [map_sub, map_mul, map_mul]
  ring

/-- Induced action on the original alternating-two-form module. -/
noncomputable def alternatingSwap
    (α : Alt2 (NodeRing R π) (NodeForms R π)) :
    Alt2 (NodeRing R π) (NodeForms R π) :=
  (alt2Frame (formsBasis R π)).symm
    (-NodeBranchSwap.nodeSwap R π (alt2Frame (formsBasis R π) α))

theorem alternatingSwap_frame
    (α : Alt2 (NodeRing R π) (NodeForms R π)) :
    alt2Frame (formsBasis R π) (alternatingSwap R π α) =
      -NodeBranchSwap.nodeSwap R π (alt2Frame (formsBasis R π) α) := by
  simp only [alternatingSwap, LinearEquiv.apply_symm_apply]

/-- Equals intrinsic evaluation on every alternating form and pair. -/
theorem alternatingSwap_apply
    (α : Alt2 (NodeRing R π) (NodeForms R π))
    (η ξ : NodeForms R π) :
    (alternatingSwap R π α) ![η, ξ] =
      NodeBranchSwap.nodeSwap R π
        (α ![formsSwap R π η, formsSwap R π ξ]) := by
  let b := formsBasis R π
  have hAlpha (v w : NodeForms R π) :
      α ![v, w] = (alt2Frame b α) * b.det ![v, w] := by
    have h := congrArg
      (fun (f : Alt2 (NodeRing R π) (NodeForms R π)) => f ![v, w])
      (α.eq_smul_basis_det b)
    simpa only [alt2Frame, AlternatingMap.smul_apply, smul_eq_mul] using h
  calc
    (alternatingSwap R π α) ![η, ξ] =
        (-NodeBranchSwap.nodeSwap R π (alt2Frame b α)) *
          b.det ![η, ξ] := by
            simp only [alternatingSwap, alt2Frame_symm_apply,
              AlternatingMap.smul_apply, smul_eq_mul]
            rfl
    _ = NodeBranchSwap.nodeSwap R π
          (α ![formsSwap R π η, formsSwap R π ξ]) := by
      rw [hAlpha, formsSwap_ambientDet_all]
      simp only [map_mul, map_neg, NodeBranchSwap.nodeSwap_twice]
      ring

theorem alternatingSwap_twice
    (α : Alt2 (NodeRing R π) (NodeForms R π)) :
    alternatingSwap R π (alternatingSwap R π α) = α := by
  apply (alt2Frame (formsBasis R π)).injective
  simp only [alternatingSwap_frame, map_neg,
    NodeBranchSwap.nodeSwap_twice, neg_neg]

theorem alternatingSwap_basisDet :
    alternatingSwap R π (formsBasis R π).det =
      - (formsBasis R π).det := by
  apply (alt2Frame (formsBasis R π)).injective
  simp only [alternatingSwap_frame, map_neg]
  simp [alt2Frame, Module.Basis.det_self]

/-- The two original adjunction factors have characters +1 and -1. -/
theorem intrinsicAdjunctionGenerators :
    conormalSwap R π ⟨nodeDf R π, nodeDf_mem R π⟩ =
      ⟨nodeDf R π, nodeDf_mem R π⟩ ∧
      alternatingSwap R π (formsBasis R π).det =
        - (formsBasis R π).det :=
  ⟨conormalSwap_generator R π, alternatingSwap_basisDet R π⟩
end ArithCoh.Mumford.NodeIntrinsicConormalSwap
