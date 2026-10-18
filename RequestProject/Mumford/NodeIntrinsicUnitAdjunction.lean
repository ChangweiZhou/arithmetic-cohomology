module
public import RequestProject.Mumford.NodeChartKaehlerPullback

/-!
# Local-unit change of the original nodal conormal and adjunction tensor

For x'y'=(u*t)^e and xy=t^e the genuine chart map F satisfies
x'↦s*x, y'↦y, with s=u^e a unit. Its original ambient-forms map sends
(dx',dy') ↦ (s dx,dy); the conormal df' ↦ s df, while the
alternating-two-form det' ↦ s⁻¹ det. On their actual tensor the factors
cancel, and the induced dualizing comparison has coordinate F with no
extra scalar. This file uses the original NodeForms, nodeConormal,
Alt2, tensorFrame, NodeOmega and the prior unitChartNodeAlgHom.

The proofs are local source candidates; no Lean compiler is available.
-/

@[expose] public section
noncomputable section
open ArithCoh.Mumford
open scoped TensorProduct
open ArithCoh.Mumford.NodeChartUnit
open ArithCoh.Mumford.NodeChartKaehlerPullback

namespace ArithCoh.Mumford.NodeIntrinsicUnitAdjunction
variable {R : Type*} [CommRing R]
abbrev newA (u : Rˣ) (t : R) (e : ℕ) := NodeRing R (((u : R) * t) ^ e)
abbrev oldA (t : R) (e : ℕ) := NodeRing R (t ^ e)
abbrev newE (u : Rˣ) (t : R) (e : ℕ) := NodeForms R (((u : R) * t) ^ e)
abbrev oldE (t : R) (e : ℕ) := NodeForms R (t ^ e)
abbrev newK (u : Rˣ) (t : R) (e : ℕ) := nodeConormal R (((u : R) * t) ^ e)
abbrev oldK (t : R) (e : ℕ) := nodeConormal R (t ^ e)
abbrev newAlt (u : Rˣ) (t : R) (e : ℕ) := Alt2 (newA u t e) (newE u t e)
abbrev oldAlt (t : R) (e : ℕ) := Alt2 (oldA t e) (oldE t e)
abbrev newT (u : Rˣ) (t : R) (e : ℕ) := newK u t e ⊗[newA u t e] newAlt u t e
abbrev oldT (t : R) (e : ℕ) := oldK t e ⊗[oldA t e] oldAlt t e
abbrev F (u : Rˣ) (t : R) (e : ℕ) := unitChartNodeAlgHom u t e
abbrev s (u : Rˣ) (t : R) (e : ℕ) : oldA t e :=
  algebraMap R (oldA t e) ((u : R) ^ e)
abbrev sinv (u : Rˣ) (t : R) (e : ℕ) : oldA t e :=
  algebraMap R (oldA t e) (((u⁻¹ : Rˣ) : R) ^ e)

theorem sinv_mul_s (u : Rˣ) (t : R) (e : ℕ) :
    sinv u t e * s u t e = 1 := by
  dsimp [sinv, s]
  rw [← map_mul, ← mul_pow]
  simp

/-- Actual pullback on rank-two ambient forms from x'↦s*x, y'↦y. -/
def formsUnit (u : Rˣ) (t : R) (e : ℕ) (η : newE u t e) : oldE t e :=
  (formsBasis R (t ^ e)).equivFun.symm
    (fun i => if i = 0 then
      s u t e * F u t e ((formsBasis R (((u : R) * t) ^ e)).equivFun η i)
    else F u t e ((formsBasis R (((u : R) * t) ^ e)).equivFun η i))

theorem formsUnit_coord_zero (u : Rˣ) (t : R) (e : ℕ) (η : newE u t e) :
    (formsBasis R (t ^ e)).equivFun (formsUnit u t e η) 0 =
      s u t e * F u t e ((formsBasis R (((u : R) * t) ^ e)).equivFun η 0) := by
  simp [formsUnit]

theorem formsUnit_coord_one (u : Rˣ) (t : R) (e : ℕ) (η : newE u t e) :
    (formsBasis R (t ^ e)).equivFun (formsUnit u t e η) 1 =
      F u t e ((formsBasis R (((u : R) * t) ^ e)).equivFun η 1) := by
  simp [formsUnit]

theorem formsUnit_add (u : Rˣ) (t : R) (e : ℕ) (η ξ : newE u t e) :
    formsUnit u t e (η + ξ) = formsUnit u t e η + formsUnit u t e ξ := by
  apply (formsBasis R (t ^ e)).equivFun.injective
  funext i
  fin_cases i <;> simp [formsUnit, mul_add]

theorem formsUnit_smul (u : Rˣ) (t : R) (e : ℕ)
    (a : newA u t e) (η : newE u t e) :
    formsUnit u t e (a • η) = F u t e a • formsUnit u t e η := by
  apply (formsBasis R (t ^ e)).equivFun.injective
  funext i
  fin_cases i <;> simp [formsUnit, map_mul]
  all_goals ring

theorem formsUnit_basis_zero (u : Rˣ) (t : R) (e : ℕ) :
    formsUnit u t e (formsBasis R (((u : R) * t) ^ e) 0) =
      s u t e • formsBasis R (t ^ e) 0 := by
  apply (formsBasis R (t ^ e)).equivFun.injective
  funext i
  fin_cases i <;> simp [formsUnit, Module.Basis.equivFun_self]

theorem formsUnit_basis_one (u : Rˣ) (t : R) (e : ℕ) :
    formsUnit u t e (formsBasis R (((u : R) * t) ^ e) 1) =
      formsBasis R (t ^ e) 1 := by
  apply (formsBasis R (t ^ e)).equivFun.injective
  funext i
  fin_cases i <;> simp [formsUnit, Module.Basis.equivFun_self]

/-- The ACTUAL conormal generator df' pulls back to s*df. -/
theorem formsUnit_nodeDf (u : Rˣ) (t : R) (e : ℕ) :
    formsUnit u t e (nodeDf R (((u : R) * t) ^ e)) =
      s u t e • nodeDf R (t ^ e) := by
  rw [nodeDf_eq, formsUnit_add, formsUnit_smul, formsUnit_smul,
    formsUnit_basis_zero, formsUnit_basis_one,
    unitChartNodeAlgHom_y, unitChartNodeAlgHom_x]
  rw [nodeDf_eq, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_comm]

/-- The restriction really lands in the ORIGINAL conormal submodule. -/
theorem formsUnit_mem_conormal (u : Rˣ) (t : R) (e : ℕ)
    (η : newE u t e) (hη : η ∈ newK u t e) :
    formsUnit u t e η ∈ oldK t e := by
  have hη' : η ∈ nodeConormal R (((u : R) * t) ^ e) := hη
  rw [nodeConormal_eq_span, Submodule.mem_span_singleton] at hη'
  obtain ⟨a, rfl⟩ := hη'
  rw [formsUnit_smul, formsUnit_nodeDf]
  exact (oldK t e).smul_mem _ ((oldK t e).smul_mem _ (nodeDf_mem R (t ^ e)))

/-- Restriction of the genuine ambient-forms change to original conormal. -/
def conormalUnit (u : Rˣ) (t : R) (e : ℕ) :
    newK u t e →+ oldK t e where
  toFun k := ⟨formsUnit u t e k.1, formsUnit_mem_conormal u t e k.1 k.2⟩
  map_zero' := by
    apply Subtype.ext
    apply (formsBasis R (t ^ e)).equivFun.injective
    funext i
    fin_cases i <;> simp [formsUnit]
  map_add' k l := Subtype.ext (formsUnit_add u t e k.1 l.1)

theorem conormalUnit_smul (u : Rˣ) (t : R) (e : ℕ)
    (a : newA u t e) (k : newK u t e) :
    conormalUnit u t e (a • k) = F u t e a • conormalUnit u t e k :=
  Subtype.ext (formsUnit_smul u t e a k.1)

theorem conormalUnit_generator (u : Rˣ) (t : R) (e : ℕ) :
    conormalUnit u t e ⟨nodeDf R (((u : R) * t) ^ e), nodeDf_mem R _⟩ =
      s u t e • ⟨nodeDf R (t ^ e), nodeDf_mem R _⟩ :=
  Subtype.ext (formsUnit_nodeDf u t e)

/-- True conormal-coordinate change: a df' ↦ s*F(a) df. -/
theorem conormalUnit_frame (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (k : newK u t e) :
    (conormalEquiv hOld).symm (conormalUnit u t e k) =
      s u t e * F u t e ((conormalEquiv hNew).symm k) := by
  let a := (conormalEquiv hNew).symm k
  have hk : k = a • ⟨nodeDf R (((u : R) * t) ^ e), nodeDf_mem R _⟩ := by
    calc
      k = conormalEquiv hNew a := ((conormalEquiv hNew).apply_symm_apply k).symm
      _ = a • conormalEquiv hNew 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      _ = a • ⟨nodeDf R (((u : R) * t) ^ e), nodeDf_mem R _⟩ := by rw [conormalEquiv_one]
  rw [hk, conormalUnit_smul, conormalUnit_generator,
    ← conormalEquiv_one hOld, ← conormalEquiv_one hNew]
  simp only [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]
  ring

/-- Actual alternating-two-form pullback, inverse Jacobian s⁻¹. -/
noncomputable def alternatingUnit (u : Rˣ) (t : R) (e : ℕ)
    (α : newAlt u t e) : oldAlt t e :=
  (alt2Frame (formsBasis R (t ^ e))).symm
    (sinv u t e * F u t e
      (alt2Frame (formsBasis R (((u : R) * t) ^ e)) α))

theorem alternatingUnit_frame (u : Rˣ) (t : R) (e : ℕ)
    (α : newAlt u t e) :
    alt2Frame (formsBasis R (t ^ e)) (alternatingUnit u t e α) =
      sinv u t e * F u t e
        (alt2Frame (formsBasis R (((u : R) * t) ^ e)) α) := by
  simp only [alternatingUnit, LinearEquiv.apply_symm_apply]

theorem alternatingUnit_smul (u : Rˣ) (t : R) (e : ℕ)
    (a : newA u t e) (α : newAlt u t e) :
    alternatingUnit u t e (a • α) =
      F u t e a • alternatingUnit u t e α := by
  apply (alt2Frame (formsBasis R (t ^ e))).injective
  rw [alternatingUnit_frame,
    map_smul (alt2Frame (formsBasis R (((u : R) * t) ^ e))),
    map_smul (alt2Frame (formsBasis R (t ^ e))), alternatingUnit_frame,
    smul_eq_mul, smul_eq_mul, map_mul]
  ring

/-- The original alternating determinant has inverse Jacobian s⁻¹. -/
theorem alternatingUnit_basisDet (u : Rˣ) (t : R) (e : ℕ) :
    alternatingUnit u t e (formsBasis R (((u : R) * t) ^ e)).det =
      sinv u t e • (formsBasis R (t ^ e)).det := by
  apply (alt2Frame (formsBasis R (t ^ e))).injective
  rw [alternatingUnit_frame]
  simp [alt2Frame, Module.Basis.det_self]

/-- Actual tensor-frame scalar on a pure tensor from the original K and Alt2. -/
private theorem tensorFrame_tmul (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (k : nodeConormal R π) (α : Alt2 (NodeRing R π) (NodeForms R π)) :
    tensorFrame hπ (k ⊗ₜ[NodeRing R π] α) =
      (conormalEquiv hπ).symm k * alt2Frame (formsBasis R π) α := by
  simp only [tensorFrame, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- The intrinsic tensor transport, in the original tensorFrame, is F
because the conormal Jacobian s and alternating inverse Jacobian s⁻¹ cancel. -/
noncomputable def tensorUnit (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (z : newT u t e) : oldT t e :=
  (tensorFrame hOld).symm (F u t e (tensorFrame hNew z))

theorem tensorUnit_frame (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (z : newT u t e) :
    tensorFrame hOld (tensorUnit u t e hNew hOld z) =
      F u t e (tensorFrame hNew z) := by
  simp only [tensorUnit, LinearEquiv.apply_symm_apply]

theorem tensorUnit_smul (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (a : newA u t e) (z : newT u t e) :
    tensorUnit u t e hNew hOld (a • z) =
      F u t e a • tensorUnit u t e hNew hOld z := by
  apply (tensorFrame hOld).injective
  rw [tensorUnit_frame, map_smul (tensorFrame hNew),
    map_smul (tensorFrame hOld), tensorUnit_frame,
    smul_eq_mul, smul_eq_mul, map_mul]

/-- On ALL pure tensors the intrinsic transport is exactly the tensor
of the conormal and alternating maps, not a stipulated degree formula. -/
theorem tensorUnit_tmul (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (k : newK u t e) (α : newAlt u t e) :
    tensorUnit u t e hNew hOld (k ⊗ₜ[newA u t e] α) =
      (conormalUnit u t e k) ⊗ₜ[oldA t e] (alternatingUnit u t e α) := by
  apply (tensorFrame hOld).injective
  rw [tensorUnit_frame, tensorFrame_tmul, tensorFrame_tmul,
      conormalUnit_frame u t e hNew hOld, alternatingUnit_frame]
  rw [map_mul]
  have hs : s u t e * sinv u t e = 1 := by
    rw [mul_comm]
    exact sinv_mul_s u t e
  calc
    _ = (F u t e ((conormalEquiv hNew).symm k) *
          F u t e (alt2Frame (formsBasis R (((u : R) * t) ^ e)) α)) *
          (s u t e * sinv u t e) := by rw [hs, mul_one]
    _ = _ := by ring

/-- The canonical adjunction tensor generator has no unit scalar. -/
theorem tensorUnit_generator (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0) :
    tensorUnit u t e hNew hOld ((tensorFrame hNew).symm 1) =
      (tensorFrame hOld).symm 1 := by
  apply (tensorFrame hOld).injective
  rw [tensorUnit_frame]
  simp

/-- Evaluation of an arbitrary original dualizing functional in its
actual tensorFrame; no dimension-one assumption is inserted. -/
private theorem dualEvalFrame (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (φ : NodeOmega R π)
    (z : nodeConormal R π ⊗[NodeRing R π]
      Alt2 (NodeRing R π) (NodeForms R π)) :
    φ z = (tensorFrame hπ z) * (nodeOmegaEquiv hπ φ) := by
  have hz : z = (tensorFrame hπ z) • (tensorFrame hπ).symm 1 := by
    calc
      z = (tensorFrame hπ).symm (tensorFrame hπ z) :=
        ((tensorFrame hπ).symm_apply_apply z).symm
      _ = (tensorFrame hπ z) • (tensorFrame hπ).symm 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hz]
  rw [map_smul, nodeOmegaEquiv_apply, smul_eq_mul, tensorFrame_symm_one]

/-- The pre-existing omegaFramePullback is exactly the evaluation-dual
of this INTRINSIC conormal/alternating tensor map, on every tensor z. -/
theorem omegaFramePullback_dual_evaluation (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (φ : NodeOmega R (((u : R) * t) ^ e))
    (z : newT u t e) :
    (omegaFramePullback u t e hNew hOld φ)
        (tensorUnit u t e hNew hOld z) = F u t e (φ z) := by
  rw [dualEvalFrame (t ^ e) hOld,
    tensorUnit_frame,
    omegaFramePullback_coord,
    dualEvalFrame (((u : R) * t) ^ e) hNew]
  exact (map_mul (F u t e) _ _).symm

/-- On the literal original pure tensors, the dualizing evaluation is
exactly induced by the true conormal and alternating-form pullbacks. -/
theorem omegaFramePullback_dual_tmul (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (φ : NodeOmega R (((u : R) * t) ^ e))
    (k : newK u t e) (α : newAlt u t e) :
    (omegaFramePullback u t e hNew hOld φ)
      ((conormalUnit u t e k) ⊗ₜ[oldA t e] (alternatingUnit u t e α)) =
      F u t e (φ (k ⊗ₜ[newA u t e] α)) := by
  rw [← tensorUnit_tmul]
  exact omegaFramePullback_dual_evaluation u t e hNew hOld φ _

/-- The geometric dualizing comparison is the UNIQUE map with the
intrinsic conormal/alternating tensor evaluation property. No choice of
metric or of a generic determinant-line comparison is involved. -/
theorem omegaFramePullback_unique_of_tensor_evaluation (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (φ : NodeOmega R (((u : R) * t) ^ e))
    (ψ : NodeOmega R (t ^ e))
    (h : ∀ z : newT u t e,
      ψ (tensorUnit u t e hNew hOld z) = F u t e (φ z)) :
    ψ = omegaFramePullback u t e hNew hOld φ := by
  apply (nodeOmegaEquiv hOld).injective
  rw [nodeOmegaEquiv_apply, nodeOmegaEquiv_apply]
  have hgen := h ((tensorFrame hNew).symm 1)
  rw [tensorUnit_generator u t e hNew hOld] at hgen
  have hcanonical := omegaFramePullback_dual_evaluation u t e hNew hOld φ
    ((tensorFrame hNew).symm 1)
  rw [tensorUnit_generator u t e hNew hOld] at hcanonical
  rw [← tensorFrame_symm_one hOld]
  exact hgen.trans hcanonical.symm

/-- The ORIGINAL Kähler-to-dualizing map respects unit changes even
when tested intrinsically against EVERY conormal/alternating tensor. -/
theorem canonicalMap_intrinsic_unit_evaluation (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (η : Ω[newA u t e⁄R]) (z : newT u t e) :
    (nodeCanonicalMap R (t ^ e) (kaehlerUnitPullback u t e η))
        (tensorUnit u t e hNew hOld z) =
      F u t e ((nodeCanonicalMap R (((u : R) * t) ^ e) η) z) := by
  rw [← nodeCanonicalMap_unit_naturality u t e hNew hOld η]
  exact omegaFramePullback_dual_evaluation u t e hNew hOld
    (nodeCanonicalMap R (((u : R) * t) ^ e) η) z

end ArithCoh.Mumford.NodeIntrinsicUnitAdjunction
