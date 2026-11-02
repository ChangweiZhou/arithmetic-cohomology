module

public import RequestProject.SerreLambda.IntegralDualDeterminant
public import RequestProject.Curves.PerfectModel

/-!
# Reversal and negative-transpose cone naturality

The ordinary reversed dual is contravariant on actual two-term chain maps.
Homotopies are sent to negative transposes. An actual projective
quasi-isomorphism is upgraded to a homotopy equivalence, so its reversed dual
is proved to be a quasi-isomorphism without assuming the desired conclusion.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open DRR

section ChainMaps
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-- The actual reversed dual of a chain map, with the negative-transpose
complex differential fixed by `dualD`. -/
def dualHom (f : TwoTermHom dP dQ) : TwoTermHom (dualD dQ) (dualD dP) where
  f0 := f.f1.dualMap
  f1 := f.f0.dualMap
  comm := by
    ext φ p
    change -(φ (f.f1 (dP p))) = -(φ (dQ (f.f0 p)))
    rw [f.comm_apply]

@[simp] theorem dualHom_f0 (f : TwoTermHom dP dQ) :
    (dualHom f).f0 = f.f1.dualMap := rfl

@[simp] theorem dualHom_f1 (f : TwoTermHom dP dQ) :
    (dualHom f).f1 = f.f0.dualMap := rfl

@[simp] theorem dualHom_id (d : P0 →ₗ[R] P1) :
    dualHom (TwoTermHom.id d) = TwoTermHom.id (dualD d) := by
  ext φ p <;> rfl

@[simp] theorem dualHom_comp (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS) :
    dualHom (g.comp f) = (dualHom f).comp (dualHom g) := by
  ext φ p <;> rfl

/-- The minus sign on the transposed homotopy is forced by the minus sign on
both reversed differentials. -/
def dualHomotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    TwoTermHomotopy (dualHom f) (dualHom g) where
  h := -H.h.dualMap
  h0 := by
    ext φ q
    change φ (f.f1 q) - φ (g.f1 q) = -(-(φ (dQ (H.h q))))
    rw [← map_sub, H.h1_apply, neg_neg]
  h1 := by
    ext φ p
    change φ (f.f0 p) - φ (g.f0 p) = -(-(φ (H.h (dP p))))
    rw [← map_sub, H.h0_apply, neg_neg]

/-- Reversing an actual homotopy equivalence gives an actual homotopy
equivalence in the opposite direction. -/
def dualHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    TwoTermHomotopyEquiv (dualD dQ) (dualD dP) where
  hom := dualHom e.hom
  inv := dualHom e.inv
  homInvId := by
    simpa only [dualHom_comp, dualHom_id] using dualHomotopy e.invHomId
  invHomId := by
    simpa only [dualHom_comp, dualHom_id] using dualHomotopy e.homInvId

variable [Module.Projective R P1] [Module.Projective R Q0] [Module.Projective R Q1]

/-- A projective two-term quasi-isomorphism has an actual two-sided inverse
up to homotopy. The second inverse equation is deduced from uniqueness of
lifts through the original quasi-isomorphism. -/
def projectiveQuasiIsoHomotopyEquiv (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    TwoTermHomotopyEquiv dP dQ := by
  let u := (exists_lift_of_quasiIso (TwoTermHom.id dQ) f hf).choose
  let H := (exists_lift_of_quasiIso (TwoTermHom.id dQ) f hf).choose_spec.some
  have HH : TwoTermHomotopy (f.comp (u.comp f)) (f.comp (TwoTermHom.id dP)) :=
    H.compRight (e := f)
  exact ⟨f, u, (homotopy_of_comp_homotopy hf (u.comp f) (TwoTermHom.id dP) HH).some, H⟩

@[simp] theorem projectiveQuasiIsoHomotopyEquiv_hom
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    (projectiveQuasiIsoHomotopyEquiv f hf).hom = f := rfl

/-- Dual quasi-isomorphism is a theorem for the actual negative-transpose
chain map, not a hypothesis attached to determinant naturality. -/
theorem dualHom_isQuasiIso (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    IsQuasiIso (dualHom f) := by
  have h := (dualHomotopyEquiv (projectiveQuasiIsoHomotopyEquiv f hf)).isQuasiIso
  simpa only [dualHomotopyEquiv, projectiveQuasiIsoHomotopyEquiv_hom] using h

end ChainMaps

section DualCone
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- Inverse transpose with the order of each product reversed. This is the
linear algebra operation occurring in reversal of a two-term acyclic cone. -/
def reversedDualProd {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (e : (A × B) ≃ₗ[R] C × D) :
    (Module.Dual R B × Module.Dual R A) ≃ₗ[R]
      Module.Dual R D × Module.Dual R C :=
  (LinearEquiv.prodComm R _ _).trans
    ((Module.dualProdDualEquivDual R A B).trans
      (e.symm.dualMap.trans
        ((Module.dualProdDualEquivDual R C D).symm.trans
          (LinearEquiv.prodComm R _ _))))

@[simp] theorem reversedDualProd_fst {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (e : (A × B) ≃ₗ[R] C × D) (φ : Module.Dual R B) (ψ : Module.Dual R A) (d : D) :
    (reversedDualProd e (φ, ψ)).1 d =
      ψ (e.symm (0, d)).1 + φ (e.symm (0, d)).2 := rfl

@[simp] theorem reversedDualProd_snd {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (e : (A × B) ≃ₗ[R] C × D) (φ : Module.Dual R B) (ψ : Module.Dual R A) (c : C) :
    (reversedDualProd e (φ, ψ)).2 c =
      ψ (e.symm (c, 0)).1 + φ (e.symm (c, 0)).2 := rfl

/-- The first coordinate of the inverse ordered cone. Both parts are
retained, since their transposes form the dual integral section. -/
def coneInverseFirst (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : Q0 × P1 →ₗ[R] P0 :=
  LinearMap.fst R P0 Q1 ∘ₗ (orderedIntegralConeSplit f hf s).symm.toLinearMap

@[simp] theorem orderedIntegralConeSplit_symm_snd
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)
    (q : Q0) (p : P1) :
    ((orderedIntegralConeSplit f hf s).symm (q, p)).2 = f.f1 p + dQ q := by
  exact integralConeSplit_symm_snd f hf s (p, q)

/-- The dual cone quotient is split by transposing the original inverse's
first row. This section exists over the integral coefficient ring. -/
def dualConeSection (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : IntegralConeSection (dualHom f) :=
  ⟨((coneInverseFirst f hf s ∘ₗ LinearMap.inl R Q0 P1).dualMap).prod
      ((coneInverseFirst f hf s ∘ₗ LinearMap.inr R Q0 P1).dualMap), by
    ext ψ p
    have hx : coneInverseFirst f hf s (f.f0 p, -dP p) = p := by
      have h := congrArg Prod.fst
        ((orderedIntegralConeSplit f hf s).symm_apply_apply (p, 0))
      simpa [orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
        coneInverseFirst] using h
    change ψ (coneInverseFirst f hf s (f.f0 p, 0)) +
      -(ψ (coneInverseFirst f hf s (0, dP p))) = ψ p
    rw [← sub_eq_add_neg, ← map_sub, ← map_sub]
    simpa using congrArg ψ hx⟩

/-- The complete, integral inverse-transpose cone identity. It includes the
negative-transpose convention and fixes both block orders exactly. -/
theorem orderedIntegralConeSplit_dual
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (hdf : IsQuasiIso (dualHom f))
    (s : IntegralConeSection f) :
    orderedIntegralConeSplit (dualHom f) hdf (dualConeSection f hf s) =
      reversedDualProd (orderedIntegralConeSplit f hf s) := by
  apply LinearEquiv.ext
  rintro ⟨φ, ψ⟩
  apply Prod.ext
  · ext p
    change φ (f.f1 p) + ψ (coneInverseFirst f hf s (0, p)) =
      (reversedDualProd (orderedIntegralConeSplit f hf s) (φ, ψ)).1 p
    rw [reversedDualProd_fst, orderedIntegralConeSplit_symm_snd]
    simp [coneInverseFirst, add_comm]
  · ext q
    change -(-(φ (dQ q))) + ψ (coneInverseFirst f hf s (q, 0)) =
      (reversedDualProd (orderedIntegralConeSplit f hf s) (φ, ψ)).2 q
    rw [reversedDualProd_snd, orderedIntegralConeSplit_symm_snd]
    simp [coneInverseFirst, add_comm]

end DualCone

end ArithCoh.SerreLambda

