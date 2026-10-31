module

public import RequestProject.DRR.InsertionMaps.ExactTwoTermCore
public import RequestProject.BaseLinear.FiniteProjectiveModelCore
public import RequestProject.Arith.ProjectiveRangeLiftingCore
public import Mathlib.Tactic.Abel

/-! Source-only recovery candidate; uncompiled. Original proof bodies are retained with narrow
imports. The full geometric receiver and determinant coherence are not claimed by this cut. -/

/-!
# Compatible finite extension models with the full connecting class

For an actual degreewise exact ambient two-term sequence, replace the kernel
by a genuine finite projective model and the quotient by its actual H⁰
cycles. Integral projective lifting constructs the off-diagonal differential
and a genuine map to the original middle complex. The actual full cokernel
class is retained; no vanishing of the kernel or middle H¹ is imposed.
-/

@[expose] public section
noncomputable section
universe u

namespace ArithCoh.DRR.InsertionMaps.ExtensionModel

variable {R : Type u} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]

/-- Lift the actual quotient cycles integrally through the ambient row. -/
def cycleLift : TwoTermH0 dC →ₗ[R] B0 :=
  Classical.choose (Module.projective_lifting_property E.row0.q
    (LinearMap.ker dC).subtype E.row0.surjective)

theorem cycleLift_quotient (q : TwoTermH0 dC) :
    E.row0.q (cycleLift E q) = q :=
  LinearMap.congr_fun (Classical.choose_spec (Module.projective_lifting_property E.row0.q
    (LinearMap.ker dC).subtype E.row0.surjective)) q

theorem ambientExtension_exists : ∃ l : TwoTermH0 dC →ₗ[R] A1,
    E.row1.i ∘ₗ l = dB ∘ₗ cycleLift E := by
  apply exists_lift_range
  intro q
  apply (E.row1.exact _).mp
  have h := LinearMap.congr_fun E.square_q (cycleLift E q)
  change E.row1.q (dB (cycleLift E q)) = dC (E.row0.q (cycleLift E q)) at h
  change E.row1.q (dB (cycleLift E q)) = 0
  rw [h, cycleLift_quotient]
  exact q.2

/-- The actual ambient extension block, prior to replacing the kernel model. -/
def ambientExtension : TwoTermH0 dC →ₗ[R] A1 :=
  Classical.choose (ambientExtension_exists E)

theorem ambientExtension_image (q : TwoTermH0 dC) :
    E.row1.i (ambientExtension E q) = dB (cycleLift E q) :=
  LinearMap.congr_fun (Classical.choose_spec (ambientExtension_exists E)) q

/-- Lift its class in the full integral cokernel of the finite kernel model. -/
def finiteExtension : TwoTermH0 dC →ₗ[R] M.P1 :=
  Classical.choose (Module.projective_lifting_property (LinearMap.range M.d).mkQ
    (M.H1_equiv.symm.toLinearMap ∘ₗ (LinearMap.range dA).mkQ ∘ₗ ambientExtension E)
    (Submodule.mkQ_surjective _))

theorem finiteExtension_class (q : TwoTermH0 dC) :
    M.H1_equiv (Submodule.Quotient.mk (finiteExtension E M q)) =
      (Submodule.Quotient.mk (ambientExtension E q) : TwoTermH1 dA) := by
  have h := LinearMap.congr_fun (Classical.choose_spec
    (Module.projective_lifting_property (LinearMap.range M.d).mkQ
      (M.H1_equiv.symm.toLinearMap ∘ₗ (LinearMap.range dA).mkQ ∘ₗ ambientExtension E)
      (Submodule.mkQ_surjective _))) q
  change Submodule.Quotient.mk (finiteExtension E M q) =
    M.H1_equiv.symm (Submodule.Quotient.mk (ambientExtension E q)) at h
  rw [h, LinearEquiv.apply_symm_apply]

theorem correction_exists : ∃ k : TwoTermH0 dC →ₗ[R] A0,
    dA ∘ₗ k = ambientExtension E - M.toC.f1 ∘ₗ finiteExtension E M := by
  apply exists_lift_range
  intro q
  apply mem_range_of_mk_eq_zero
  change (LinearMap.range dA).mkQ
    (ambientExtension E q - M.toC.f1 (finiteExtension E M q)) = 0
  rw [map_sub]
  apply sub_eq_zero.mpr
  have h := finiteExtension_class E M q
  change M.toC.H1map (Submodule.Quotient.mk (finiteExtension E M q)) = _ at h
  rw [TwoTermHom.H1map_mk] at h
  exact h.symm

/-- This integral boundary correction makes the original augmentation commute. -/
def correction : TwoTermH0 dC →ₗ[R] A0 :=
  Classical.choose (correction_exists E M)

theorem correction_d (q : TwoTermH0 dC) :
    dA (correction E M q) = ambientExtension E q - M.toC.f1 (finiteExtension E M q) :=
  LinearMap.congr_fun (Classical.choose_spec (correction_exists E M)) q

def adjustedLift : TwoTermH0 dC →ₗ[R] B0 :=
  cycleLift E - E.row0.i ∘ₗ correction E M

theorem adjustedLift_quotient (q : TwoTermH0 dC) :
    E.row0.q (adjustedLift E M q) = q := by
  change E.row0.q (cycleLift E q - E.row0.i (correction E M q)) = q
  rw [map_sub, cycleLift_quotient, E.row0.exact.apply_apply_eq_zero, sub_zero]

theorem adjustedLift_d (q : TwoTermH0 dC) :
    dB (adjustedLift E M q) = E.row1.i (M.toC.f1 (finiteExtension E M q)) := by
  change dB (cycleLift E q - E.row0.i (correction E M q)) = _
  have hi : E.row1.i (dA (correction E M q)) =
      dB (E.row0.i (correction E M q)) :=
    LinearMap.congr_fun E.square_i _
  rw [map_sub, ← ambientExtension_image, ← hi, ← map_sub, correction_d]
  congr 1
  abel

/-- The retained differential is `d_M a + l(q)` over the integral ring. -/
def differential : (M.P0 × TwoTermH0 dC) →ₗ[R] M.P1 :=
  M.d ∘ₗ LinearMap.fst R M.P0 (TwoTermH0 dC) +
    finiteExtension E M ∘ₗ LinearMap.snd R M.P0 (TwoTermH0 dC)

@[simp] theorem differential_apply (a : M.P0) (q : TwoTermH0 dC) :
    differential E M (a, q) = M.d a + finiteExtension E M q := rfl

/-- A genuine chain map to the original middle complex, keeping the actual
ambient injection, quotient cycles and boundary correction. -/
def toMiddle : TwoTermHom (differential E M) dB where
  f0 := (E.row0.i ∘ₗ M.toC.f0 ∘ₗ LinearMap.fst R M.P0 (TwoTermH0 dC)) +
    (adjustedLift E M ∘ₗ LinearMap.snd R M.P0 (TwoTermH0 dC))
  f1 := E.row1.i ∘ₗ M.toC.f1
  comm := by
    apply LinearMap.ext
    rintro ⟨a, q⟩
    change dB (E.row0.i (M.toC.f0 a) + adjustedLift E M q) =
      E.row1.i (M.toC.f1 (M.d a + finiteExtension E M q))
    have hi : E.row1.i (dA (M.toC.f0 a)) = dB (E.row0.i (M.toC.f0 a)) :=
      LinearMap.congr_fun E.square_i _
    rw [map_add, ← hi, M.toC.comm_apply, adjustedLift_d, map_add, map_add]

@[simp] theorem toMiddle_f0_apply (a : M.P0) (q : TwoTermH0 dC) :
    (toMiddle E M).f0 (a,q) = E.row0.i (M.toC.f0 a) + adjustedLift E M q := rfl

@[simp] theorem toMiddle_f1_apply (w : M.P1) :
    (toMiddle E M).f1 w = E.row1.i (M.toC.f1 w) := rfl

theorem toMiddle_quotient (a : M.P0) (q : TwoTermH0 dC) :
    E.row0.q ((toMiddle E M).f0 (a,q)) = q := by
  rw [toMiddle_f0_apply, map_add, E.row0.exact.apply_apply_eq_zero, zero_add,
    adjustedLift_quotient]

end ArithCoh.DRR.InsertionMaps.ExtensionModel
