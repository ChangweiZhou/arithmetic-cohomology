module

public import RequestProject.DRR.InsertionMaps.ExtensionDeterminant
public import RequestProject.DRR.InsertionMaps.Naturality

/-!
# Comparing genuine integral lift choices over the same ambient sequence

The inputs are an actual quotient-cycle lift and its actual finite extension
block. The integral change map is constructed from exactness, projective
lifting and the original model's full H⁰/H¹ equivalences. No comparison,
cohomology splitting or determinant identity is an input.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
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

/-- Only raw lift data and its original augmentation squares. -/
structure CompatibleLift where
  block : TwoTermH0 dC →ₗ[R] M.P1
  lift : TwoTermH0 dC →ₗ[R] B0
  quotient : E.row0.q ∘ₗ lift = (LinearMap.ker dC).subtype
  square : dB ∘ₗ lift = E.row1.i ∘ₗ M.toC.f1 ∘ₗ block

/-- The preceding geometric construction is a genuine instance of the data. -/
def chosenLift : CompatibleLift E M where
  block := finiteExtension E M
  lift := adjustedLift E M
  quotient := by ext q; exact adjustedLift_quotient E M q
  square := by ext q; exact adjustedLift_d E M q

namespace CompatibleLift
variable {E M} (L T : CompatibleLift E M)

/-- Differential of the finite extension with the supplied actual block. -/
def differential : (M.P0 × TwoTermH0 dC) →ₗ[R] M.P1 :=
  M.d ∘ₗ LinearMap.fst R M.P0 (TwoTermH0 dC) +
    L.block ∘ₗ LinearMap.snd R M.P0 (TwoTermH0 dC)

omit [Module.Projective R (TwoTermH0 dC)] in
@[simp] theorem differential_apply (a : M.P0) (q : TwoTermH0 dC) :
    L.differential (a,q) = M.d a + L.block q := rfl

/-- Original ambient augmentation, without a supplied cohomology map. -/
def toMiddle : TwoTermHom L.differential dB where
  f0 := E.row0.i ∘ₗ M.toC.f0 ∘ₗ LinearMap.fst R M.P0 (TwoTermH0 dC) +
    L.lift ∘ₗ LinearMap.snd R M.P0 (TwoTermH0 dC)
  f1 := E.row1.i ∘ₗ M.toC.f1
  comm := by
    apply LinearMap.ext
    rintro ⟨a,q⟩
    have hi := LinearMap.congr_fun E.square_i (M.toC.f0 a)
    have hl := LinearMap.congr_fun L.square q
    change E.row1.i (dA (M.toC.f0 a)) = dB (E.row0.i (M.toC.f0 a)) at hi
    change dB (L.lift q) = E.row1.i (M.toC.f1 (L.block q)) at hl
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, map_add]
    rw [← hi, M.toC.comm_apply, hl, differential_apply, map_add, map_add]

/-- Construct the integral correction simultaneously on the block and on
the original ambient lift. Full integral H¹ is used, including torsion. -/
theorem correction_exists : ∃ u : TwoTermH0 dC →ₗ[R] M.P0,
    M.d ∘ₗ u = L.block - T.block ∧
      E.row0.i ∘ₗ M.toC.f0 ∘ₗ u = L.lift - T.lift := by
  obtain ⟨k,hk⟩ := exists_lift_range E.row0.i (L.lift - T.lift) (by
    intro q
    apply (E.row0.exact _).mp
    change E.row0.q (L.lift q - T.lift q) = 0
    rw [map_sub, show E.row0.q (L.lift q) = q from LinearMap.congr_fun L.quotient q,
      show E.row0.q (T.lift q) = q from LinearMap.congr_fun T.quotient q, sub_self])
  have hk' (q : TwoTermH0 dC) : E.row0.i (k q) = L.lift q - T.lift q :=
    LinearMap.congr_fun hk q
  have hd (q : TwoTermH0 dC) : dA (k q) = M.toC.f1 ((L.block - T.block) q) := by
    apply E.row1.injective
    rw [square_i_apply E, hk', map_sub]
    change dB (L.lift q) - dB (T.lift q) = E.row1.i (M.toC.f1 (L.block q - T.block q))
    have hL : dB (L.lift q) = E.row1.i (M.toC.f1 (L.block q)) :=
      LinearMap.congr_fun L.square q
    have hT : dB (T.lift q) = E.row1.i (M.toC.f1 (T.block q)) :=
      LinearMap.congr_fun T.square q
    rw [hL,hT,map_sub,map_sub]
  obtain ⟨u,hu⟩ := exists_lift_range M.d (L.block - T.block) (by
    intro q
    apply mem_range_of_mk_eq_zero
    apply M.H1_equiv.injective
    rw [map_zero]
    change M.toC.H1map (Submodule.Quotient.mk ((L.block - T.block) q)) = 0
    rw [TwoTermHom.H1map_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨k q,hd q⟩)
  have hu' (q : TwoTermH0 dC) : M.d (u q) = L.block q - T.block q :=
    LinearMap.congr_fun hu q
  let z : TwoTermH0 dC →ₗ[R] TwoTermH0 dA :=
    (k - M.toC.f0 ∘ₗ u).codRestrict (LinearMap.ker dA) (by
      intro q
      change dA (k q - M.toC.f0 (u q)) = 0
      rw [map_sub, hd, M.toC.comm_apply, hu' q]
      simp)
  let v : TwoTermH0 dC →ₗ[R] M.P0 :=
    (LinearMap.ker M.d).subtype ∘ₗ M.H0_equiv.symm.toLinearMap ∘ₗ z
  have hvd (q : TwoTermH0 dC) : M.d (v q) = 0 := (M.H0_equiv.symm (z q)).2
  have hv (q : TwoTermH0 dC) : M.toC.f0 (v q) = k q - M.toC.f0 (u q) :=
    congrArg Subtype.val (M.H0_equiv.apply_symm_apply (z q))
  refine ⟨u+v,?_,?_⟩
  · ext q
    change M.d (u q + v q) = (L.block - T.block) q
    rw [map_add, hvd, add_zero]; exact hu' q
  · ext q
    change E.row0.i (M.toC.f0 (u q + v q)) = (L.lift - T.lift) q
    rw [map_add, hv, add_sub_cancel]; exact hk' q

/-- This map is obtained from actual integral lift differences, not assumed. -/
def correction : TwoTermH0 dC →ₗ[R] M.P0 :=
  Classical.choose (correction_exists L T)

theorem correction_d (q : TwoTermH0 dC) :
    M.d (correction L T q) = L.block q - T.block q :=
  LinearMap.congr_fun (Classical.choose_spec (correction_exists L T)).1 q

theorem correction_ambient (q : TwoTermH0 dC) :
    E.row0.i (M.toC.f0 (correction L T q)) = L.lift q - T.lift q :=
  LinearMap.congr_fun (Classical.choose_spec (correction_exists L T)).2 q

/-- Actual integral triangular isomorphism comparing the finite extensions. -/
def comparison : TwoTermHom L.differential T.differential where
  f0 := (SerreLambda.upperShear (correction L T)).toLinearMap
  f1 := LinearMap.id
  comm := by
    apply LinearMap.ext
    rintro ⟨a,q⟩
    change M.d (a + correction L T q) + T.block q = M.d a + L.block q
    rw [map_add, correction_d]
    abel

theorem comparison_isQuasiIso : IsQuasiIso (comparison L T) :=
  isQuasiIso_of_bijective _ (SerreLambda.upperShear (correction L T)).bijective
    Function.bijective_id

/-- Both augmentation maps commute strictly over the original ambient complex. -/
theorem comparison_augmentation :
    T.toMiddle.comp (comparison L T) = L.toMiddle := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    rintro ⟨a,q⟩
    change E.row0.i (M.toC.f0 (a + correction L T q)) + T.lift q =
      E.row0.i (M.toC.f0 a) + L.lift q
    rw [map_add, map_add, correction_ambient]
    abel
  · rfl

/-- Quotient projection is literally preserved, not just its rank. -/
theorem comparison_projection (a : M.P0) (q : TwoTermH0 dC) :
    ((comparison L T).f0 (a,q)).2 = q := rfl

/-- The original kernel injection is literally preserved. -/
theorem comparison_injection (a : M.P0) :
    (comparison L T).f0 (a,0) = (a,0) := by
  simp [comparison, SerreLambda.upperShear]

/-- The actual short exact sequence retains the supplied extension block. -/
def finiteSequence : ExactTwoTerm M.d L.differential (quotientDifferential (dC := dC)) where
  row0 := finiteRow0 (dC := dC) M
  row1 := finiteRow1 M
  square_i := by
    apply LinearMap.ext
    intro a
    change M.d a = M.d a + L.block 0
    rw [map_zero,add_zero]
  square_q := by apply LinearMap.ext; intro z; rfl

variable [Subsingleton (TwoTermH1 dC)]

/-- Every genuine compatible lift models the original middle, with full
integral cohomology inherited through the constructed term isomorphism. -/
theorem toMiddle_isQuasiIso : IsQuasiIso L.toMiddle := by
  have hc : IsQuasiIso (chosenLift E M).toMiddle :=
    ExtensionModel.toMiddle_isQuasiIso E M
  have hq := hc.comp (comparison_isQuasiIso L (chosenLift E M))
  rw [comparison_augmentation] at hq
  exact hq

variable [Module.Finite R (TwoTermH0 dC)]

/-- Actual finite model over the original middle complex for any lift choice. -/
def middleModel : FiniteProjectiveModel R dB where
  P0 := M.P0 × TwoTermH0 dC
  P1 := M.P1
  d := L.differential
  toC := L.toMiddle
  quasiIso := L.toMiddle_isQuasiIso

/-- The earlier chosen model is exactly the supplied-data instance. -/
theorem middleModel_chosen : (chosenLift E M).middleModel = ExtensionModel.middleModel E M := rfl

end CompatibleLift
end ArithCoh.DRR.InsertionMaps.ExtensionModel
