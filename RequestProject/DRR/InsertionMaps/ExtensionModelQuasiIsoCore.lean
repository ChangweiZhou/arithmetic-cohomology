module

public import RequestProject.DRR.InsertionMaps.ExtensionModelCore
public import RequestProject.DRR.AcyclicCokernelSurjectivityCore
public import Mathlib.RingTheory.Finiteness.Prod

/-! Source-only recovery candidate; uncompiled. Original proof bodies are retained with narrow
imports. The full geometric receiver and determinant coherence are not claimed by this cut. -/

/-!
# The compatible finite extension really models the ambient middle complex

The augmentation is proved bijective on its actual kernel and full integral
cokernel by element chases through the original exact rows. Only quotient
H¹ vanishes. Kernel and middle H¹, including integral torsion, are retained.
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

omit [Module.Projective R (TwoTermH0 dC)] in
theorem square_i_apply (a : A0) : E.row1.i (dA a) = dB (E.row0.i a) :=
  LinearMap.congr_fun E.square_i a

omit [Module.Projective R (TwoTermH0 dC)] in
theorem square_q_apply (b : B0) : E.row1.q (dB b) = dC (E.row0.q b) :=
  LinearMap.congr_fun E.square_q b

/-- The actual quotient cycle of a middle cycle. -/
def quotientCycle (b : TwoTermH0 dB) : TwoTermH0 dC :=
  ⟨E.row0.q b, by
    have h := LinearMap.congr_fun E.square_q b
    change E.row1.q (dB b) = dC (E.row0.q b) at h
    rw [b.2, map_zero] at h
    exact h.symm⟩

theorem ambientExtension_boundary (b : TwoTermH0 dB) :
    ambientExtension E (quotientCycle E b) ∈ LinearMap.range dA := by
  have hq : E.row0.q (b - cycleLift E (quotientCycle E b)) = 0 := by
    rw [map_sub, cycleLift_quotient]
    exact sub_self _
  obtain ⟨a, ha⟩ := (E.row0.exact _).mp hq
  have hd : dA a = -ambientExtension E (quotientCycle E b) := by
    apply E.row1.injective
    rw [square_i_apply E a, ha, map_sub, b.2, zero_sub,
      ← ambientExtension_image, map_neg]
  exact ⟨-a, by rw [map_neg, hd, neg_neg]⟩

theorem toMiddle_H0_injective : Function.Injective (toMiddle E M).H0map := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, q⟩, hz⟩ hzero
  have hb : (toMiddle E M).f0 (a,q) = 0 := congrArg Subtype.val hzero
  have hq : q = 0 := by
    apply Subtype.ext
    rw [← toMiddle_quotient E M a q, hb, map_zero]
    rfl
  subst q
  have ha : M.d a = 0 := by
    change differential E M (a,0) = 0 at hz
    simpa only [differential_apply, map_zero, add_zero] using hz
  have h0 : M.toC.H0map ⟨a,ha⟩ = 0 := by
    apply Subtype.ext
    change M.toC.f0 a = 0
    apply E.row0.injective
    simpa only [toMiddle_f0_apply, map_zero, add_zero] using hb
  have h : (⟨a,ha⟩ : TwoTermH0 M.d) = 0 :=
    M.quasiIso.1.1 (h0.trans (map_zero M.toC.H0map).symm)
  have ha0 : a = 0 := congrArg Subtype.val h
  subst a
  rfl

/-- Actual integral surjectivity on cycles; no rank calculation is used. -/
theorem toMiddle_H0_surjective : Function.Surjective (toMiddle E M).H0map := by
  intro b
  let q := quotientCycle E b
  have hq : (Submodule.Quotient.mk (finiteExtension E M q) : TwoTermH1 M.d) = 0 := by
    apply M.H1_equiv.injective
    rw [map_zero, finiteExtension_class]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (ambientExtension_boundary E b)
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
  let z : TwoTermH0 (differential E M) :=
    ⟨(-a,q), by
      change differential E M (-a,q) = 0
      rw [differential_apply, map_neg, ha, neg_add_cancel]⟩
  let image := (toMiddle E M).H0map z
  have hp : E.row0.q ((b : B0) - image) = 0 := by
    rw [map_sub]
    change E.row0.q b - E.row0.q ((toMiddle E M).f0 (-a,q)) = 0
    rw [toMiddle_quotient]
    exact sub_self _
  obtain ⟨a0, ha0⟩ := (E.row0.exact _).mp hp
  have hc : dA a0 = 0 := by
    apply E.row1.injective
    rw [map_zero, square_i_apply E a0, ha0, map_sub, b.2, image.2, sub_self]
  obtain ⟨v, hv⟩ := M.quasiIso.1.2 ⟨a0,hc⟩
  let k : TwoTermH0 (differential E M) :=
    ⟨(v,0), by
      change differential E M (v,0) = 0
      rw [differential_apply, v.2, map_zero, add_zero]⟩
  refine ⟨k + z, Subtype.ext ?_⟩
  have hv0 : M.toC.f0 v = a0 := congrArg Subtype.val hv
  change (toMiddle E M).f0 (((v : M.P0),0) + (-a,q)) = b
  rw [map_add, toMiddle_f0_apply, map_zero, add_zero, hv0, ha0]
  change (b - image : B0) + image = b
  exact sub_add_cancel _ _

theorem toMiddle_H1_injective : Function.Injective (toMiddle E M).H1map := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Submodule.Quotient.induction_on with
  | _ w =>
    rw [TwoTermHom.H1map_mk] at hz
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    let q : TwoTermH0 dC := ⟨E.row0.q b, by
      change dC (E.row0.q b) = 0
      rw [← square_q_apply E b, hb, toMiddle_f1_apply,
        E.row1.exact.apply_apply_eq_zero]⟩
    have hq : E.row0.q (b - adjustedLift E M q) = 0 := by
      rw [map_sub, adjustedLift_quotient]
      exact sub_self _
    obtain ⟨a0,ha0⟩ := (E.row0.exact _).mp hq
    have hd : dA a0 = M.toC.f1 (w - finiteExtension E M q) := by
      apply E.row1.injective
      rw [square_i_apply E a0, ha0, map_sub, hb,
        toMiddle_f1_apply, adjustedLift_d, map_sub, map_sub]
    have hclass : (Submodule.Quotient.mk (w - finiteExtension E M q) : TwoTermH1 M.d) = 0 := by
      apply M.H1_equiv.injective
      rw [map_zero]
      change M.toC.H1map (Submodule.Quotient.mk (w - finiteExtension E M q)) = 0
      rw [TwoTermHom.H1map_mk]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a0,hd⟩
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hclass
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(a,q), by rw [differential_apply, ha, sub_add_cancel]⟩

variable [Subsingleton (TwoTermH1 dC)]

/-- Surjectivity on the entire integral degree-one cokernel, including torsion. -/
theorem toMiddle_H1_surjective : Function.Surjective (toMiddle E M).H1map := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ b1 =>
    obtain ⟨c0,hc0⟩ := AcyclicModel.surjective_of_H1_subsingleton dC (E.row1.q b1)
    obtain ⟨b0,hb0⟩ := E.row0.surjective c0
    have hq : E.row1.q (b1 - dB b0) = 0 := by
      rw [map_sub, square_q_apply E b0, hb0, hc0, sub_self]
    obtain ⟨a1,ha1⟩ := (E.row1.exact _).mp hq
    obtain ⟨v,hv⟩ := M.quasiIso.2.2 (Submodule.Quotient.mk a1)
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [TwoTermHom.H1map_mk] at hv
    have hd : (a1 - M.toC.f1 w) ∈ LinearMap.range dA := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range dA).mkQ (a1 - M.toC.f1 w) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hv.symm
    obtain ⟨a0,ha0⟩ := hd
    have hm : b1 - (toMiddle E M).f1 w ∈ LinearMap.range dB := by
      refine ⟨b0 + E.row0.i a0, ?_⟩
      rw [map_add, ← square_i_apply E a0, ha0, map_sub,
        ha1, toMiddle_f1_apply]
      abel
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    rw [TwoTermHom.H1map_mk]
    apply Eq.symm
    apply sub_eq_zero.mp
    change (LinearMap.range dB).mkQ b1 - (LinearMap.range dB).mkQ ((toMiddle E M).f1 w) = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hm

/-- A genuine quasi-isomorphism to the original middle complex, proved on
the actual cycles and full integral cokernel. -/
theorem toMiddle_isQuasiIso : IsQuasiIso (toMiddle E M) :=
  ⟨⟨toMiddle_H0_injective E M, toMiddle_H0_surjective E M⟩,
    ⟨toMiddle_H1_injective E M, toMiddle_H1_surjective E M⟩⟩

variable [Module.Finite R (TwoTermH0 dC)]

/-- A compatible finite projective model of the original middle complex.
Its off-diagonal block is a lift of the actual connecting class. -/
def middleModel : FiniteProjectiveModel R dB where
  P0 := M.P0 × TwoTermH0 dC
  P1 := M.P1
  d := differential E M
  toC := toMiddle E M
  quasiIso := toMiddle_isQuasiIso E M

end ArithCoh.DRR.InsertionMaps.ExtensionModel
