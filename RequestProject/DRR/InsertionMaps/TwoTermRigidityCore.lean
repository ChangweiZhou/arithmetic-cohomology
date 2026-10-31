module

public import RequestProject.Arith.TwoTermQuasiIsoCore
public import Mathlib.Tactic.Abel

/-! Existing generic original-quotient algebra, isolated from the uncompiled curve attachment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}

/-- Integral two-term rigidity: a genuine H0/H1 quasi-isomorphism
whose map in degree one is BIJECTIVE also has a bijective degree-zero
map. Neither H1 vanishing nor finite freeness is used. -/
theorem TwoTermHom.bijective_f0_of_quasiIso_and_bijective_f1
    (f : TwoTermHom dA dB)
    (hf : IsQuasiIso f)
    (h1 : Function.Bijective f.f1) :
    Function.Bijective f.f0 := by
  constructor
  · intro x y hxy
    have hzero : f.f0 (x-y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hd : dA (x-y) = 0 := by
      apply h1.1
      simp only [← f.comm_apply, hzero, map_zero]
    let z : TwoTermH0 dA := ⟨x-y, by
      change dA (x-y) = 0
      exact hd⟩
    have hz : f.H0map z = 0 := by
      apply Subtype.ext
      exact hzero
    have hz0 : z = 0 := hf.1.1 (by
      simpa only [map_zero] using hz)
    have hsub : x-y = 0 := congrArg Subtype.val hz0
    exact sub_eq_zero.mp hsub
  · intro y
    obtain ⟨b, hb⟩ := h1.2 (dB y)
    have hq : f.H1map (Submodule.Quotient.mk b :
        TwoTermH1 dA) = 0 := by
      rw [TwoTermHom.H1map_mk]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨y, hb.symm⟩
    have hz : (Submodule.Quotient.mk b : TwoTermH1 dA) = 0 :=
      hf.2.1 (by simpa only [map_zero] using hq)
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have hdy : dB (y - f.f0 x) = 0 := by
      rw [map_sub, f.comm_apply, hx, hb, sub_self]
    let z : TwoTermH0 dB := ⟨y-f.f0 x, by
      change dB (y-f.f0 x) = 0
      exact hdy⟩
    obtain ⟨w, hw⟩ := hf.1.2 z
    have hcomp : f.f0 w.1 = y-f.f0 x :=
      congrArg Subtype.val hw
    refine ⟨x+w.1, ?_⟩
    rw [map_add, hcomp]
    abel

end ArithCoh.DRR.InsertionMaps
