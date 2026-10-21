/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ActualGaloisFrobenioidModel

/-!
# The original invariant-function model with a large original cover group

Exact selected proof port of Iut/Frobenioid/GaloisModel.lean (LANA, Apache2),
already ported in ActualGaloisFrobenioidModel. Only the unnecessary equality
of the group and coefficient universes is removed: G can be the ORIGINAL
PiX : Type u while the actual closure-rational functions remain Type0.
Original OrbitObj, Model, divisor monoid and every proof argument are retained.
No ULift/shrink/copy of either source group or field is used.
UNVERIFIED draft; no compiler has run for this module.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyWideGaloisModel

open CategoryTheory Iut.Frobenioid

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  (ell : M →+ ℝ) (hell : ∀ (g : G) (m : M), ell (g • m) = ell m)
  (Γ : AddSubgroup ℝ)

/-- Same fixed PREQUOTIENT original rational functions; only universe bounds differ. -/
def fixedSub (B : OrbitObj G) : AddSubgroup M where
  carrier := {x | ell x ∈ Γ ∧ ∀ g ∈ B.H, g • x = x}
  zero_mem' := ⟨by simpa only [map_zero] using Γ.zero_mem, fun _ _ => smul_zero _⟩
  add_mem' hx hy := ⟨by simpa only [map_add] using Γ.add_mem hx.1 hy.1,
    fun g hg => by rw [smul_add, hx.2 g hg, hy.2 g hg]⟩
  neg_mem' hx := ⟨by simpa only [map_neg] using Γ.neg_mem hx.1,
    fun g hg => by rw [smul_neg, hx.2 g hg]⟩

include hell in
theorem fixed_smul_mem {A B : OrbitObj G} (f : A ⟶ B)
    {x : M} (hx : x ∈ fixedSub G ell Γ B) :
    OrbitHom.rep f • x ∈ fixedSub G ell Γ A := by
  refine ⟨by rw [hell]; exact hx.1, fun g hg => ?_⟩
  have hc := OrbitHom.conj_mem f hg
  calc g • OrbitHom.rep f • x =
      OrbitHom.rep f • ((OrbitHom.rep f)⁻¹ * (g * OrbitHom.rep f)) • x := by
        rw [← mul_smul, ← mul_smul, mul_inv_cancel_left, mul_smul]
    _ = OrbitHom.rep f • x := by rw [hx.2 _ hc]

theorem fixed_smul_eq {A : OrbitObj G} {x : M}
    (hx : x ∈ fixedSub G ell Γ A) {g g' : G} (h : g⁻¹ * g' ∈ A.H) :
    g' • x = g • x := by
  calc g' • x = g • (g⁻¹ * g') • x := by rw [← mul_smul, mul_inv_cancel_left]
    _ = g • x := by rw [hx.2 _ h]

/-- Same original all-cover function system with original pullbacks. -/
def functions : GrpOn.{0} (OrbitObj G) where
  obj := fun B => ↥(fixedSub G ell Γ B)
  pb f :=
    { toFun x := ⟨OrbitHom.rep f • x.val, fixed_smul_mem G ell hell Γ f x.property⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' x y := Subtype.ext (smul_add _ x.val y.val) }
  pb_id A x := Subtype.ext (x.property.2 _ (OrbitHom.rep_id_mem A))
  pb_comp f g x := Subtype.ext (by
    change OrbitHom.rep (f ≫ g) • x.val = OrbitHom.rep f • OrbitHom.rep g • x.val
    rw [← mul_smul]
    exact fixed_smul_eq G ell Γ x.property (OrbitHom.rep_comp_mem f g))
  pb_injective f x y h := Subtype.ext (MulAction.injective (OrbitHom.rep f)
    (congrArg Subtype.val h))
  pb_bijective_of_fsm {A B} f hf := by
    refine ⟨fun x y h => Subtype.ext (MulAction.injective (OrbitHom.rep f)
      (congrArg Subtype.val h)), fun y => ?_⟩
    have hinj := (OrbitHom.bijective_of_isFSM hf).1
    set g := OrbitHom.rep f
    have hk : ∀ k ∈ B.H, g * k * g⁻¹ ∈ A.H := fun k hk => by
      have e : f.toFun (QuotientGroup.mk (g * k * g⁻¹)) = f.toFun (QuotientGroup.mk 1) := by
        rw [OrbitHom.apply_mk_of_eq f (OrbitHom.mk_rep f).symm,
          OrbitHom.apply_mk_of_eq f (OrbitHom.mk_rep f).symm, one_mul, inv_mul_cancel_right]
        refine QuotientGroup.eq.mpr ?_
        simp only [g, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact B.H.inv_mem hk
      exact Iut.Frobenioid.mk_eq_one_iff.mp (hinj e)
    refine ⟨⟨g⁻¹ • y.val, ⟨?_, fun k hka => ?_⟩⟩, Subtype.ext ?_⟩
    · rw [hell]
      exact y.property.1
    · calc k • g⁻¹ • y.val = g⁻¹ • (g * k * g⁻¹) • y.val := by
            rw [← mul_smul, ← mul_smul]; group
        _ = g⁻¹ • y.val := by rw [y.property.2 _ (hk k hka)]
    · change g • g⁻¹ • y.val = y.val
      rw [smul_inv_smul]

def divisor : DivHom (functions G ell hell Γ) (constPhi (OrbitObj G) Γ).toGrpOn where
  app _ :=
    { toFun x := ⟨ell x.val, x.property.1⟩
      map_zero' := Subtype.ext (map_zero ell)
      map_add' x y := Subtype.ext (map_add ell x.val y.val) }
  natural f x := Subtype.ext (hell _ x.val)

abbrev model := Model (constPhi (OrbitObj G) Γ) (functions G ell hell Γ)
  (divisor G ell hell Γ)

theorem isFrobenioid : IsFrobenioid
    (Model.toElem (constPhi (OrbitObj G) Γ) (functions G ell hell Γ)
      (divisor G ell hell Γ)) := Model.isFrobenioid

end Iut.SourceFaithful.LocalSourceAssemblyWideGaloisModel

#print axioms Iut.SourceFaithful.LocalSourceAssemblyWideGaloisModel.functions
#print axioms Iut.SourceFaithful.LocalSourceAssemblyWideGaloisModel.isFrobenioid
