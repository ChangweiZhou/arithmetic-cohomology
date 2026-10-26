import FaltingsRRActualDualBoundaryIndex
import RequestProject.SerreLambda.ArithmeticSerreModelGeometry

/-! The O_K-dual boundary cardinality is transported
through the ORIGINAL finite-model quasi-isomorphisms and original geometric
Serre trace to actual arithmetic sheaf cohomology. No naturality, supported
complex, canonical degree, or torsion-cardinality premise is introduced. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR
open scoped nonZeroDivisors Classical

namespace ArithCoh.Faltings.RiemannRochConstruction

def actualAmbientTorsionEquiv
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (a : M ≃ₗ[R] N) :
    Submodule.torsion R M ≃ₗ[R] Submodule.torsion R N := by
  exact
    { toFun := fun x => ⟨a x.val, by
        obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp x.property
        change (r : R) • x.val = 0 at hr
        apply (Submodule.mem_torsion_iff _).mpr
        refine ⟨r, ?_⟩
        change (r : R) • a x.val = 0
        calc
          (r : R) • a x.val = a ((r : R) • x.val) :=
            (a.map_smul (r : R) x.val).symm
          _ = 0 := by rw [hr, map_zero]⟩
      invFun := fun y => ⟨a.symm y.val, by
        obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp y.property
        change (r : R) • y.val = 0 at hr
        apply (Submodule.mem_torsion_iff _).mpr
        refine ⟨r, ?_⟩
        change (r : R) • a.symm y.val = 0
        calc
          (r : R) • a.symm y.val = a.symm ((r : R) • y.val) :=
            (a.symm.map_smul (r : R) y.val).symm
          _ = 0 := by rw [hr, map_zero]⟩
      left_inv := by intro x; apply Subtype.ext; exact a.symm_apply_apply x.val
      right_inv := by intro y; apply Subtype.ext; exact a.apply_symm_apply y.val
      map_add' := by intro x y; apply Subtype.ext; exact a.map_add x.val y.val
      map_smul' := by intro r x; apply Subtype.ext; exact a.map_smul r x.val }

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The original finite model's H1 augmentation, not a newly chosen comparison. -/
private def actualAmbientModelH1
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve L)) :
    TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 :=
  (LinearEquiv.ofBijective M.toC.H1map M.quasiIso.2).trans
    (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve L hL)

/-- Integral Serre torsion cardinality for the actual ambient line. The trace
is the existing S3B/Ext geometric trace on the two actual common-Cech models.
The equality is deduced over O_K, without restriction to a Z trace dual. -/
theorem actualArithmeticSerreH1Torsion_card :
    Nat.card (Submodule.torsion (𝓞 K)
      (HR (baseHom C.f) (arithmeticSerreTarget C L hL) 1)) =
    Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) := by
  let S := arithmeticSerreTarget C L hL
  let hS := arithmeticSerreTarget_locallyRankOne C L hL
  let M := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let N := commonCechFiniteModel C.toProjectiveFlatRelativeCurve S hS
  let a := arithmeticSerreGeometricModelTrace C L hL M N
  have ha := arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N
  let eN : TwoTermH1 N.d ≃ₗ[𝓞 K] HR (baseHom C.f) S 1 :=
    actualAmbientModelH1 C S hS N
  let eM : TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 :=
    actualAmbientModelH1 C L hL M
  let eD : TwoTermH1 N.d ≃ₗ[𝓞 K] TwoTermH1 (DRR.dualD M.d) :=
    LinearEquiv.ofBijective a.H1map ha.2
  calc
    _ = Nat.card (integralH1Torsion N.d) :=
      (Nat.card_congr (actualAmbientTorsionEquiv eN).toEquiv).symm
    _ = Nat.card (integralH1Torsion (DRR.dualD M.d)) :=
      Nat.card_congr (actualAmbientTorsionEquiv eD).toEquiv
    _ = Nat.card (integralH1Torsion M.d) := actualAmbientDualH1Torsion_card M.d
    _ = _ := Nat.card_congr (actualAmbientTorsionEquiv eM).toEquiv

end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits on the original native index path. -/
#print ArithCoh.Faltings.RiemannRochConstruction.actualAmbientTorsionEquiv
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualAmbientTorsionEquiv
#print ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticSerreH1Torsion_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticSerreH1Torsion_card
