import ActualSurfaceCohomology
import Mathlib.Algebra.Module.Submodule.Equiv
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
namespace ArithCoh.Faltings.ActualRR
private theorem torsion_image {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    (Submodule.torsion R M).map e.toLinearMap = Submodule.torsion R N := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hx
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨a, ?_⟩
    simpa only [Submonoid.smul_def,map_smul,map_zero] using congrArg e ha
  · intro hy
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hy
    refine ⟨e.symm y, (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩, e.apply_symm_apply y⟩
    simpa only [Submonoid.smul_def,map_smul,map_zero] using congrArg e.symm ha

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
/-- Actual H0 torsion transported through the SAME original model map. -/
def actualSurfaceH0TorsionOriginal :
    integralH0Torsion (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0) :=
  (actualSurfaceH0Original C L hL).ofSubmodules _ _
    (torsion_image (actualSurfaceH0Original C L hL))
/-- FULL H1 torsion is preserved,not thrown away by passage to the generic fibre. -/
def actualSurfaceH1TorsionOriginal :
    integralH1Torsion (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1) :=
  (actualSurfaceH1Original C L hL).ofSubmodules _ _
    (torsion_image (actualSurfaceH1Original C L hL))
/-- The exact free-H0 quotient map for original mixed-Haar realization. -/
def actualSurfaceH0FreeOriginal :
    integralH0Free (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
      (HR (baseHom C.f) L 0) ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0) :=
  Submodule.Quotient.equiv _ _ (actualSurfaceH0Original C L hL)
    (torsion_image (actualSurfaceH0Original C L hL))
/-- The exact H1-free quotient map;its torsion carrier remains separately above. -/
def actualSurfaceH1FreeOriginal :
    integralH1Free (actualSurfaceDifferential C L hL) ≃ₗ[𝓞 K]
      (HR (baseHom C.f) L 1) ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1) :=
  Submodule.Quotient.equiv _ _ (actualSurfaceH1Original C L hL)
    (torsion_image (actualSurfaceH1Original C L hL))

theorem actualSurfaceH0Torsion_card_original :
    Nat.card (integralH0Torsion (actualSurfaceDifferential C L hL)) =
      Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) :=
  Nat.card_congr (actualSurfaceH0TorsionOriginal C L hL).toEquiv

theorem actualSurfaceH1Torsion_card_original :
    Nat.card (integralH1Torsion (actualSurfaceDifferential C L hL)) =
      Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) :=
  Nat.card_congr (actualSurfaceH1TorsionOriginal C L hL).toEquiv
end ArithCoh.Faltings.ActualRR
