module
public import RequestProject.PNSerreDuality.Multiplication
/-! In degree zero the actual cup product is genuine multiplication of global sections. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
theorem h0_twistCup0_sections {a b k : ℤ} (hk : a + b = k)
    (x : HR (pnBase R N) (PNTwist R N a) 0)
    (y : HR (pnBase R N) (PNTwist R N b) 0) :
    H0AddEquiv (modAb (PNTwist R N k)) ⊤ (twistCup0 R N hk 0 x y) =
      PNTwist_mul R N hk ⊤ (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x)
        (H0AddEquiv (modAb (PNTwist R N b)) ⊤ y) := by
  change H0AddEquiv (modAb (PNTwist R N k)) ⊤
    (y.comp (Abelian.Ext.mk₀ ((SheafOfModules.toSheaf _).map
      (globalSectionMul R N hk (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x)))) (add_zero 0)) = _
  rw [H0AddEquiv_comp_mk₀]
  change PNTwist_mul R N hk ⊤
    (twistRes a le_top (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x)) _ = _
  rw [twistRes_refl]
end ArithCoh.PNSerre
