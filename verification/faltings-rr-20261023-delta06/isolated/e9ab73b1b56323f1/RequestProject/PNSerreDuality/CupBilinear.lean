module
public import RequestProject.PNSerreDuality.Multiplication
/-! Linearity in the H0 input of the actual cohomological multiplication. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Geom ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh
  ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
theorem globalSectionMul_add {a b k : ℤ} (hk : a + b = k)
    (s t : Γ(PNTwist R N a, ⊤)) :
    globalSectionMul R N hk (s + t) = globalSectionMul R N hk s + globalSectionMul R N hk t := by
  ext W v
  change PNTwist_mul R N hk W
      ((PNTwist R N a).presheaf.map (homOfLE le_top).op (s + t)) v =
    PNTwist_mul R N hk W ((PNTwist R N a).presheaf.map (homOfLE le_top).op s) v +
      PNTwist_mul R N hk W ((PNTwist R N a).presheaf.map (homOfLE le_top).op t) v
  simp only [map_add, LinearMap.add_apply]
theorem twistCup0_add {a b k : ℤ} (hk : a + b = k) (q : ℕ)
    (x x' : HR (pnBase R N) (PNTwist R N a) 0) :
    twistCup0 R N hk q (x + x') = twistCup0 R N hk q x + twistCup0 R N hk q x' := by
  ext y
  change H'map ((SheafOfModules.toSheaf _).map
    (globalSectionMul R N hk (H0AddEquiv (modAb (PNTwist R N a)) ⊤ (x+x')))) q ⊤ y = _
  rw [map_add, globalSectionMul_add, CategoryTheory.Functor.map_add, H'map_add]
  rfl
theorem globalSectionMul_baseAct {a b k : ℤ} (hk : a + b = k)
    (r : R) (s : Γ(PNTwist R N a, ⊤)) :
    (SheafOfModules.toSheaf _).map
      (globalSectionMul R N hk ((baseAct (pnBase R N) (PNTwist R N a) r).val.app (op ⊤) s)) =
      (SheafOfModules.toSheaf _).map (globalSectionMul R N hk s) ≫
        baseAct (pnBase R N) (PNTwist R N k) r := by
  apply Sheaf.hom_ext
  ext W t
  change PNTwist_mul R N hk W.unop
      ((PNTwist R N a).presheaf.map (homOfLE le_top).op
        (baseSec (pnBase R N) ⊤ r • s)) t =
    baseSec (pnBase R N) W.unop r •
      PNTwist_mul R N hk W.unop
        ((PNTwist R N a).presheaf.map (homOfLE le_top).op s) t
  have hs := Scheme.Modules.map_smul (PNTwist R N a) (homOfLE (show W.unop ≤ ⊤ from le_top))
    (baseSec (pnBase R N) ⊤ r) s
  rw [resO_map, resO_baseSec] at hs
  rw [hs, map_smul, LinearMap.smul_apply]
theorem twistCup0_smul {a b k : ℤ} (hk : a + b = k) (q : ℕ)
    (r : R) (x : HR (pnBase R N) (PNTwist R N a) 0) :
    twistCup0 R N hk q (r • x) = r • twistCup0 R N hk q x := by
  ext y
  change H'map ((SheafOfModules.toSheaf _).map
    (globalSectionMul R N hk (H0AddEquiv (modAb (PNTwist R N a)) ⊤
      (x.comp (Abelian.Ext.mk₀ (baseAct (pnBase R N) (PNTwist R N a) r)) (add_zero 0))))) q ⊤ y = _
  rw [H0AddEquiv_comp_mk₀, globalSectionMul_baseAct, H'map_comp]
  rfl
/-- The actual cup product is bilinear over the canonical base ring. -/
def twistCup0Linear {a b k : ℤ} (hk : a + b = k) (q : ℕ) :
    HR (pnBase R N) (PNTwist R N a) 0 →ₗ[R]
      HR (pnBase R N) (PNTwist R N b) q →ₗ[R]
        HR (pnBase R N) (PNTwist R N k) q where
  toFun := twistCup0 R N hk q
  map_add' := twistCup0_add R N hk q
  map_smul' := twistCup0_smul R N hk q
end ArithCoh.PNSerre
