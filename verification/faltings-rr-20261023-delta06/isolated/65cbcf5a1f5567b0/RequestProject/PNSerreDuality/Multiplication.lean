module
public import RequestProject.ProjectiveTwists.PNTwistMultiplication
public import RequestProject.PNCohomology.TwistResolution
/-! Genuine twist multiplication induces a morphism on actual derived cohomology. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Geom ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh
  ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
/-- An actual global section gives an actual O-linear multiplication morphism. -/
def globalSectionMul {a b k : ℤ} (hk : a + b = k)
    (s : Γ(PNTwist R N a, ⊤)) : PNTwist R N b ⟶ PNTwist R N k :=
  ⟨{ app := fun W => ModuleCat.ofHom
        (PNTwist_mul R N hk W.unop
          ((PNTwist R N a).presheaf.map (homOfLE le_top).op s))
     naturality := fun {W W'} f => by
       ext t
       change PNTwist_mul R N hk W'.unop
           ((PNTwist R N a).presheaf.map (homOfLE le_top).op s)
           ((PNTwist R N b).presheaf.map f t) =
         (PNTwist R N k).presheaf.map f
           (PNTwist_mul R N hk W.unop
             ((PNTwist R N a).presheaf.map (homOfLE le_top).op s) t)
       have hf : f = (homOfLE f.unop.le).op := Subsingleton.elim _ _
       rw [hf, PNTwist_mul_res]
       congr 1 }⟩
/-- The induced map is linear for the canonical base-ring action in every degree. -/
def globalSectionMulCohomology {a b k : ℤ} (hk : a + b = k)
    (s : Γ(PNTwist R N a, ⊤)) (q : ℕ) :
    HR (pnBase R N) (PNTwist R N b) q →ₗ[R]
      HR (pnBase R N) (PNTwist R N k) q :=
  H'mapR (baseAction (pnBase R N) _) (baseAction (pnBase R N) _)
    ((SheafOfModules.toSheaf _).map (globalSectionMul R N hk s))
    (toSheaf_map_baseAct_comm _ (globalSectionMul R N hk s)) q ⊤
/-- The genuine H0-by-Hq product, using the actual H0/global-section comparison. -/
def twistCup0 {a b k : ℤ} (hk : a + b = k) (q : ℕ)
    (x : HR (pnBase R N) (PNTwist R N a) 0) :
    HR (pnBase R N) (PNTwist R N b) q →ₗ[R]
      HR (pnBase R N) (PNTwist R N k) q :=
  globalSectionMulCohomology R N hk (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x) q
end ArithCoh.PNSerre
