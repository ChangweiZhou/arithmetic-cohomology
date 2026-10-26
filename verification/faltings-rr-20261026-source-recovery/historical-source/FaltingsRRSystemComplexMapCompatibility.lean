module
public import FaltingsRelativeCechComplexCompatibility
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/
/-! Maps of the existing Cech systems induce actual chain maps. -/
@[expose] public section
noncomputable section
open CategoryTheory ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S T : System.{u,v,w} ι R)
structure CechSystemMap where
  app : ∀ I, S.M I →ₗ[R] T.M I
  naturality : ∀ {I J} (h : I ⊆ J) (x : S.M I), app J (S.ρ h x) = T.ρ h (app I x)
namespace CechSystemMap
variable {S T} (f : CechSystemMap S T)
def cochains : S.Cochain →ₗ[R] T.Cochain where
  toFun c I := f.app I (c I)
  map_add' a b := by funext I; exact (f.app I).map_add _ _
  map_smul' r a := by funext I; exact (f.app I).map_smul _ _
theorem comm_d (c : S.Cochain) : f.cochains (S.d c) = T.d (f.cochains c) := by
  classical
  funext I
  simp [cochains, System.d_apply, f.naturality]
def concentrated (n : ℕ) : concentratedCochains S n →ₗ[R] concentratedCochains T n where
  toFun c := ⟨f.cochains c.val, by
    intro I hI
    change f.app I (c.val I) = 0
    rw [c.property I hI, map_zero]⟩
  map_add' a b := Subtype.ext (f.cochains.map_add _ _)
  map_smul' r a := Subtype.ext (f.cochains.map_smul _ _)
def complexMap : systemCechComplex S ⟶ systemCechComplex T :=
  CochainComplex.ofHom _ _ _ _ _ _ (fun q => ModuleCat.ofHom (f.concentrated (q+1)))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact Subtype.ext (f.comm_d c.val).symm)
end CechSystemMap
end ArithCoh.PNSerre
