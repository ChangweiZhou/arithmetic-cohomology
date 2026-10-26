module
public import FaltingsRRSystemComplexMapCompatibility
public import RequestProject.PNCohomology.SheafCechMapCore
public import FaltingsRRSectionRestrictionCompatibility
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/
/-! Actual base-linear sheaf Cech complexes, with the existing differential unchanged. -/
@[expose] public section
noncomputable section
open CategoryTheory Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
universe u v w
variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
variable {R : Type w} [CommRing R]
variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
variable (ρ : SheafRAction R F) (O : OpenSys X ι)
/-- Use exactly the existing sections and restrictions, with their canonical base action. -/
def baseCechSystem : System.{v,u,w} ι R where
  M I := RSec ρ (O.O I)
  ρ h := rres ρ (O.anti h)
  ρ_id I x := sres_refl F _ x
  ρ_comp h₁ h₂ x := sres_sres F _ _ x
/-- Forgetting base scalars recovers the accepted sheaf Cech differential literally. -/
theorem baseCechSystem_d (c : (baseCechSystem ρ O).Cochain) :
    (baseCechSystem ρ O).d c = (sys F O).d c := rfl
/-- The actual Cech complex, rather than a separately rebuilt resolution. -/
def sheafCechComplex : CochainComplex (ModuleCat.{max v u} R) ℕ :=
  systemCechComplex (baseCechSystem ρ O)
/-- Extension by zero to integer degrees, as required by the total/dual complex API. -/
def sheafCechComplexZ : CochainComplex (ModuleCat.{max v u} R) ℤ :=
  (sheafCechComplex ρ O).extend ComplexShape.embeddingUpNat
variable {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
/-- An actual sheaf map commuting with the base action acts on the existing Cech system. -/
def baseCechSystemMap (σ : SheafRAction R G) (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r) :
    CechSystemMap (baseCechSystem ρ O) (baseCechSystem σ O) where
  app I :=
    { toFun := f.val.app (op (O.O I))
      map_add' := map_add _
      map_smul' := fun r x =>
        congrArg (fun g : F ⟶ G => g.val.app (op (O.O I)) x) (hf r) }
  naturality h x := sres_naturality f (O.anti h) x
/-- The induced morphism is a genuine cochain map. -/
def sheafCechComplexMap (σ : SheafRAction R G) (f : F ⟶ G)
    (hf : ∀ r, ρ.act r ≫ f = f ≫ σ.act r) :
    sheafCechComplex ρ O ⟶ sheafCechComplex σ O :=
  (baseCechSystemMap ρ O σ f hf).complexMap
end ArithCoh.PNSerre
