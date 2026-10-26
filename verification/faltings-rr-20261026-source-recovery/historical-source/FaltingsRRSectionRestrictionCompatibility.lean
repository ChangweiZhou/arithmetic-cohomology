module
public import RequestProject.BaseLinear.SectionModuleCore
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}} {R : Type v} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : SheafRAction R F)

/-- **(B1)** Restriction of sections is `R`-linear. -/
def rres {W W' : Opens X} (h : W' ≤ W) : RSec ρ W →ₗ[R] RSec ρ W' where
  toFun := sres F h
  map_add' := map_add _
  map_smul' r x := (ρ.smul_naturality h r x).symm

@[simp] lemma rres_apply {W W' : Opens X} (h : W' ≤ W) (x : RSec ρ W) :
    rres ρ h x = sres F h x := rfl

end ArithCoh.SheafCoh
