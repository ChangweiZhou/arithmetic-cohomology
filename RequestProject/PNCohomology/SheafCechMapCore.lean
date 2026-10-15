module

public import RequestProject.PNCohomology.SheafOpenSystemCore

/-! Original degree-zero Čech/sections and coefficient-naturality declarations with narrow imports.
Source-only preparation; uncompiled. No positive-degree, finite-model, signed insertion or full S6 claim. -/

@[expose] public section
noncomputable section

universe u u'
namespace ArithCoh.SheafCech
open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys
variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]
  {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

/-- A sheaf morphism acting on Čech cochains. -/
def mapCochain (φ : F ⟶ G) (O : OpenSys X ι) (c : (sys F O).Cochain) : (sys G O).Cochain :=
  fun I => φ.val.app (op (O.O I)) (c I)

lemma mapCochain_add (φ : F ⟶ G) (O : OpenSys X ι) (c c' : (sys F O).Cochain) :
    mapCochain φ O (c + c') = mapCochain φ O c + mapCochain φ O c' := by
  funext I; exact map_add _ _ _

lemma mapCochain_sub (φ : F ⟶ G) (O : OpenSys X ι) (c c' : (sys F O).Cochain) :
    mapCochain φ O (c - c') = mapCochain φ O c - mapCochain φ O c' := by
  funext I; exact map_sub _ _ _

lemma mapCochain_zero (φ : F ⟶ G) (O : OpenSys X ι) :
    mapCochain φ O (0 : (sys F O).Cochain) = 0 := by
  funext I; exact map_zero _

/-- Sheaf morphisms commute with the Čech differential. -/
theorem d_mapCochain (φ : F ⟶ G) (O : OpenSys X ι) (c : (sys F O).Cochain) :
    (sys G O).d (mapCochain φ O c) = mapCochain φ O ((sys F O).d c) := by
  funext J
  simp only [mapCochain, System.d_apply, map_sum, map_zsmul, sys_ρ]
  refine sum_congr rfl fun i _ => ?_
  rw [sres_naturality]

lemma Conc.mapCochain {φ : F ⟶ G} {O : OpenSys X ι} {n : ℕ} {c : (sys F O).Cochain}
    (hc : (sys F O).Conc n c) : (sys G O).Conc n (mapCochain φ O c) := fun I hI => by
  simp [ArithCoh.SheafCech.mapCochain, hc I hI]

end ArithCoh.SheafCech
