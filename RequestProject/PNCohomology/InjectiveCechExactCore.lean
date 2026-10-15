module

public import RequestProject.PNCohomology.FlasqueCechRelativeExactCore
public import RequestProject.SheafCohomology.InjectiveFlasqueCore

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
universe u u'
namespace ArithCoh.SheafCech
open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys
variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]
variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **Flasque sheaves are Čech-acyclic in every degree**, on every finite family of opens. -/
theorem flasque_exactAt [Fintype ι] (hF : Flasque F) (O : OpenSys X ι) (q : ℕ) :
    (sys F O).ExactAt q := by
  intro c hc hdc
  obtain ⟨b, hb, -, hdb⟩ := flasque_exact_rel F hF univ O q c hc (fun I h => absurd (subset_univ I) h)
    (fun J _ => by rw [hdc]; rfl)
  exact ⟨b, hb, funext fun J => hdb J (subset_univ J)⟩

/-- **Injective abelian sheaves are Čech-acyclic in every degree.** -/
theorem injective_exactAt [Fintype ι] [Injective F] (O : OpenSys X ι) (q : ℕ) :
    (sys F O).ExactAt q :=
  flasque_exactAt F (fun _ _ h => injective_sres_surjective F h) O q

end ArithCoh.SheafCech
