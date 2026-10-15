module

public import RequestProject.PNCohomology.SheafOpenSystemCore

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

/-- `F` is flasque: all restriction maps are surjective. -/
def Flasque : Prop := ∀ (W W' : Opens X) (h : W' ≤ W), Function.Surjective (sres F h)


/-! ### Standard open systems and cochain maps -/

/-- The open system `I ↦ V ⊓ ⋂_{i ∈ I} W i` of a family of opens (`O ∅ = V ⊓ ⊤`). -/
def stdSys (V : Opens X) (W : ι → Opens X) : OpenSys X ι where
  O I := V ⊓ I.inf W
  union I J := by
    rw [inf_union]
    apply le_antisymm
    · exact le_inf (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_right)
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

lemma stdSys_O (V : Opens X) (W : ι → Opens X) (I : Finset ι) :
    (stdSys V W).O I = V ⊓ I.inf W := rfl

lemma stdSys_le_left (V : Opens X) (W : ι → Opens X) (I : Finset ι) :
    (stdSys V W).O I ≤ V := inf_le_left

lemma stdSys_le (V : Opens X) (W : ι → Opens X) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    (stdSys V W).O I ≤ W k :=
  inf_le_right.trans (Finset.inf_le hk)

end ArithCoh.SheafCech
