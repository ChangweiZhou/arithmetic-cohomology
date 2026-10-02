module
public import RequestProject.BaseLinear.CechNaturality
/-! An explicit orientation reversal changes an extension class by a minus sign.
This is an abstract helper; the concrete P1 resolution comparison is a separate obligation. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace ArithCoh.PNSerre
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
def negateIdentityIso (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X
  hom_inv_id := by simp
  inv_hom_id := by simp
/-- The same short complex with its first map negated. -/
def reverseFirstOrientation (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (-S.f) S.g (by simp)
def reverseFirstOrientationIso (S : ShortComplex C) : S ≅ reverseFirstOrientation S :=
  ShortComplex.isoMk (negateIdentityIso S.X₁) (Iso.refl S.X₂) (Iso.refl S.X₃)
    (by simp [negateIdentityIso, reverseFirstOrientation])
    (by simp [reverseFirstOrientation])
theorem reverseFirstOrientation_extClass (S : ShortComplex C) (hS : S.ShortExact) :
    (ShortComplex.shortExact_of_iso (reverseFirstOrientationIso S) hS).extClass = -hS.extClass := by
  have h := ArithCoh.SheafCoh.extClass_naturality hS
    (ShortComplex.shortExact_of_iso (reverseFirstOrientationIso S) hS)
    (reverseFirstOrientationIso S).hom
  change hS.extClass.comp (Ext.mk₀ (-𝟙 S.X₁)) (add_zero 1) =
    (Ext.mk₀ (𝟙 S.X₃)).comp
      (ShortComplex.shortExact_of_iso (reverseFirstOrientationIso S) hS).extClass (zero_add 1) at h
  simpa only [Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id, Ext.mk₀_id_comp] using h.symm
end ArithCoh.PNSerre
