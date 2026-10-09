module

public import RequestProject.Mumford.DoubleCechFreeResolution
public import RequestProject.Mumford.ProductCechGeometry

/-!
# Positive Ext vanishing for the actual double Čech free terms

The genuine free terms are finite biproducts of free Yoneda sheaves on
nonempty rectangles. Their Ext groups split into the original rectangle
cohomology groups. On an actual affine product atlas, the geometric
acyclicity theorem discharges every positive-degree component.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace Finset
open ArithCoh.SheafCoh ArithCoh.SheafCech

namespace ArithCoh.Mumford.DoubleCechExtAcyclic

open DoubleCechFreeResolution NatBicomplexCoordinates

universe u

section Generic
variable {X : TopCat.{u}} {ι κ : Type u}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ) (F : CechRes.Sh X)

/-- The genuine bidegree term has no positive Ext once its actual rectangle
cohomology vanishes. Both finite-subset cardinalities are positive. -/
theorem freeTerm_ext_eq_zero
    (hacyc : ∀ (I : Finset ι) (J : Finset κ), I.Nonempty → J.Nonempty →
      ∀ j, 0 < j → Subsingleton (F.H' j (rectangle O V I J)))
    (p q j : ℕ) (hj : 0 < j) (x : Ext (freeTerm O V p q) F j) : x = 0 := by
  apply (Ext.biproductAddEquiv (biproduct.isBilimit (freeSummand O V p q)) F j).injective
  rw [map_zero]
  funext t
  have hI : t.2.val.Nonempty := card_pos.mp (by rw [t.2.property]; omega)
  have hJ : t.1.val.Nonempty := card_pos.mp (by rw [t.1.property]; omega)
  haveI := hacyc t.2.val t.1.val hI hJ j hj
  exact Subsingleton.elim (α := F.H' j (rectangle O V t.2.val t.1.val)) _ _

/-- The actual finite diagonal total has no positive Ext, by a second
application of the genuine biproduct Ext equivalence. -/
theorem freeTotal_ext_eq_zero
    (hacyc : ∀ (I : Finset ι) (J : Finset κ), I.Nonempty → J.Nonempty →
      ∀ j, 0 < j → Subsingleton (F.H' j (rectangle O V I J)))
    (p j : ℕ) (hj : 0 < j) (x : Ext (freeTotal O V p) F j) : x = 0 := by
  apply (Ext.biproductAddEquiv (biproduct.isBilimit
    (fun pq : Diagonal p => freeTerm O V pq.val.1 pq.val.2)) F j).injective
  rw [map_zero]
  funext pq
  exact freeTerm_ext_eq_zero O V F hacyc pq.val.1 pq.val.2 j hj _

/-- Precisely the vanishing input consumed by the existing Ext resolution
API when the successor resolution terms are these genuine free totals. -/
theorem freeTotal_ext_acyclic
    (hacyc : ∀ (I : Finset ι) (J : Finset κ), I.Nonempty → J.Nonempty →
      ∀ j, 0 < j → Subsingleton (F.H' j (rectangle O V I J))) :
    ∀ p j, 0 < j → ∀ x : Ext (freeTotal O V p) F j, x = 0 :=
  fun p j hj x => freeTotal_ext_eq_zero O V F hacyc p j hj x

end Generic

open AlgebraicGeometry ArithCoh.Curves ArithCoh.SerreLambda
open ExternalTensorSections

variable {P X Y : Scheme.{0}}

/-- The genuine projection preimages of an original factor Čech open system. -/
def projectionOpenSystem (a : P ⟶ X) (UX : FiniteAffineCover X) [LinearOrder UX.ι] :
    OpenSys P.toTopCat UX.ι where
  O I := a ⁻¹ᵁ (stdSys ⊤ UX.U).O I
  union I J := by
    rw [(stdSys ⊤ UX.U).union, Scheme.Hom.preimage_inf]

variable {R : Type} [CommRing R]
  (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
  (a : P ⟶ X) (b : P ⟶ Y) (h : IsPullback a b f g)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [Fintype UX.ι] [Fintype UY.ι]
  [X.IsSeparated] [Y.IsSeparated]
  (AX : LineBundleAtlas F UX) (AY : LineBundleAtlas G UY)

include h AX AY in
omit [Fintype UX.ι] [Fintype UY.ι] in
/-- Actual geometric acyclicity of the literal projection-system rectangles. -/
theorem externalRectangle_acyclic : ∀ (I : Finset UX.ι) (J : Finset UY.ι),
    I.Nonempty → J.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb (externalSheaf a b F G)).H' j
        (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) I J)) :=
  ProductCechGeometry.rectangle_acyclic f g a b h F G UX UY AX AY

include h AX AY in
/-- No cohomology or Ext vanishing premise remains: the actual affine
rectangle atlas supplies the positive Ext vanishing of every free total. -/
theorem external_freeTotal_ext_acyclic :
    ∀ p j, 0 < j → ∀ x : Ext
      (freeTotal (projectionOpenSystem a UX) (projectionOpenSystem b UY) p)
      (modAb (externalSheaf a b F G)) j, x = 0 :=
  freeTotal_ext_acyclic (projectionOpenSystem a UX) (projectionOpenSystem b UY)
    (modAb (externalSheaf a b F G)) (externalRectangle_acyclic f g a b h F G UX UY AX AY)

end ArithCoh.Mumford.DoubleCechExtAcyclic
