import ActualGaloisMuFrobenioid
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The genuine F-prime-strip unit system and its FULL poly-isomorphism type

III3.8.3 and Remark3.9.5(vii)(Ob7): horizontal links retain nontrivial actual
local Galois action and the entire unit system. A log-shell alone is not a
replacement. At each ACTUAL Galois cover this is the image of fixed RAW units
inside that object's OWN torsion quotient, not invariants of the ambient quotient.
The full isomorphism type below allows EVERY category equivalence/natural unit
isomorphism with actual stage topology. It imposes no ring-automorphism restriction.
It is a component type of an original source Lambda, not an asserted source
inhabitant or a value/volume comparison.
-/
noncomputable section
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramLinksUnits
open CategoryTheory Iut.Frobenioid
open ActualGaloisMuFrobenioid
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

abbrev Base := OrbitObj (PAdicGalois.GK p K)
abbrev nativeB := actualBMu p K PAdicGalois.gammaQ
abbrev nativeDiv := divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
  (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ

/-- The source unit image, retaining fixed PREQUOTIENT units and its OWN mu quotient. -/
abbrev UnitsAt (A : Base p K) := muUnitImage (PAdicGalois.GK p K)
  (PAdicGalois.ord p) (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ A

def pullback {A B : Base p K} (f : A ⟶ B) : UnitsAt p K B →+ UnitsAt p K A where
  toFun x := ⟨(nativeB p K).pb f x.val,by
    have hx : x.val ∈ ((nativeDiv p K).app B).ker := by
      rw [←muUnitImage_eq_ker_div]
      exact x.property
    change _ ∈ muUnitImage _ _ _ _ A
    rw [muUnitImage_eq_ker_div]
    change (nativeDiv p K).app A ((nativeB p K).pb f x.val) = 0
    rw [(nativeDiv p K).natural]
    exact hx⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- ALL actual connected covers and ALL pullbacks, retaining Galois/unit information. -/
def unitSystem : (Base p K)ᵒᵖ ⥤ AddCommGrpCat where
  obj A := AddCommGrpCat.of (UnitsAt p K A.unop)
  map f := AddCommGrpCat.ofHom (pullback p K f.unop)
  map_id A := by
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    exact (nativeB p K).pb_id A.unop x.val
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro x
    apply Subtype.ext
    exact (nativeB p K).pb_comp g.unop f.unop x.val

instance nativePreTopology (A : Base p K) : TopologicalSpace
    ((bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).obj A) := by
  dsimp [bGal,invGrpOn]
  infer_instance

instance nativeMuTopology (A : Base p K) : TopologicalSpace ((nativeB p K).obj A) := by
  change TopologicalSpace (MuObj (bGal (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ) A)
  unfold MuObj
  infer_instance

/-- The actual quotient/subgroup topology, retained after bundling the group. -/
instance unitSystemTopology (A : (Base p K)ᵒᵖ) :
    TopologicalSpace ((unitSystem p K).obj A) := by
  change TopologicalSpace (UnitsAt p K A.unop)
  infer_instance

variable {p} (K' : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Full actual source isomorphism component: no chosen ring maps or shell substitutes. -/
structure UnitStripIso where
  base : Base p K ≌ Base p K'
  units : unitSystem p K ≅ base.functor.op ⋙ unitSystem p K'
  continuous : ∀ A, @Continuous ((unitSystem p K).obj A)
    ((unitSystem p K').obj (base.functor.op.obj A))
    (unitSystemTopology p K A) (unitSystemTopology p K' (base.functor.op.obj A))
    (units.hom.app A)
  inverse_continuous : ∀ A, @Continuous ((unitSystem p K').obj (base.functor.op.obj A))
    ((unitSystem p K).obj A)
    (unitSystemTopology p K' (base.functor.op.obj A)) (unitSystemTopology p K A)
    (units.inv.app A)

/-- The FULL poly-isomorphism retains ALL genuine components of the stated type. -/
def fullPoly : Set (UnitStripIso K K') := Set.univ

@[simp] theorem mem_fullPoly (e : UnitStripIso K K') : e ∈ fullPoly K K' := Set.mem_univ _
end Iut.SourceFaithful.ActualOriginalAllLogDiagramLinksUnits
