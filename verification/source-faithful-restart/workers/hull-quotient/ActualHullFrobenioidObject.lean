import ActualSelectedFactorStructure
import ActualLocalFieldRealization
import SourceFrobenioidStructurePoly
import SourceFrobenioidPullbackActions

/-!
# Actual local hull determinant objects over the full Galois cover base

The selected completion F0 is retained together with its actual embedding into
Omega=Qpbar. Its inverse normalized determinant generator defines an object of
the genuine p-adic Galois Frobenioid over B(G_F0)^0. Objects over every open
subgroup are obtained by actual pullback, retaining the entire structure
poly-morphism orbit, not a numerical substitute or a one-object base.

The sign is source-compatible: the determinant lattice Norm(a) O corresponds
to divisor -ord(Norm(a)), equivalently ord(Norm(a)^(-1)). This is a LOCAL
unweighted construction. Complete source weights/common M, root system,
realification/localization and one global marked collection remain separate.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.ActualHullFrobenioidObject

open NumberField Module CategoryTheory Iut.Frobenioid
open Iut.LocalConstruct
open Iut.SourceFaithful.ActualSelectedFactorStructure
open Iut.SourceFaithful.ActualLocalFieldRealization
open Iut.SourceFaithful.SourceFrobenioidStructurePoly

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K) (j0 : ι)
variable [h0 : Fact (IsOver K p (c j0))]

local instance : Fact (residueChar (finPart K (c j0)) = p) :=
  ⟨h0.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (SelectedField c j0) := selectedPadicAlgebra p c j0
local instance : Algebra (SelectedField c j0) (Packet p c) := selectedAlgebra p c j0

/-- Actual selected local field embedded in the fixed p-adic closure. -/
def localField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  completionImage p (finPart K (c j0))

/-- Actual normalized determinant GENERATOR, before forgetting units or Galois data. -/
def determinantCoefficient (a : (Packet p c)ˣ) : (SelectedField c j0)ˣ :=
  Units.map (Algebra.norm (SelectedField c j0)) a

/-- Its actual image in Omega, retained as a unit. -/
def ambientCoefficient (a : (Packet p c)ˣ) : (PadicAlgCl p)ˣ :=
  Units.map (completionEmbedding p (finPart K (c j0))).toMonoidHom
    (determinantCoefficient p c j0 a)

/-- The SAME coefficient as an element of the image local field, retaining its preimage. -/
def fieldCoefficient (a : (Packet p c)ˣ) : (localField p c j0)ˣ :=
  Units.map (completionImageEquiv p (finPart K (c j0))).toMonoidHom
    (determinantCoefficient p c j0 a)

@[simp] theorem fieldCoefficient_val (a : (Packet p c)ˣ) :
    (((fieldCoefficient p c j0 a : (localField p c j0)ˣ) : localField p c j0) : PadicAlgCl p) =
      (ambientCoefficient p c j0 a : PadicAlgCl p) := rfl

/-- The determinant section is fixed by the ACTUAL selected-field absolute Galois group. -/
theorem ambientCoefficient_fixed (a : (Packet p c)ˣ)
    (σ : PAdicGalois.GK p (localField p c j0)) :
    σ (ambientCoefficient p c j0 a : PadicAlgCl p) = ambientCoefficient p c j0 a :=
  σ.commutes (fieldCoefficient p c j0 a : localField p c j0)

/-- Source-oriented actual determinant divisor, as an element of the exact rational value group. -/
def determinantDivisor (a : (Packet p c)ˣ) : PAdicGalois.gammaQ :=
  ⟨-PAdicGalois.ord p (Additive.ofMul (ambientCoefficient p c j0 a)),
    PAdicGalois.gammaQ.neg_mem (ord_mem_gammaQ p (ambientCoefficient p c j0 a))⟩

/-- The actual LOCAL Frobenioid object of the normalized hull determinant. -/
def determinantObject (a : (Packet p c)ˣ) : PAdicGalois.FrobPf p (localField p c j0) :=
  ⟨OrbitObj.top, determinantDivisor p c j0 a⟩

/-- Its base is the whole actual G_F0-orbit base's trivial cover, not a substituted Pt. -/
@[simp] theorem determinantObject_base (a : (Packet p c)ˣ) :
    (determinantObject p c j0 a).base = OrbitObj.top := rfl

@[simp] theorem determinantObject_divisor (a : (Packet p c)ˣ) :
    ((determinantObject p c j0 a).α : ℝ) =
      -PAdicGalois.ord p (Additive.ofMul (ambientCoefficient p c j0 a)) := rfl

/-- Actual pullback object of the SAME determinant at every open-subgroup cover. -/
def determinantCover (a : (Packet p c)ˣ)
    (A : OrbitObj (PAdicGalois.GK p (localField p c j0))) :
    PAdicGalois.FrobPf p (localField p c j0) :=
  ⟨A, determinantDivisor p c j0 a⟩

/-- The actual local Frobenioid presentation, with all its Galois-cover morphisms. -/
abbrev localPresentation := Model.toElem
  (constPhi (OrbitObj (PAdicGalois.GK p (localField p c j0))) PAdicGalois.gammaQ)
  (bGal (PAdicGalois.GK p (localField p c j0)) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p (localField p c j0)) PAdicGalois.gammaQ)
  (divGal (PAdicGalois.GK p (localField p c j0)) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p (localField p c j0)) PAdicGalois.gammaQ)

/-- The canonical cover map is linear and isometric with the original Galois base map. -/
def coverMap (a : (Packet p c)ˣ)
    (A : OrbitObj (PAdicGalois.GK p (localField p c j0))) :
    determinantCover p c j0 a A ⟶ determinantObject p c j0 a :=
  Model.mk1 (OrbitObj.toTop A) 0 (by change 0 ≤ (0 : ℝ); exact le_rfl) 0 (by simp only [add_zero, map_zero]; rfl)

theorem coverMap_isPullback (a : (Packet p c)ˣ)
    (A : OrbitObj (PAdicGalois.GK p (localField p c j0))) :
    IsPullback (localPresentation p c j0) (coverMap p c j0 a A) :=
  (Model.isPullback_iff _).2 ⟨rfl, rfl⟩

theorem coverMap_isLinear (a : (Packet p c)ˣ)
    (A : OrbitObj (PAdicGalois.GK p (localField p c j0))) :
    IsLinear (localPresentation p c j0) (coverMap p c j0 a A) := rfl

/-- An actual cQ3 local structure-orbit object, with all Aut(det(hull)) retained. -/
def cQ3Cover (a : (Packet p c)ˣ)
    (A : OrbitObj (PAdicGalois.GK p (localField p c j0))) :
    Object (localPresentation p c j0) (determinantObject p c j0 a) :=
  Object.ofLinear (coverMap p c j0 a A) (coverMap_isLinear p c j0 a A)


/-- All actual Galois-cover base arrows act on the same determinant line. -/
def coverArrow (a : (Packet p c)ˣ)
    {A B : OrbitObj (PAdicGalois.GK p (localField p c j0))} (f : A ⟶ B) :
    determinantCover p c j0 a A ⟶ determinantCover p c j0 a B :=
  Model.mk1 f 0 (by change 0 ≤ (0 : ℝ); exact le_rfl) 0 (by simp only [add_zero, map_zero]; rfl)

/-- The actual Galois-cover system is carried into the genuine local Frobenioid. -/
def coverFunctor (a : (Packet p c)ˣ) :
    OrbitObj (PAdicGalois.GK p (localField p c j0)) ⥤
      PAdicGalois.FrobPf p (localField p c j0) where
  obj A := determinantCover p c j0 a A
  map f := coverArrow p c j0 a f
  map_id A := by apply Model.Hom.ext <;> simp [coverArrow, determinantCover] <;> first | rfl | exact map_zero _
  map_comp f g := by apply Model.Hom.ext <;> simp [coverArrow, determinantCover] <;> first | rfl | exact map_zero _

/-- Every actual Galois-base arrow is recoverable from its determinant-line map. -/
instance coverFunctor_faithful (a : (Packet p c)ˣ) : (coverFunctor p c j0 a).Faithful where
  map_injective := by
    intro A B f g h
    exact congrArg Model.Hom.base h

/-- The original top-cover structure map is natural across the actual covering category. -/
theorem coverMap_naturality (a : (Packet p c)ˣ)
    {A B : OrbitObj (PAdicGalois.GK p (localField p c j0))} (f : A ⟶ B) :
    coverArrow p c j0 a f ≫ coverMap p c j0 a B = coverMap p c j0 a A := by
  apply Model.Hom.ext
  · rfl
  · apply OrbitHom.ext
    funext x
    change (OrbitObj.toTop B).toFun (f.toFun x) = (OrbitObj.toTop A).toFun x
    rfl
  · simp [coverArrow, coverMap] <;> first | rfl | exact map_zero _
  · simp [coverArrow, coverMap] <;> first | rfl | exact map_zero _

/-- Faithful local cQ3 realization of the WHOLE actual Galois-cover category,
retaining the same hull determinant and its full structure poly-morphisms. -/
def cQ3CoverFunctor (a : (Packet p c)ˣ) :
    OrbitObj (PAdicGalois.GK p (localField p c j0)) ⥤
      Object (localPresentation p c j0) (determinantObject p c j0 a) where
  obj A := cQ3Cover p c j0 a A
  map f := ⟨coverArrow p c j0 a f, by
    rintro h ⟨e, rfl⟩
    refine ⟨e, ?_⟩
    exact (congrArg (fun k => k ≫ e.hom) (coverMap_naturality p c j0 a f)).symm.trans
      (Category.assoc _ _ _)⟩
  map_id A := by apply Object.Hom.ext; exact (coverFunctor p c j0 a).map_id A
  map_comp f g := by apply Object.Hom.ext; exact (coverFunctor p c j0 a).map_comp f g

/-- Formal quotient decoration does not discard any actual Galois-cover morphism. -/
instance cQ3CoverFunctor_faithful (a : (Packet p c)ˣ) :
    (cQ3CoverFunctor p c j0 a).Faithful where
  map_injective := by
    intro A B f g h
    exact congrArg (fun k => k.arrow.base) h

end Iut.SourceFaithful.ActualHullFrobenioidObject

