import RequestProject.Archimedean.ThetaFamily.FamilyRigidification
import RequestProject.Archimedean.ThetaFamily.PullbackUnitComposition

/-! Actual line sheaves with a specified base-point trivialization, and
pullback of these pairs along commuting parameter diagrams. This is not
representability or comparison with independently re-rigidified families. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {X S X' S' : Scheme.{0}}

/-- A genuine line-sheaf family with a specified trivialization along z. -/
structure RigidifiedLine (z : S ⟶ X) where
  sheaf : X.Modules
  locallyRankOne : LocallyRankOne sheaf
  trivialization : (Scheme.Modules.pullback z).obj sheaf ≅
    SheafOfModules.unit S.ringCatSheaf

/-- Isomorphisms retain the specified base-point trivialization. -/
structure RigidifiedIso {z : S ⟶ X} (L M : RigidifiedLine z) where
  iso : L.sheaf ≅ M.sheaf
  compatible : (Scheme.Modules.pullback z).map iso.hom ≫ M.trivialization.hom =
    L.trivialization.hom

def RigidifiedIso.refl {z : S ⟶ X} (L : RigidifiedLine z) : RigidifiedIso L L where
  iso := Iso.refl _
  compatible := by simp

def RigidifiedIso.trans {z : S ⟶ X} {L M N : RigidifiedLine z}
    (e : RigidifiedIso L M) (f : RigidifiedIso M N) : RigidifiedIso L N where
  iso := e.iso ≪≫ f.iso
  compatible := by
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [f.compatible, e.compatible]

def RigidifiedIso.symm {z : S ⟶ X} {L M : RigidifiedLine z}
    (e : RigidifiedIso L M) : RigidifiedIso M L where
  iso := e.iso.symm
  compatible := by
    rw [← e.compatible, ← Category.assoc, ← Functor.map_comp]
    simp

/-- The normalization is an actual rigidified pair. -/
def normalizedPair (π : X ⟶ S) (z : S ⟶ X) (hz : z ≫ π = 𝟙 S)
    (N : X.Modules) (hN : LocallyRankOne N) : RigidifiedLine z where
  sheaf := rigidifiedFamily π z N hN
  locallyRankOne := rigidifiedFamily_locallyRankOne π z N hN
  trivialization := rigidifiedFamily_trivialization π z hz N hN

/-- Canonical pullback comparison for the literal commuting section square. -/
def sectionPullbackSquare (f : X' ⟶ X) (g : S' ⟶ S)
    (z : S ⟶ X) (z' : S' ⟶ X') (h : z' ≫ f = g ≫ z) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback z' ≅
      Scheme.Modules.pullback z ⋙ Scheme.Modules.pullback g :=
  Scheme.Modules.pullbackComp z' f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp g z).symm

/-- Pullback of the specified pair, using the canonical commuting-square
comparison and the canonical pullback of the unit sheaf. -/
def pullbackRigidifiedLine (f : X' ⟶ X) (g : S' ⟶ S)
    (z : S ⟶ X) (z' : S' ⟶ X') (h : z' ≫ f = g ≫ z)
    (L : RigidifiedLine z) : RigidifiedLine z' where
  sheaf := (Scheme.Modules.pullback f).obj L.sheaf
  locallyRankOne := pullback_locallyRankOne f L.sheaf L.locallyRankOne
  trivialization := (sectionPullbackSquare f g z z' h).app L.sheaf ≪≫
    (Scheme.Modules.pullback g).mapIso L.trivialization ≪≫ pullbackUnitIso g

/-- The actual pullback action respects the specific trivializations. -/
def pullbackRigidifiedIso (f : X' ⟶ X) (g : S' ⟶ S)
    (z : S ⟶ X) (z' : S' ⟶ X') (h : z' ≫ f = g ≫ z)
    {L M : RigidifiedLine z} (e : RigidifiedIso L M) :
    RigidifiedIso (pullbackRigidifiedLine f g z z' h L)
      (pullbackRigidifiedLine f g z z' h M) where
  iso := (Scheme.Modules.pullback f).mapIso e.iso
  compatible := by
    change (Scheme.Modules.pullback z').map ((Scheme.Modules.pullback f).map e.iso.hom) ≫
      ((sectionPullbackSquare f g z z' h).hom.app M.sheaf ≫
        (Scheme.Modules.pullback g).map M.trivialization.hom ≫ (pullbackUnitIso g).hom) = _
    have hn := (sectionPullbackSquare f g z z' h).hom.naturality e.iso.hom
    simp only [Functor.comp_map] at hn
    rw [← Category.assoc, hn]
    simp only [Functor.comp_map, Category.assoc]
    have hc := congrArg (fun k =>
      (sectionPullbackSquare f g z z' h).hom.app L.sheaf ≫ k ≫
        (pullbackUnitIso g).hom)
      (congrArg (fun k => (Scheme.Modules.pullback g).map k) e.compatible)
    simpa only [Functor.map_comp, Category.assoc] using hc

/-- The actual section of the cartesian parameter pullback. -/
def parameterSection (π : X ⟶ S) (z : S ⟶ X) (hz : z ≫ π = 𝟙 S)
    (g : S' ⟶ S) : S' ⟶ pullback π g :=
  pullback.lift (g ≫ z) (𝟙 S') (by simp [Category.assoc, hz])

@[simp] theorem parameterSection_fst (π : X ⟶ S) (z : S ⟶ X)
    (hz : z ≫ π = 𝟙 S) (g : S' ⟶ S) :
    parameterSection π z hz g ≫ pullback.fst π g = g ≫ z := by
  simp [parameterSection]

@[simp] theorem parameterSection_snd (π : X ⟶ S) (z : S ⟶ X)
    (hz : z ≫ π = 𝟙 S) (g : S' ⟶ S) :
    parameterSection π z hz g ≫ pullback.snd π g = 𝟙 S' := by
  simp [parameterSection]

/-- Actual parameter pullback of the normalized pair on the actual fibre product. -/
def normalizedParameterPullback (π : X ⟶ S) (z : S ⟶ X) (hz : z ≫ π = 𝟙 S)
    (g : S' ⟶ S) (N : X.Modules) (hN : LocallyRankOne N) :
    RigidifiedLine (parameterSection π z hz g) :=
  pullbackRigidifiedLine (pullback.fst π g) g z (parameterSection π z hz g)
    (parameterSection_fst π z hz g) (normalizedPair π z hz N hN)

end ArithCoh.Archimedean.ThetaFamily
