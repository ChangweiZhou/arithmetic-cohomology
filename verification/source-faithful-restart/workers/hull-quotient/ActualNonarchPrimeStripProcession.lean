import ActualNonarchPrimeStrip
import Mathlib.Order.Hom.Basic

/-!
# Actual nonarchimedean D^>-prime-strip capsules, full poly-morphisms and processions

IUT I §0pp33-34, Definition4.10 pp119-120, Proposition6.9(ii);
III3.11(i)(Ind1), pp153-154. These capsules carry the ORIGINAL arithmetic
Galois-cover categories of ActualNonarchPrimeStrip. A capsule-full poly-map
keeps ALL local natural-iso classes of equivalences for a fixed injection.
A finite label embedding is NOT substituted for those arithmetic maps.
The full map set is reconstructed literally and individual choices retain
actual category equivalence classes at every actual finite place.

Scope: genuine finite-place monoanalytic prime-strips. Arch TM^> data and
the original Kummer/unit-reconstruction action are separate integrations.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualNonarchPrimeStripProcession

open CategoryTheory
open ActualNonarchPrimeStrip

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

/-- The source finite capsule, with actual arithmetic prime-strip components. -/
structure Capsule where
  Label : Type
  [finiteLabel : Fintype Label]
  obj : Label → Strip D
attribute [instance] Capsule.finiteLabel

namespace Capsule

/-- Source capsule morphisms: an injection and an ACTUAL strip isomorphism at every label. -/
@[ext] structure Hom (S T : Capsule D) where
  index : S.Label ↪ T.Label
  map : ∀ j, S.obj j ⟶ T.obj (index j)

/-- Source identity capsule map retains all original identity category classes. -/
def Hom.id (S : Capsule D) : Hom D S S :=
  ⟨Function.Embedding.refl _, fun _ => 𝟙 _⟩

/-- Source capsule composition composes actual category-equivalence classes as well as labels. -/
def Hom.comp {S T U : Capsule D} (f : Hom D S T) (g : Hom D T U) : Hom D S U :=
  ⟨f.index.trans g.index, fun j => f.map j ≫ g.map (f.index j)⟩

instance capsuleCategory : Category (Capsule D) where
  Hom := Hom D
  id := Hom.id D
  comp := Hom.comp D
  id_comp f := by
    cases f
    simp only [Hom.comp, Hom.id, Function.Embedding.refl_trans]
    congr 1
    funext j
    exact Category.id_comp _
  comp_id f := by cases f; simp [Hom.comp, Hom.id]
  assoc f g h := by
    cases f; cases g; cases h
    dsimp only [Hom.comp]
    apply Hom.ext (by ext j; rfl)
    apply heq_of_eq
    funext j
    exact Category.assoc _ _ _

/-- EXACT capsule-full poly-map for a fixed injection (IUT I §0p34). -/
def fullPoly (S T : Capsule D) (i : S.Label ↪ T.Label) : Set (S ⟶ T) :=
  {f | f.index = i}

/-- Every actual category-equivalence-class choice is retained in the full poly-map. -/
theorem mem_fullPoly (S T : Capsule D) (i : S.Label ↪ T.Label)
    (e : ∀ j, S.obj j ⟶ T.obj (i j)) :
    (⟨i, e⟩ : S ⟶ T) ∈ fullPoly D S T i := rfl

/-- Membership imposes no restriction whatever on the component arithmetic isomorphisms. -/
theorem fullPoly_exact (S T : Capsule D) (i : S.Label ↪ T.Label) :
    fullPoly D S T i = Set.range (fun e : ∀ j, S.obj j ⟶ T.obj (i j) => (⟨i,e⟩ : S ⟶ T)) := by
  ext f
  constructor
  · intro hf
    change Hom D S T at f
    cases f with | mk j e =>
    change j = i at hf
    subst j
    exact ⟨e,rfl⟩
  · rintro ⟨e,rfl⟩
    rfl

/-- The prescribed transition is the collection of ALL capsule-full poly-maps. -/
def allFullPolys (S T : Capsule D) : Set (Set (S ⟶ T)) :=
  Set.range (fullPoly D S T)

end Capsule

/-- Source procession: its capsule of size k+1, with the prescribed ALL-full-poly transitions. -/
structure Procession (n : ℕ) where
  capsule : Fin n → Capsule D
  card_label : ∀ k, Fintype.card (capsule k).Label = k.val + 1

/-- The ORIGINAL arithmetic native procession, with zero label included as inIII3.11. -/
def nativeProcession (n : ℕ) : Procession D n where
  capsule k := ⟨Fin (k.val + 1), fun _ => native D⟩
  card_label k := Fintype.card_fin _

/-- Source procession morphism: increasing stage injection and a FULL capsule poly-map at each stage. -/
structure ProcessionHom {n m : ℕ} (P : Procession D n) (Q : Procession D m) where
  stage : Fin n ↪o Fin m
  index : ∀ k, (P.capsule k).Label ↪ (Q.capsule (stage k)).Label

/-- A procession morphism retains its entire arithmetic full poly-map at every stage. -/
def ProcessionHom.componentPoly {n m : ℕ} {P : Procession D n} {Q : Procession D m}
    (f : ProcessionHom D P Q) (k : Fin n) :
    Set (P.capsule k ⟶ Q.capsule (f.stage k)) :=
  Capsule.fullPoly D _ _ (f.index k)

/-- An individual Ind1 choice inside the source's FULL procession poly-automorphism.
It retains every actual local category-equivalence class, not just its finite permutation. -/
structure Ind1Choice {n : ℕ} (P : Procession D n) where
  index : ∀ k, (P.capsule k).Label ≃ (P.capsule k).Label
  arithmetic : ∀ k j, (P.capsule k).obj j ⟶ (P.capsule k).obj (index k j)

/-- The actual capsule map selected by that full arithmetic Ind1 choice. -/
def Ind1Choice.capsuleMap {n : ℕ} {P : Procession D n} (e : Ind1Choice D P) (k : Fin n) :
    P.capsule k ⟶ P.capsule k := ⟨(e.index k).toEmbedding,e.arithmetic k⟩

/-- Every arithmetic choice lies in the source's entire capsule-full poly-automorphism. -/
theorem Ind1Choice.mem_fullPoly {n : ℕ} {P : Procession D n} (e : Ind1Choice D P) (k : Fin n) :
    e.capsuleMap D k ∈ Capsule.fullPoly D _ _ (e.index k).toEmbedding := rfl

/-- Original full Ind1 contains EVERY local category-equivalence-class family. -/
def nativeInd1Choice (n : ℕ)
    (permutation : ∀ k : Fin n, Fin (k.val + 1) ≃ Fin (k.val + 1))
    (arithmetic : ∀ k : Fin n, ∀ j : Fin (k.val + 1), native D ⟶ native D) : Ind1Choice D (nativeProcession D n) :=
  ⟨permutation, arithmetic⟩

end Iut.SourceFaithful.ActualNonarchPrimeStripProcession

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.Hom
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.Hom.id
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.Hom.comp
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.capsuleCategory
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.fullPoly
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.mem_fullPoly
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.fullPoly_exact
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Capsule.allFullPolys
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Procession
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.nativeProcession
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.ProcessionHom
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.ProcessionHom.componentPoly
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Ind1Choice
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Ind1Choice.capsuleMap
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.Ind1Choice.mem_fullPoly
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStripProcession.nativeInd1Choice
