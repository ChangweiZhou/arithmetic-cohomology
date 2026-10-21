import TemperedFundamentalGroups.Andre.LengthW

/-!
# Cross-endpoint rigidity on the original W-model objects

The pinned pointed-Galois category remembers an arrow only through its map on the FIRST
geometric fibre. To use it for endpoint transport, one must know that its map on the SECOND
geometric fibre is independent of that representative. The original model rigidity theorem
gives this: an equality at the first point factors two actual arrows through the SAME
`conjHom`, which acts trivially on every endpoint fibre.

This proves representative-independence; it neither constructs finite compatible path sets
nor assumes an endpoint natural isomorphism. All objects, valuations, and topologies are the
original ones.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisObject
open TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedLevelRigidity

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

section Universal
variable {Lv : Level O R A} [Subsingleton Lv.L.H]
  [IsSchemeTheoreticallyDominant Lv.j]
  {E : Type u} [TopologicalSpace E] {p : E → Lv.Z}
  {hp : IsUniversalCovering.{u, u, u, u} p} {hc : ∀ z, (p ⁻¹' {z}).Countable}

/-- Equality at ONE point of the first endpoint forces equality on the WHOLE second
endpoint fibre, by equality of the actual arrows modulo a universal trivial action. -/
theorem universal_cross_rigidity
    (hidem : ∀ e : Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1)
    {Y : TempObj O R A} (F F' : obj Lv hp hc ⟶ Y)
    (g : Fibre Ω₀ V₀ hV₀ (obj Lv hp hc))
    (h : fibreMap V₀ hV₀ F g = fibreMap V₀ hV₀ F' g) :
    fibreMap V₁ hV₁ F = fibreMap V₁ hV₁ F' := by
  obtain ⟨q, -, -, rfl⟩ := exists_rep V₀ hV₀ g
  obtain ⟨k, hk⟩ := Quotient.exact h
  have hF : F = F' ≫ conjHom Y k :=
    hom_eq_of_preMap_eq V₀ hV₀ hidem _ _ q
      (by rw [preMap_comp]; exact hk.symm)
  rw [hF, fibreMap_comp, fibreMap_conjHom]
  rfl

end Universal

/-- The same cross-endpoint rigidity for EVERY actual `Pres` object, retaining its
specified isomorphism to the original universal-cover object. -/
theorem cross_rigidity {x : R} {X Y : TempObj O R A} (P : Pres x X)
    (f f' : X ⟶ Y) (g : (tempFibre O R A V₀ hV₀).obj X)
    (h : (tempFibre O R A V₀ hV₀).map f g =
      (tempFibre O R A V₀ hV₀).map f' g) :
    (tempFibre O R A V₁ hV₁).map f = (tempFibre O R A V₁ hV₁).map f' := by
  have hU : fibreMap V₀ hV₀ (P.iso.inv ≫ f)
      ((tempFibre O R A V₀ hV₀).map P.iso.hom g) =
    fibreMap V₀ hV₀ (P.iso.inv ≫ f')
      ((tempFibre O R A V₀ hV₀).map P.iso.hom g) := by
    simp only [← tempFibre_map_apply, ← Functor.map_comp_apply, Iso.hom_inv_id_assoc]
    exact h
  have key := universal_cross_rigidity V₀ hV₀ V₁ hV₁ P.idem
    (P.iso.inv ≫ f) (P.iso.inv ≫ f')
    ((tempFibre O R A V₀ hV₀).map P.iso.hom g) hU
  have hmap : (tempFibre O R A V₁ hV₁).map (P.iso.inv ≫ f) =
      (tempFibre O R A V₁ hV₁).map (P.iso.inv ≫ f') :=
    congrArg TypeCat.ofHom key
  rw [← P.iso.hom_inv_id_assoc f, ← P.iso.hom_inv_id_assoc f',
    Functor.map_comp _ P.iso.hom (P.iso.inv ≫ f),
    Functor.map_comp _ P.iso.hom (P.iso.inv ≫ f'), hmap]

section PointedSystem
variable {x : R}

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁
local notation "W₀" => galClassW O R A Ω₀ (Level.IsW x)

/-- A representative ACTUAL model/cover morphism of the pinned source `PtHom` arrow.
Representative choice is removed by `endpointMap_eq` below. -/
def actualArrow {p q : PtGal Φ₀ W₀} (f : p ⟶ q) : p.G ⟶ q.G :=
  f.2.1.choose

theorem actualArrow_source {p q : PtGal Φ₀ W₀} (f : p ⟶ q) :
    ((Φ₀).map (actualArrow V₀ hV₀ f) : (Φ₀).obj p.G → (Φ₀).obj q.G) = f.1 :=
  f.2.1.choose_spec

/-- The OTHER actual endpoint fibre map, assigned to a source-pointed quotient arrow. -/
def endpointMap {p q : PtGal Φ₀ W₀} (f : p ⟶ q) : (Φ₁).obj p.G → (Φ₁).obj q.G :=
  (Φ₁).map (actualArrow V₀ hV₀ f)

/-- The second-endpoint map is independent of the chosen representative ACTUAL arrow.
It is derived from original `Pres` rigidity, with no endpoint path input. -/
theorem endpointMap_eq {p q : PtGal Φ₀ W₀} (f : p ⟶ q) (m : p.G ⟶ q.G)
    (hm : ((Φ₀).map m : (Φ₀).obj p.G → (Φ₀).obj q.G) = f.1) :
    endpointMap V₀ hV₀ V₁ hV₁ f = (Φ₁).map m := by
  have hmap := cross_rigidity V₀ hV₀ V₁ hV₁ (Pres.nonempty p.mem).some
    (actualArrow V₀ hV₀ f) m p.g
    (congrFun ((actualArrow_source V₀ hV₀ f).trans hm.symm) p.g)
  exact congrArg (fun k : (Φ₁).obj p.G ⟶ (Φ₁).obj q.G =>
    (k : (Φ₁).obj p.G → (Φ₁).obj q.G)) hmap

theorem endpointMap_id (p : PtGal Φ₀ W₀) :
    endpointMap V₀ hV₀ V₁ hV₁ (𝟙 p) = id := by
  have h := endpointMap_eq V₀ hV₀ V₁ hV₁ (𝟙 p) (𝟙 p.G)
    (by funext z; exact Functor.map_id_apply Φ₀ _ z)
  rw [h]
  funext z
  exact Functor.map_id_apply Φ₁ _ z

theorem endpointMap_comp {p q r : PtGal Φ₀ W₀} (f : p ⟶ q) (g : q ⟶ r) :
    endpointMap V₀ hV₀ V₁ hV₁ (f ≫ g) =
      endpointMap V₀ hV₀ V₁ hV₁ g ∘ endpointMap V₀ hV₀ V₁ hV₁ f := by
  have hm : ((Φ₀).map (actualArrow V₀ hV₀ f ≫ actualArrow V₀ hV₀ g) :
      (Φ₀).obj p.G → (Φ₀).obj r.G) = (f ≫ g).1 := by
    funext z
    rw [Functor.map_comp_apply, actualArrow_source, actualArrow_source]
    rfl
  rw [endpointMap_eq V₀ hV₀ V₁ hV₁ (f ≫ g)
    (actualArrow V₀ hV₀ f ≫ actualArrow V₀ hV₀ g) hm]
  funext z
  exact Functor.map_comp_apply Φ₁ _ _ z

/-- The other endpoint fibres form a well-defined functor on the ORIGINAL pointed-Galois
quotient category. Neither its objects nor its arrows are replaced. -/
def endpointFunctor : PtGal Φ₀ W₀ ⥤ Type u where
  obj p := (Φ₁).obj p.G
  map f := TypeCat.ofHom (endpointMap V₀ hV₀ V₁ hV₁ f)
  map_id p := by ext z; exact congrFun (endpointMap_id V₀ hV₀ V₁ hV₁ p) z
  map_comp f g := by ext z; exact congrFun (endpointMap_comp V₀ hV₀ V₁ hV₁ f g) z

/-- On EVERY pointed ACTUAL arrow, the quotient-system transition is its original
second-endpoint fibre map. -/
theorem endpointFunctor_map_ptHom {p q : PtGal Φ₀ W₀} (m : p.G ⟶ q.G)
    (hm : (Φ₀).map m p.g = q.g) :
    (endpointFunctor V₀ hV₀ V₁ hV₁).map (ptHom m hm) = (Φ₁).map m :=
  congrArg TypeCat.ofHom (endpointMap_eq V₀ hV₀ V₁ hV₁ (ptHom m hm) m rfl)

end PointedSystem

end Iut.SourceFaithful.LocalTemperedLevelRigidity

#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.universal_cross_rigidity
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.cross_rigidity
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.actualArrow
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.actualArrow_source
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointMap
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointMap_eq
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointMap_id
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointMap_comp
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointFunctor
#print axioms Iut.SourceFaithful.LocalTemperedLevelRigidity.endpointFunctor_map_ptHom
