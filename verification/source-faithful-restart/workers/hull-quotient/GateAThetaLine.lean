import LocalSourceBindingFormalOverlapUnits
import Oka.Geometry.RingedSpace.LocallyRingedSpace.CocycleTwist

/-!
# Gate A2: the actual quadratic-divisor line on the original root chain

The only transitions are the original adjacent Laurent T² sections. Reverse
transitions are their inverses. Pairwise-distinct triple intersections are
empty in the actual formal chain, so the cocycle identity is forced there.
The resulting O-module sheaf and local trivializations are constructed by
Oka's sheaf gluing, not supplied as a new geometry witness. This module does
not yet construct s1/R_N, the two source actions, or the H-monodromy map.
Compile only in the isolated corrected inversion-chain context.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAThetaLine
open NumberField Iut.LocalConstruct ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits

-- Narrow Apache-2.0 Oka sectionwise-to-sheaf isomorphism construction.
section LocalOver
open LocallyRingedSpace
variable {Y : LocallyRingedSpace.{u}}

variable {P Q : SheafOfModules.{u} Y.ringSheaf} (O : Opens Y.toPresheafedSpace)
  (e : ∀ W, W ≤ O → (P.val.obj (op W) ≃ₗ[Y.presheaf.obj (op W)] Q.val.obj (op W)))
  (he : ∀ W W' (hW : W ≤ O) (h : W' ≤ W) (x : P.val.obj (op W)),
    e W' (h.trans hW) (modRes x W' h) = modRes (e W hW x) W' h)

include he in
lemma overIsoOfLinearEquiv_symm_naturality (W W' : Opens Y.toPresheafedSpace) (hW : W ≤ O)
    (h : W' ≤ W) (y : Q.val.obj (op W)) :
    (e W' (h.trans hW)).symm (modRes y W' h) = modRes ((e W hW).symm y) W' h := by
  apply (e W' (h.trans hW)).injective
  rw [LinearEquiv.apply_symm_apply, he _ _ hW, LinearEquiv.apply_symm_apply]

/-- An isomorphism `P.over O ≅ Q.over O` from linear equivalences `P(W) ≃ Q(W)`, `W ≤ O`,
compatible with restriction. -/
noncomputable def overIsoOfLinearEquiv : P.over O ≅ Q.over O where
  hom := ⟨PresheafOfModules.homMk
    { app Z := AddCommGrpCat.ofHom (e Z.unop.left (leOfHom Z.unop.hom)).toAddMonoidHom
      naturality Z Z' g := by
        ext x
        exact (he _ _ _ (leOfHom g.unop.left) x) }
    (fun Z r x ↦ (e Z.unop.left (leOfHom Z.unop.hom)).map_smul r x)⟩
  inv := ⟨PresheafOfModules.homMk
    { app Z := AddCommGrpCat.ofHom (e Z.unop.left (leOfHom Z.unop.hom)).symm.toAddMonoidHom
      naturality Z Z' g := by
        ext x
        exact overIsoOfLinearEquiv_symm_naturality O e he _ _ _ (leOfHom g.unop.left) x }
    (fun Z r x ↦ (e Z.unop.left (leOfHom Z.unop.hom)).symm.map_smul r x)⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    ext Z x
    exact (e Z.unop.left (leOfHom Z.unop.hom)).symm_apply_apply x
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    ext Z x
    exact (e Z.unop.left (leOfHom Z.unop.hom)).apply_symm_apply x

end LocalOver

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

abbrev Y := sourceSpace D w htwo hw

def nodeOpen (i : ℤ) : Opens (Y D w htwo hw) :=
  chartOpen D w htwo hw ⟨i⟩

abbrev Sections (U : Opens (Y D w htwo hw)) :=
  (Y D w htwo hw).presheaf.obj (op U)

/-- The literal positive adjacent transition, with 1 on disjoint nonadjacent
pairs. The latter value cannot influence the glued sheaf. -/
def positiveTransition (i j : ℤ) :
    (Sections D w htwo hw (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j))ˣ :=
  if h : j-i=1 then
    (intersectionTransition_isUnit D w htwo hw
      (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit
  else 1

/-- Restriction in the SAME actual structure sheaf. -/
def restrict {U W : Opens (Y D w htwo hw)} (h : W ≤ U) :
    Sections D w htwo hw U →+* Sections D w htwo hw W :=
  ((Y D w htwo hw).presheaf.map (homOfLE h).op).hom

/-- Self and reverse choices retain the section-coefficient convention
s_i = g_ij s_j for O(D); its dual would use inverse transitions. -/
def transition (i j : ℤ) :
    Sections D w htwo hw (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) :=
  if i=j then 1 else if i < j then positiveTransition D w htwo hw i j else
    restrict D w htwo hw (show
      nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ≤
      nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i by order)
      ((positiveTransition D w htwo hw j i)⁻¹ :
        (Sections D w htwo hw (nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i))ˣ)

/-- The actual integer node opens cover the original root chain. -/
theorem nodeOpen_cover : (⨆ i : ℤ, nodeOpen D w htwo hw i) = ⊤ := by
  apply top_unique
  intro x hx
  obtain ⟨i,y,hy⟩ := rootChart_cover D w htwo hw x
  apply (Opens.mem_iSup).mpr
  refine ⟨i.down, ?_⟩
  change x ∈ chartOpen D w htwo hw ⟨i.down⟩
  change x ∈ Set.image (rootChart D w htwo hw ⟨i.down⟩).base Set.univ
  exact ⟨y,Set.mem_univ _,hy⟩

/-- Distinct triple intersections are actually empty, not an added input. -/
theorem triple_empty {i j k : ℤ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw k = ⊥ := by
  apply SetLike.coe_injective
  change (Set.image (rootChart D w htwo hw ⟨i⟩).base Set.univ ∩
    Set.image (rootChart D w htwo hw ⟨j⟩).base Set.univ) ∩
    Set.image (rootChart D w htwo hw ⟨k⟩).base Set.univ = ∅
  simpa only [Set.image_univ, chartRange] using
    (triple_node_inter_eq_empty D w htwo hw
    (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩)
    (fun h => hij (congrArg ULift.down h))
    (fun h => hik (congrArg ULift.down h))
    (fun h => hjk (congrArg ULift.down h)))

@[simp]
theorem restrict_restrict {U W Z : Opens (Y D w htwo hw)}
    (h : W ≤ U) (h' : Z ≤ W) (x : Sections D w htwo hw U) :
    restrict D w htwo hw h' (restrict D w htwo hw h x) =
      restrict D w htwo hw (h'.trans h) x := by
  change ((Y D w htwo hw).presheaf.map (homOfLE h).op ≫
    (Y D w htwo hw).presheaf.map (homOfLE h').op) x = _
  rw [← Functor.map_comp]
  rfl

/-- Opposite original transitions cancel after restriction to any common open. -/
theorem transition_reverse (i j : ℤ) (W : Opens (Y D w htwo hw))
    (h : W ≤ nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) :
    restrict D w htwo hw h (transition D w htwo hw i j) *
      restrict D w htwo hw (show W ≤ nodeOpen D w htwo hw j ⊓
        nodeOpen D w htwo hw i by order) (transition D w htwo hw j i) = 1 := by
  by_cases he : i=j
  · subst j
    simp [transition]
  by_cases hij : i < j
  · have hji : ¬ (j < i) := by omega
    simp only [transition, if_neg he, if_pos hij, if_neg (Ne.symm he), if_neg hji,
      restrict_restrict]
    rw [← map_mul]
    simp
  · have hji : j < i := by omega
    simp only [transition, if_neg he, if_neg hij, if_neg (Ne.symm he), if_pos hji,
      restrict_restrict]
    rw [← map_mul]
    simp

/-- The canonical quadratic-divisor transitions satisfy the cocycle law in
actual structure-sheaf sections on the SAME original formal space. -/
def divisorCocycle : LocallyRingedSpace.ModCocycle (nodeOpen D w htwo hw) where
  g := transition D w htwo hw
  self i := by simp [transition] <;> rfl
  mul i j k := by
    change restrict D w htwo hw _ (transition D w htwo hw i j) *
      restrict D w htwo hw _ (transition D w htwo hw j k) =
        restrict D w htwo hw _ (transition D w htwo hw i k)
    by_cases hij : i=j
    · subst j
      simp [transition]
    by_cases hjk : j=k
    · subst k
      simp [transition]
    by_cases hik : i=k
    · subst k
      simpa [transition] using transition_reverse D w htwo hw i j
        (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i)
        (by order)
    · have hempty := triple_empty D w htwo hw hij hik hjk
      have hs : Subsingleton (Sections D w htwo hw
          (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw k)) :=
        CommRingCat.subsingleton_of_isTerminal ((Y D w htwo hw).sheaf.isTerminalOfEqEmpty hempty)
      exact hs.elim _ _

/-- O(D) is the ACTUAL sheaf obtained by gluing the original quadratic-divisor
transitions. This is a construction, not a supplied line-bundle witness. -/
def quadraticLine : SheafOfModules.{u} (Y D w htwo hw).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (divisorCocycle D w htwo hw)

/-- On every open inside one original node, this SAME line has its actual
O-linear section trivialization, compatible with restriction. -/
def quadraticLine_sectionsEquiv (i : ℤ) (W : Opens (Y D w htwo hw))
    (hW : W ≤ nodeOpen D w htwo hw i) :
    (quadraticLine D w htwo hw).val.obj (op W) ≃ₗ[Sections D w htwo hw W]
      Sections D w htwo hw W :=
  LocallyRingedSpace.modTwistSectionsEquiv (divisorCocycle D w htwo hw) i hW


/-- The actual quadratic-divisor sheaf is a line on the original node cover. -/
def sourceLine : SourceLineBundle D w htwo hw where
  line := quadraticLine D w htwo hw
  trivial i := by
    change (quadraticLine D w htwo hw).over (nodeOpen D w htwo hw i.down) ≅
      (SheafOfModules.unit (sourceRings D w htwo hw)).over (nodeOpen D w htwo hw i.down)
    exact overIsoOfLinearEquiv (P := quadraticLine D w htwo hw)
      (Q := SheafOfModules.unit (sourceRings D w htwo hw))
      (nodeOpen D w htwo hw i.down)
      (fun W hW => quadraticLine_sectionsEquiv D w htwo hw i.down W hW)
      (fun W W' hW h x =>
        LocallyRingedSpace.modTwistSectionsEquiv_res
          (divisorCocycle D w htwo hw) i.down hW h x)



end Iut.SourceFaithful.GateAThetaLine

#print axioms Iut.SourceFaithful.GateAThetaLine.nodeOpen_cover
#print axioms Iut.SourceFaithful.GateAThetaLine.triple_empty
#print axioms Iut.SourceFaithful.GateAThetaLine.transition_reverse
#print axioms Iut.SourceFaithful.GateAThetaLine.divisorCocycle
#print axioms Iut.SourceFaithful.GateAThetaLine.quadraticLine
#print axioms Iut.SourceFaithful.GateAThetaLine.quadraticLine_sectionsEquiv

#print axioms Iut.SourceFaithful.GateAThetaLine.sourceLine
