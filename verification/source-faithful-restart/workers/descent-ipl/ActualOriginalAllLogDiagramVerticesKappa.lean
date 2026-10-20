import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesCoric
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Literal global kappa-sol kernel on the ACTUAL core rational Galois group

IUT I Example5.1(i), pp123–124: kernel = kernel of action on infinity-kappa
functions INTERSECT inverse image of kernel of maximal solvable CONSTANT-field
quotient. This is not Gal(Fsol/Fmod). Every carrier below is derived from the
actual SAME core/closure and the explicit global coric predicate.
No source diagram comparison, SHE, q membership or approximating output enters.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesKappa
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoreCovers
open ActualOriginalAllLogDiagramVerticesCoric
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)

abbrev CoricRoots := {x : Closure h27 D S // InfinityCoric h27 D S c x}

/-- ALL genuine root choices, with their actual function-field Galois action. -/
def coricRootAction : RationalGalois h27 D S →* Equiv.Perm (CoricRoots h27 D S c) where
  toFun sigma :=
    { toFun x := ⟨sigma x.val,infinityCoric_galois h27 D S c sigma x.property⟩
      invFun x := ⟨sigma⁻¹ x.val,infinityCoric_galois h27 D S c sigma⁻¹ x.property⟩
      left_inv x := Subtype.ext (sigma.symm_apply_apply x.val)
      right_inv x := Subtype.ext (sigma.apply_symm_apply x.val) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

def coricKernel : Subgroup (RationalGalois h27 D S) := (coricRootAction h27 D S c).ker
instance coricKernel_normal : (coricKernel h27 D S c).Normal := inferInstanceAs
  ((coricRootAction h27 D S c).ker.Normal)

theorem coricKernel_iff (sigma : RationalGalois h27 D S) :
    sigma ∈ coricKernel h27 D S c ↔ ∀ x : CoricRoots h27 D S c, sigma x.val = x.val := by
  constructor
  · intro h x
    exact congrArg Subtype.val (Equiv.congr_fun h x)
  · intro h
    apply Equiv.ext
    intro x
    exact Subtype.ext (h x)

/-- The literal native finite solvable CONSTANT-field stages in this SAME closure. -/
abbrev SolvableStage := {L : IntermediateField (WholeField D) (Closure h27 D S) //
  FiniteDimensional (WholeField D) L ∧ IsGalois (WholeField D) L ∧
    IsSolvable (L ≃ₐ[WholeField D] L)}

def solvableConstants : IntermediateField (WholeField D) (Closure h27 D S) :=
  ⨆ L : SolvableStage h27 D S, L.val

/-- Equality to the project's ACTUAL maximal-solvable constant-field construction. -/
theorem solvableConstants_eq_source : solvableConstants h27 D S =
    Iut.solvableClosure D.F D.E (Closure h27 D S) := by
  apply le_antisymm
  · refine iSup_le fun L => le_iSup_of_le L.val (le_iSup_of_le L.property le_rfl)
  · refine iSup_le fun L => iSup_le fun hL => le_iSup_of_le ⟨L,hL⟩ le_rfl

instance solvableConstants_normal : Normal (WholeField D) (solvableConstants h27 D S) := by
  letI (L : SolvableStage h27 D S) : IsGalois (WholeField D) L.val := L.property.2.1
  letI (L : SolvableStage h27 D S) : Normal (WholeField D) L.val :=
    (isGalois_iff.mp L.property.2.1).2
  exact IntermediateField.normal_iSup _ _ _

/-- All these constants retain their TRUE ambient rational Galois values. -/
theorem solvableConstants_stable (sigma : RationalGalois h27 D S)
    {x : Closure h27 D S} (hx : x ∈ solvableConstants h27 D S) :
    sigma x ∈ solvableConstants h27 D S := by
  let f : solvableConstants h27 D S →ₐ[WholeField D] Closure h27 D S :=
    (sigma.restrictScalars (WholeField D)).toAlgHom.comp (solvableConstants h27 D S).val
  have h := AlgHom.fieldRange_of_normal f
  rw [← h]
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Native field-automorphism action, preserving multiplication/addition by actual maps. -/
def solvableAction : RationalGalois h27 D S →*
    (solvableConstants h27 D S ≃ₐ[WholeField D] solvableConstants h27 D S) where
  toFun sigma :=
    { toFun x := ⟨sigma x.val,solvableConstants_stable h27 D S sigma x.property⟩
      invFun x := ⟨sigma⁻¹ x.val,solvableConstants_stable h27 D S sigma⁻¹ x.property⟩
      left_inv x := Subtype.ext (sigma.symm_apply_apply x.val)
      right_inv x := Subtype.ext (sigma.apply_symm_apply x.val)
      map_mul' x y := Subtype.ext (map_mul sigma x.val y.val)
      map_add' x y := Subtype.ext (map_add sigma x.val y.val)
      commutes' x := Subtype.ext ((sigma.restrictScalars (WholeField D)).commutes x) }
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl

def solvableKernel : Subgroup (RationalGalois h27 D S) := (solvableAction h27 D S).ker
instance solvableKernel_normal : (solvableKernel h27 D S).Normal := inferInstanceAs
  ((solvableAction h27 D S).ker.Normal)

theorem solvableKernel_iff (sigma : RationalGalois h27 D S) :
    sigma ∈ solvableKernel h27 D S ↔
      ∀ x : solvableConstants h27 D S, sigma x.val = x.val := by
  constructor
  · intro h x
    exact congrArg Subtype.val (AlgEquiv.congr_fun h x)
  · intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (h x)

/-- EXACT source intersection: genuine coric action AND actual solvable constants. -/
def kappaSolKernel : Subgroup (RationalGalois h27 D S) :=
  coricKernel h27 D S c ⊓ solvableKernel h27 D S
instance kappaSolKernel_normal : (kappaSolKernel h27 D S c).Normal := inferInstanceAs
  ((coricKernel h27 D S c ⊓ solvableKernel h27 D S).Normal)

abbrev KappaSol := RationalGalois h27 D S ⧸ kappaSolKernel h27 D S c

def kappaQuotient : RationalGalois h27 D S →* KappaSol h27 D S c :=
  QuotientGroup.mk' (kappaSolKernel h27 D S c)

def kappaCoricAction : KappaSol h27 D S c →* Equiv.Perm (CoricRoots h27 D S c) :=
  QuotientGroup.lift (kappaSolKernel h27 D S c) (coricRootAction h27 D S c)
    (fun _ h => h.1)

def kappaSolvableAction : KappaSol h27 D S c →*
    (solvableConstants h27 D S ≃ₐ[WholeField D] solvableConstants h27 D S) :=
  QuotientGroup.lift (kappaSolKernel h27 D S c) (solvableAction h27 D S)
    (fun _ h => h.2)

@[simp] theorem kappaCoricAction_mk (sigma : RationalGalois h27 D S)
    (x : CoricRoots h27 D S c) :
    kappaCoricAction h27 D S c (kappaQuotient h27 D S c sigma) x =
      coricRootAction h27 D S c sigma x := rfl

@[simp] theorem kappaSolvableAction_mk (sigma : RationalGalois h27 D S)
    (x : solvableConstants h27 D S) :
    kappaSolvableAction h27 D S c (kappaQuotient h27 D S c sigma) x =
      solvableAction h27 D S sigma x := rfl
/-- Actual source kappa-solvable functions: genuine Fsol^x multiples of literal
infinity-coric roots, inside the SAME original function-field closure. -/
def KappaSolvable (x : Closure h27 D S) : Prop :=
  ∃ a : (solvableConstants h27 D S)ˣ, ∃ y : CoricRoots h27 D S c,
    x = ((a : solvableConstants h27 D S) : Closure h27 D S) * y.val

abbrev SolvableCoricFunctions := {x : Closure h27 D S // KappaSolvable h27 D S c x}

theorem kappaSolvable_galois (sigma : RationalGalois h27 D S)
    {x : Closure h27 D S} (hx : KappaSolvable h27 D S c x) :
    KappaSolvable h27 D S c (sigma x) := by
  obtain ⟨a,y,hxy⟩ := hx
  refine ⟨Units.map (solvableAction h27 D S sigma).toMonoidHom a,
    coricRootAction h27 D S c sigma y,?_⟩
  change sigma x = sigma (((a : solvableConstants h27 D S) : Closure h27 D S)) * sigma y.val
  rw [hxy,map_mul]

def solvableCoricAction : RationalGalois h27 D S →*
    Equiv.Perm (SolvableCoricFunctions h27 D S c) where
  toFun sigma :=
    { toFun x := ⟨sigma x.val,kappaSolvable_galois h27 D S c sigma x.property⟩
      invFun x := ⟨sigma⁻¹ x.val,kappaSolvable_galois h27 D S c sigma⁻¹ x.property⟩
      left_inv x := Subtype.ext (sigma.symm_apply_apply x.val)
      right_inv x := Subtype.ext (sigma.apply_symm_apply x.val) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

theorem kappaSolKernel_le_solvableCoricKernel :
    kappaSolKernel h27 D S c ≤ (solvableCoricAction h27 D S c).ker := by
  intro sigma hs
  apply Equiv.ext
  intro x
  apply Subtype.ext
  obtain ⟨a,y,hxy⟩ := x.property
  change sigma x.val = x.val
  rw [hxy,map_mul,(solvableKernel_iff h27 D S sigma).mp hs.2,
    (coricKernel_iff h27 D S c sigma).mp hs.1]

/-- The claimed kappa-sol action on these actual functions is DERIVED by quotienting. -/
def kappaFunctionsAction : KappaSol h27 D S c →*
    Equiv.Perm (SolvableCoricFunctions h27 D S c) :=
  QuotientGroup.lift (kappaSolKernel h27 D S c) (solvableCoricAction h27 D S c)
    (kappaSolKernel_le_solvableCoricKernel h27 D S c)

@[simp] theorem kappaFunctionsAction_mk (sigma : RationalGalois h27 D S)
    (x : SolvableCoricFunctions h27 D S c) :
    kappaFunctionsAction h27 D S c (kappaQuotient h27 D S c sigma) x =
      solvableCoricAction h27 D S c sigma x := rfl

/-- The actual partial multiplication relation is inherited from the function field. -/
def coricProduct (x y z : CoricRoots h27 D S c) : Prop := x.val * y.val = z.val

/-- Permitted source products remain products; closure of all pairs is NOT assumed. -/
theorem kappaCoricAction_product (g : KappaSol h27 D S c)
    {x y z : CoricRoots h27 D S c} (h : coricProduct h27 D S c x y z) :
    coricProduct h27 D S c (kappaCoricAction h27 D S c g x)
      (kappaCoricAction h27 D S c g y) (kappaCoricAction h27 D S c g z) := by
  induction g using QuotientGroup.induction_on with
  | H sigma =>
    change sigma x.val * sigma y.val = sigma z.val
    rw [←map_mul,h]

/-- Each native algebraic value has its actual clopen Krull stabilizer. -/
theorem value_stabilizer_closed (x : Closure h27 D S) :
    IsClosed (MulAction.stabilizer (RationalGalois h27 D S) x : Set (RationalGalois h27 D S)) :=
  (⟨MulAction.stabilizer (RationalGalois h27 D S) x,
    stabilizer_isOpen_of_isIntegral x⟩ : OpenSubgroup (RationalGalois h27 D S)).isClosed

/-- The true kernel fixes EVERY infinity-coric root; it is closed, not just algebraic. -/
theorem coricKernel_closed : IsClosed (coricKernel h27 D S c : Set (RationalGalois h27 D S)) := by
  have h : (coricKernel h27 D S c : Set (RationalGalois h27 D S)) =
      ⋂ x : CoricRoots h27 D S c,
        (MulAction.stabilizer (RationalGalois h27 D S) x.val : Set (RationalGalois h27 D S)) := by
    ext sigma
    simp only [Set.mem_iInter,SetLike.mem_coe]
    change sigma ∈ coricKernel h27 D S c ↔ ∀ x : CoricRoots h27 D S c, sigma x.val = x.val
    exact coricKernel_iff h27 D S c sigma
  rw [h]
  exact isClosed_iInter fun x => value_stabilizer_closed h27 D S x.val

/-- Solvable constants are retained pointwise in the actual function-field action. -/
theorem solvableKernel_closed :
    IsClosed (solvableKernel h27 D S : Set (RationalGalois h27 D S)) := by
  have h : (solvableKernel h27 D S : Set (RationalGalois h27 D S)) =
      ⋂ x : solvableConstants h27 D S,
        (MulAction.stabilizer (RationalGalois h27 D S) x.val : Set (RationalGalois h27 D S)) := by
    ext sigma
    simp only [Set.mem_iInter,SetLike.mem_coe]
    change sigma ∈ solvableKernel h27 D S ↔
      ∀ x : solvableConstants h27 D S, sigma x.val = x.val
    exact solvableKernel_iff h27 D S sigma
  rw [h]
  exact isClosed_iInter fun x => value_stabilizer_closed h27 D S x.val

theorem kappaSolKernel_closed :
    IsClosed (kappaSolKernel h27 D S c : Set (RationalGalois h27 D S)) :=
  (coricKernel_closed h27 D S c).inter (solvableKernel_closed h27 D S)
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesKappa
