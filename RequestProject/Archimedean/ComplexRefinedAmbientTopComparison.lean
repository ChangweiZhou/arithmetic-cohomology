import RequestProject.Archimedean.ComplexRefinedAmbientDifferentialComparison

/-!
# The actual scalar-extended original top-form receiver

The source is extension, by the actual refined arithmetic-chart scalar map,
of the exterior power over the original arithmetic chart ring. In particular,
it is not the exterior power of an already scalar-extended module.

The original differential map is the actual extension/restriction unit
followed by restriction of the canonical differential comparison. Its ordered
wedge is an alternating map over the original ring. The universal property
of that exterior power, followed by the extension/restriction adjunction,
defines the receiver. No basis or compatibility premise defines any map.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

local instance originalSectionsAlgebra_ComplexRefinedAmbientTopComparison :
    Algebra (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

/-- The original top exterior is formed over the original arithmetic chart. -/
abbrev originalTopDifferentialModule :
    ModuleCat (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  ModuleCat.of (originalChartRing C.toProjectiveFlatRelativeCurve i)
    (⋀[originalChartRing C.toProjectiveFlatRelativeCurve i]^C.dimension
      (originalDifferentialModule C i))

/-- The actual refined ambient determinant module. -/
abbrev ambientTopDifferentialModule : ModuleCat T :=
  ModuleCat.of T
    (⋀[T]^C.dimension (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f))

/-- Extend the original top exterior by the literal geometric scalar map. -/
abbrev actualOriginalTopDifferentialModule : ModuleCat T :=
  (ModuleCat.extendScalars (actualOriginalChartScalarMap C σ i f).hom).obj
    (originalTopDifferentialModule C i)

/-- The original differential receiver is exactly the adjunction unit followed
by restriction of the canonical actual differential comparison. -/
def originalDifferentialToAmbient :
    originalDifferentialModule C i ⟶
      (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
        (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f) :=
  (ModuleCat.extendRestrictScalarsAdj (actualOriginalChartScalarMap C σ i f).hom).unit.app
      (originalDifferentialModule C i) ≫
    (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).map
      (actualDifferentialComparison C σ i f).hom

private theorem unit_restrict_map_apply
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (N : ModuleCat S)
    (g : (ModuleCat.extendScalars χ).obj M ⟶ N) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj χ).unit.app M ≫
      (ModuleCat.restrictScalars χ).map g) x = g ((1 : S) ⊗ₜ[R,χ] x) := rfl

theorem originalDifferentialToAmbient_apply (x : originalDifferentialModule C i) :
    originalDifferentialToAmbient C σ i f x =
      (actualDifferentialComparison C σ i f).hom
        ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
          (actualOriginalChartScalarMap C σ i f).hom] x) :=
  unit_restrict_map_apply (actualOriginalChartScalarMap C σ i f).hom
    (originalDifferentialModule C i)
    (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
    (actualDifferentialComparison C σ i f).hom x

private def restrictExteriorAlternating
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (V : ModuleCat S)
    (δ : M ⟶ (ModuleCat.restrictScalars χ).obj V) (n : ℕ) :
    AlternatingMap R M
      ((ModuleCat.restrictScalars χ).obj (ModuleCat.of S (⋀[S]^n V))) (Fin n) where
  toFun v := exteriorPower.ιMulti S n (δ ∘ v)
  map_update_add' v a x y := by
    change exteriorPower.ιMulti S n (δ ∘ Function.update v a (x + y)) =
      exteriorPower.ιMulti S n (δ ∘ Function.update v a x) +
        exteriorPower.ιMulti S n (δ ∘ Function.update v a y)
    simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' v a r x := by
    change exteriorPower.ιMulti S n (δ ∘ Function.update v a (r • x)) =
      χ r • exteriorPower.ιMulti S n (δ ∘ Function.update v a x)
    simp only [Function.comp_update, map_smul,
      ModuleCat.restrictScalars.smul_def, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' v a b h hab := by
    exact (exteriorPower.ιMulti S n).map_eq_zero_of_eq
      (δ ∘ v) (congrArg δ h) hab

private theorem restrictExteriorAlternating_lift_wedge
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (V : ModuleCat S)
    (δ : M ⟶ (ModuleCat.restrictScalars χ).obj V) (n : ℕ) (v : Fin n → M) :
    exteriorPower.alternatingMapLinearEquiv (restrictExteriorAlternating χ M V δ n)
      (exteriorPower.ιMulti R n v) = exteriorPower.ιMulti S n (δ ∘ v) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
    (restrictExteriorAlternating χ M V δ n) v

/-- The literal target wedge of original differentials is alternating over
the original ring, through its actual scalar action on the target. -/
def originalTopAlternating :
    AlternatingMap (originalChartRing C.toProjectiveFlatRelativeCurve i)
      (originalDifferentialModule C i)
      ((ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
        (ambientTopDifferentialModule C σ i f)) (Fin C.dimension) :=
  restrictExteriorAlternating (actualOriginalChartScalarMap C σ i f).hom
    (originalDifferentialModule C i)
    (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
    (originalDifferentialToAmbient C σ i f) C.dimension

/-- The exterior universal property supplies the original-ring top map. -/
def originalTopLinearMap :
    originalTopDifferentialModule C i ⟶
      (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
        (ambientTopDifferentialModule C σ i f) :=
  ModuleCat.ofHom
    (X := originalTopDifferentialModule C i)
    (Y := (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
      (ambientTopDifferentialModule C σ i f))
    (exteriorPower.alternatingMapLinearEquiv (originalTopAlternating C σ i f))

theorem originalTopLinearMap_wedge
    (v : Fin C.dimension → originalDifferentialModule C i) :
    originalTopLinearMap C σ i f
      (exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
        C.dimension v) =
      exteriorPower.ιMulti T C.dimension
        (originalDifferentialToAmbient C σ i f ∘ v) := by
  exact restrictExteriorAlternating_lift_wedge
    (actualOriginalChartScalarMap C σ i f).hom (originalDifferentialModule C i)
    (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
    (originalDifferentialToAmbient C σ i f) C.dimension v

/-- The correctly typed top-form receiver is the adjoint of the actual
original-ring exterior map. -/
def actualTopDifferentialComparison :
    actualOriginalTopDifferentialModule C σ i f ⟶
      ambientTopDifferentialModule C σ i f :=
  ((ModuleCat.extendRestrictScalarsAdj (actualOriginalChartScalarMap C σ i f).hom).homEquiv
    (originalTopDifferentialModule C i) (ambientTopDifferentialModule C σ i f)).symm
      (originalTopLinearMap C σ i f)

/-- The defining adjunction square holds on every original top differential. -/
theorem actualTopDifferentialComparison_one_tmul
    (w : originalTopDifferentialModule C i) :
    actualTopDifferentialComparison C σ i f
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom] w) =
      originalTopLinearMap C σ i f w := by
  have h := congrArg
    (fun g : originalTopDifferentialModule C i ⟶
      (ModuleCat.restrictScalars (actualOriginalChartScalarMap C σ i f).hom).obj
        (ambientTopDifferentialModule C σ i f) => g w)
    (((ModuleCat.extendRestrictScalarsAdj
      (actualOriginalChartScalarMap C σ i f).hom).homEquiv
        (originalTopDifferentialModule C i) (ambientTopDifferentialModule C σ i f)).apply_symm_apply
      (originalTopLinearMap C σ i f))
  exact (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
    (actualTopDifferentialComparison C σ i f) w).symm.trans h

/-- Pure wedges are transported by the actual differential map in the
original order. -/
theorem actualTopDifferentialComparison_one_tmul_wedge
    (v : Fin C.dimension → originalDifferentialModule C i) :
    actualTopDifferentialComparison C σ i f
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
          C.dimension v) =
      exteriorPower.ιMulti T C.dimension
        (originalDifferentialToAmbient C σ i f ∘ v) := by
  rw [actualTopDifferentialComparison_one_tmul, originalTopLinearMap_wedge]

private theorem scalarExtension_map_tmul
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (N : ModuleCat S)
    (g : (ModuleCat.extendScalars χ).obj M ⟶ N) (t : S) (m : M) :
    g (t ⊗ₜ[R,χ] m) = t • g ((1 : S) ⊗ₜ[R,χ] m) := by
  have ht := ModuleCat.ExtendScalars.smul_tmul χ (M := M) t (1 : S) m
  rw [mul_one] at ht
  exact (congrArg g ht.symm).trans (g.hom.map_smul t ((1 : S) ⊗ₜ[R,χ] m))

/-- The same formula includes an arbitrary refinement-ring coefficient. -/
theorem actualTopDifferentialComparison_tmul_wedge (t : T)
    (v : Fin C.dimension → originalDifferentialModule C i) :
    actualTopDifferentialComparison C σ i f
      (t ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
          C.dimension v) =
      t • exteriorPower.ιMulti T C.dimension
        (originalDifferentialToAmbient C σ i f ∘ v) := by
  exact (scalarExtension_map_tmul (actualOriginalChartScalarMap C σ i f).hom
    (originalTopDifferentialModule C i) (ambientTopDifferentialModule C σ i f)
    (actualTopDifferentialComparison C σ i f) t
    (exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
      C.dimension v)).trans
    (congrArg (fun z : ambientTopDifferentialModule C σ i f => t • z)
      (actualTopDifferentialComparison_one_tmul_wedge C σ i f v))

/-- The original ordered universal coordinate differentials, before either
forming their exterior power or extending their scalars. -/
def originalCoordinateDifferentials (a : Fin C.dimension) :
    originalDifferentialModule C i :=
  KaehlerDifferential.D (𝓞 K)
    (originalChartRing C.toProjectiveFlatRelativeCurve i)
      (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))

private theorem originalDifferentialToAmbient_coordinate (a : Fin C.dimension) :
    originalDifferentialToAmbient C σ i f (originalCoordinateDifferentials C i a) =
      extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f a :=
  (originalDifferentialToAmbient_apply C σ i f
    (originalCoordinateDifferentials C i a)).trans
    (actualDifferentialComparison_coordinate C σ i f a)

private theorem restricted_family_eq
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (V : ModuleCat S)
    (δ : M ⟶ (ModuleCat.restrictScalars χ).obj V)
    {ι : Type} (v : ι → M) (w : ι → V)
    (h : ∀ a, δ (v a) = w a) : (δ ∘ v) = w := funext h

private theorem wedge_congr
    {S : Type} [CommRing S] (V : ModuleCat S) (n : ℕ)
    (v w : Fin n → V) (h : v = w) :
    exteriorPower.ιMulti S n v = exteriorPower.ιMulti S n w :=
  congrArg (fun z : Fin n → V => exteriorPower.ιMulti S n z) h

private theorem originalDifferentialToAmbient_coordinate_family :
    (originalDifferentialToAmbient C σ i f ∘ originalCoordinateDifferentials C i) =
      (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f :
        Fin C.dimension → extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f) :=
  restricted_family_eq (actualOriginalChartScalarMap C σ i f).hom
    (originalDifferentialModule C i)
    (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
    (originalDifferentialToAmbient C σ i f)
    (originalCoordinateDifferentials C i)
    (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f)
    (originalDifferentialToAmbient_coordinate C σ i f)

/-- The actual receiver sends the scalar extension of the original ordered
D-coordinate wedge to the actual ordered ambient wedge. -/
theorem actualTopDifferentialComparison_ordered_coordinates :
    actualTopDifferentialComparison C σ i f
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
          C.dimension (originalCoordinateDifferentials C i)) =
      exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f) :=
  (actualTopDifferentialComparison_one_tmul_wedge C σ i f
    (originalCoordinateDifferentials C i)).trans
    (wedge_congr (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
      C.dimension
      (originalDifferentialToAmbient C σ i f ∘ originalCoordinateDifferentials C i)
      (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f)
      (originalDifferentialToAmbient_coordinate_family C σ i f))

private theorem restrictionMap_smul
    {R S : Type} [CommRing R] [CommRing S] (χ : R →+* S)
    (M : ModuleCat R) (N : ModuleCat S)
    (g : M ⟶ (ModuleCat.restrictScalars χ).obj N) (r : R) (m : M) :
    g (r • m) = χ r • g m := g.hom.map_smul r m

/-- The signed input retains its coefficient in the original ring until the
actual geometric scalar map carries it to the refinement ring. -/
theorem actualTopDifferentialComparison_signed_coordinates :
    actualTopDifferentialComparison C σ i f
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        ((-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val •
          exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
            C.dimension (originalCoordinateDifferentials C i))) =
      (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f) := by
  let w : originalTopDifferentialModule C i :=
    exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
      C.dimension (originalCoordinateDifferentials C i)
  let r : originalChartRing C.toProjectiveFlatRelativeCurve i := (-1) ^ i.val
  have hcoord : originalTopLinearMap C σ i f w =
      exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f) :=
    (actualTopDifferentialComparison_one_tmul C σ i f w).symm.trans
      (actualTopDifferentialComparison_ordered_coordinates C σ i f)
  have hs : (actualOriginalChartScalarMap C σ i f).hom r = (-1 : T) ^ i.val := by
    dsimp only [r]
    rw [map_pow, map_neg, map_one]
  exact (actualTopDifferentialComparison_one_tmul C σ i f (r • w)).trans
    ((restrictionMap_smul (actualOriginalChartScalarMap C σ i f).hom
      (originalTopDifferentialModule C i) (ambientTopDifferentialModule C σ i f)
      (originalTopLinearMap C σ i f) r w).trans
      ((congrArg
        (fun z : ambientTopDifferentialModule C σ i f =>
          (actualOriginalChartScalarMap C σ i f).hom r • z) hcoord).trans
        (congrArg (fun t : T => t • exteriorPower.ιMulti T C.dimension
          (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f)) hs)))

/-- The signed original universal-differential wedge maps to exactly the
generator used by the actual ambient determinant frame. -/
theorem actualTopDifferentialComparison_signed_generator :
    actualTopDifferentialComparison C σ i f
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        ((-1 : originalChartRing C.toProjectiveFlatRelativeCurve i) ^ i.val •
          exteriorPower.ιMulti (originalChartRing C.toProjectiveFlatRelativeCurve i)
            C.dimension (originalCoordinateDifferentials C i))) =
      (signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i f).symm 1 :=
  (actualTopDifferentialComparison_signed_coordinates C σ i f).trans
    (signedAmbientDeterminantFrame_symm_one C.toProjectiveFlatRelativeCurve σ i f).symm

end ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison
