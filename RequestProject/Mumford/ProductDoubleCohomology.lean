module

public import RequestProject.Mumford.ProductDoubleFreeScalars
public import RequestProject.Mumford.ProductDoubleFreeDifferential
public import RequestProject.Mumford.DoubleCechExtComparison
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual categorical homology and the product rectangle Čech classes

The cycle modules and boundary submodules use the original cochain
differentials. The canonical module homology comparison retains the
original base-ring module structure.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.Mumford.ProductDoubleCohomology

variable {R : Type} [CommRing R]

/-- Actual cycles of the unchanged natural-degree cochain differential. -/
abbrev cochainCycles (C : CochainComplex (ModuleCat R) ℕ) (n : ℕ) :=
  LinearMap.ker (C.d n (n + 1)).hom

/-- The incoming original differential lands in cycles by the original
cochain equation. All three consecutive terms remain present. -/
def cochainBoundary (C : CochainComplex (ModuleCat R) ℕ) (n : ℕ) :
    C.X n →ₗ[R] cochainCycles C (n + 1) :=
  (C.sc' n (n + 1) (n + 2)).moduleCatToCycles

/-- Categorical positive homology is the literal original cycle/boundary
quotient, as a linear equivalence over the original base ring. -/
def positiveHomologyQuotient (C : CochainComplex (ModuleCat R) ℕ) (n : ℕ) :
    C.homology (n + 1) ≃ₗ[R]
      (cochainCycles C (n + 1) ⧸ LinearMap.range (cochainBoundary C n)) :=
  (C.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    (C.sc' n (n + 1) (n + 2)).moduleCatHomologyIso).toLinearEquiv

/-- In natural degree zero the original incoming boundary is genuinely absent. -/
def zeroHomologyCycles (C : CochainComplex (ModuleCat R) ℕ) :
    C.homology 0 ≃ₗ[R] cochainCycles C 0 :=
  ((asIso (C.homologyπ 0)).symm ≪≫ C.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (C.sc' 0 0 1).moduleCatCyclesIso).toLinearEquiv

open AlgebraicGeometry Opposite TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.Curves ArithCoh.SerreLambda
open ExternalTensorSections DoubleCechExtAcyclic DoubleCechFreeResolution
  ProductDoubleFreeCoordinates ProductDoubleFreeScalars ProductDoubleFreeDifferential

variable {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [Fintype UX.ι] [Fintype UY.ι]

/-- The true factor atlas supplies the actual projection-system cover. -/
theorem projection_cover {Z : Scheme.{0}} (c : P ⟶ Z)
    (U : FiniteAffineCover Z) [LinearOrder U.ι] :
    (projectionOpenSystem c U).O ∅ ≤ ⨆ i, (projectionOpenSystem c U).O {i} := by
  simpa [projectionOpenSystem, stdSys_O] using (c.iSup_preimage_eq_top U.covers).ge

omit [Fintype UX.ι] [Fintype UY.ι] in
theorem emptyRectangle_eq_top :
    rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅ = ⊤ := by
  simp [rectangle, projectionOpenSystem, stdSys_O]

abbrev rectangleComplex := ProductCechComparison.rectangleTotal f a b F G UX UY
abbrev rectangleCycles (n : ℕ) := cochainCycles (rectangleComplex f a b F G UX UY) n

/-- The inverse of the actual coefficient coordinates respects the original
sheaf scalar action, proved from the original forward coordinates. -/
theorem productFreeToCoch_symm_scalar (n : ℕ) (r : R)
    (x : (rectangleComplex f a b F G UX UY).X n) :
    (productFreeToCoch f a b F G UX UY n).symm (r • x) =
      (productFreeToCoch f a b F G UX UY n).symm x ≫
        (ProductCechComparison.rectangleAction f a b F G).act r := by
  apply (productFreeToCoch f a b F G UX UY n).injective
  rw [AddEquiv.apply_symm_apply, productFreeToCoch_scalar, AddEquiv.apply_symm_apply]

/-- Original rectangle cycles are exactly the original free-Yoneda morphism
cycles, through the proved differential identity. -/
def cyclesToFree (n : ℕ) : rectangleCycles f a b F G UX UY n ≃+
    DoubleCechExtComparison.cycles (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) (modAb (externalSheaf a b F G)) n where
  toFun c := ⟨(productFreeToCoch f a b F G UX UY n).symm c.val, by
    change DoubleCechAugmented.totalBoundary (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) n ≫ _ = 0
    apply (productFreeToCoch f a b F G UX UY (n + 1)).injective
    rw [map_zero, productFreeToCoch_d, AddEquiv.apply_symm_apply]
    exact c.property⟩
  invFun c := ⟨productFreeToCoch f a b F G UX UY n c.val, by
    change ((rectangleComplex f a b F G UX UY).d n (n + 1)).hom _ = 0
    rw [← productFreeToCoch_d]
    change productFreeToCoch f a b F G UX UY (n + 1)
      (DoubleCechAugmented.totalBoundary _ _ n ≫ c.val) = 0
    rw [show DoubleCechAugmented.totalBoundary _ _ n ≫ c.val = 0 from c.property, map_zero]⟩
  left_inv c := Subtype.ext ((productFreeToCoch f a b F G UX UY n).apply_symm_apply c.val)
  right_inv c := Subtype.ext ((productFreeToCoch f a b F G UX UY n).symm_apply_apply c.val)
  map_add' c c' := Subtype.ext ((productFreeToCoch f a b F G UX UY n).symm.map_add _ _)

theorem cyclesToFree_smul (n : ℕ) (r : R) (c : rectangleCycles f a b F G UX UY n) :
    cyclesToFree f a b F G UX UY n (r • c) =
      DoubleCechExtComparison.cyclePostcomp (projectionOpenSystem a UX)
        (projectionOpenSystem b UY) (modAb (externalSheaf a b F G))
        (modAb (externalSheaf a b F G))
        ((ProductCechComparison.rectangleAction f a b F G).act r) n
        (cyclesToFree f a b F G UX UY n c) := by
  apply Subtype.ext
  exact productFreeToCoch_symm_scalar f a b F G UX UY n r c.val

/-- The actual iterated-extension class is linear over the original base ring. -/
def rectangleClass (m : ℕ) : rectangleCycles f a b F G UX UY (m + 1) →ₗ[R]
    RH (ProductCechComparison.rectangleAction f a b F G) (m + 1)
      (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅) where
  toFun c := DoubleCechExtComparison.classHom (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
    (modAb (externalSheaf a b F G)) m (cyclesToFree f a b F G UX UY (m + 1) c).val
    (cyclesToFree f a b F G UX UY (m + 1) c).property
  map_add' c c' := by
    rw [(cyclesToFree f a b F G UX UY (m + 1)).map_add c c']
    exact DoubleCechExtComparison.classHom_add (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
      (modAb (externalSheaf a b F G)) m
      (cyclesToFree f a b F G UX UY (m + 1) c).val
      (cyclesToFree f a b F G UX UY (m + 1) c').val
      (cyclesToFree f a b F G UX UY (m + 1) c).property
      (cyclesToFree f a b F G UX UY (m + 1) c').property
  map_smul' r c := by
    rw [cyclesToFree_smul]
    change DoubleCechExtComparison.classHom _ _ _ _ _ m
      ((cyclesToFree f a b F G UX UY (m + 1) c).val ≫
        (ProductCechComparison.rectangleAction f a b F G).act r) _ =
      H'map ((ProductCechComparison.rectangleAction f a b F G).act r) (m + 1)
        (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅) _
    exact DoubleCechExtComparison.classHom_comp _ _ _ _ _ _ _ _ _ _

/-- The original degree-zero class likewise retains the original scalar action. -/
def rectangleZeroCyclesEquiv : rectangleCycles f a b F G UX UY 0 ≃ₗ[R]
    RH (ProductCechComparison.rectangleAction f a b F G) 0
      (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅) :=
  { (cyclesToFree f a b F G UX UY 0).trans
      (DoubleCechExtComparison.zeroCohomologyEquiv (projectionOpenSystem a UX)
        (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
        (modAb (externalSheaf a b F G))).toAddEquiv with
    map_smul' := fun r c => by
      change DoubleCechExtComparison.zeroCohomologyEquiv (projectionOpenSystem a UX)
        (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
        (modAb (externalSheaf a b F G))
        (cyclesToFree f a b F G UX UY 0 (r • c)) =
        H'map ((ProductCechComparison.rectangleAction f a b F G).act r) 0
          (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅) _
      rw [cyclesToFree_smul]
      exact DoubleCechExtComparison.zeroCohomologyEquiv_comp (projectionOpenSystem a UX)
        (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
        (modAb (externalSheaf a b F G)) (modAb (externalSheaf a b F G))
        ((ProductCechComparison.rectangleAction f a b F G).act r)
        (cyclesToFree f a b F G UX UY 0 c) }

variable (g : Y ⟶ Spec (.of R)) (h : IsPullback a b f g)
  [X.IsSeparated] [Y.IsSeparated]
  (AX : LineBundleAtlas F UX) (AY : LineBundleAtlas G UY)

include h AX AY in
theorem rectangleClass_surjective (m : ℕ) :
    Function.Surjective (rectangleClass f a b F G UX UY m) := by
  intro x
  obtain ⟨c, hc, hcx⟩ := DoubleCechExtComparison.classHom_surjective
    (projectionOpenSystem a UX) (projectionOpenSystem b UY)
    (projection_cover a UX) (projection_cover b UY) (modAb (externalSheaf a b F G))
    (externalRectangle_acyclic f g a b h F G UX UY AX AY) m x
  refine ⟨(cyclesToFree f a b F G UX UY (m + 1)).symm ⟨c, hc⟩, ?_⟩
  change DoubleCechExtComparison.classHom (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
    (modAb (externalSheaf a b F G)) m
    (cyclesToFree f a b F G UX UY (m + 1)
      ((cyclesToFree f a b F G UX UY (m + 1)).symm ⟨c, hc⟩)).val
    (cyclesToFree f a b F G UX UY (m + 1)
      ((cyclesToFree f a b F G UX UY (m + 1)).symm ⟨c, hc⟩)).property = x
  rw [AddEquiv.apply_symm_apply]
  exact hcx

include h AX AY in
theorem rectangleClass_ker (m : ℕ) :
    LinearMap.ker (rectangleClass f a b F G UX UY m) =
      LinearMap.range (cochainBoundary (rectangleComplex f a b F G UX UY) m) := by
  ext c
  rw [LinearMap.mem_ker]
  change DoubleCechExtComparison.classHom (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
    (modAb (externalSheaf a b F G)) m
    (cyclesToFree f a b F G UX UY (m + 1) c).val
    (cyclesToFree f a b F G UX UY (m + 1) c).property = 0 ↔ _
  rw [DoubleCechExtComparison.classHom_eq_zero_iff (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (projection_cover a UX) (projection_cover b UY)
    (modAb (externalSheaf a b F G)) (externalRectangle_acyclic f g a b h F G UX UY AX AY)]
  constructor
  · rintro ⟨b', hb⟩
    refine ⟨productFreeToCoch f a b F G UX UY m b', ?_⟩
    apply Subtype.ext
    have he := congrArg (productFreeToCoch f a b F G UX UY (m + 1)) hb
    change ((rectangleComplex f a b F G UX UY).d m (m + 1)).hom
      (productFreeToCoch f a b F G UX UY m b') = c.val
    change productFreeToCoch f a b F G UX UY (m + 1)
      ((productFreeToCoch f a b F G UX UY (m + 1)).symm c.val) = _ at he
    rw [AddEquiv.apply_symm_apply, productFreeToCoch_d] at he
    exact he.symm
  · rintro ⟨b', rfl⟩
    refine ⟨(productFreeToCoch f a b F G UX UY m).symm b', ?_⟩
    apply (productFreeToCoch f a b F G UX UY (m + 1)).injective
    change productFreeToCoch f a b F G UX UY (m + 1)
      ((productFreeToCoch f a b F G UX UY (m + 1)).symm _) = _
    rw [AddEquiv.apply_symm_apply, productFreeToCoch_d, AddEquiv.apply_symm_apply]
    rfl

/-- Actual affine rectangle geometry proves the original positive homology
quotient equals genuine sheaf cohomology, with its canonical base action. -/
def rectanglePositiveQuotientEquiv (m : ℕ) :
    (rectangleCycles f a b F G UX UY (m + 1) ⧸
      LinearMap.range (cochainBoundary (rectangleComplex f a b F G UX UY) m)) ≃ₗ[R]
      RH (ProductCechComparison.rectangleAction f a b F G) (m + 1)
        (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅) :=
  (Submodule.quotEquivOfEq _ _ (rectangleClass_ker f a b F G UX UY g h AX AY m).symm).trans
    ((rectangleClass f a b F G UX UY m).quotKerEquivOfSurjective
      (rectangleClass_surjective f a b F G UX UY g h AX AY m))

/-- The genuine categorical rectangle homology in every degree computes the
original sheaf cohomology on the actual global rectangle. -/
def rectangleHomologyEquiv : ∀ n, (rectangleComplex f a b F G UX UY).homology n ≃ₗ[R]
    RH (ProductCechComparison.rectangleAction f a b F G) n
      (rectangle (projectionOpenSystem a UX) (projectionOpenSystem b UY) ∅ ∅)
  | 0 => (zeroHomologyCycles (rectangleComplex f a b F G UX UY)).trans
      (rectangleZeroCyclesEquiv f a b F G UX UY)
  | m + 1 => (positiveHomologyQuotient (rectangleComplex f a b F G UX UY) m).trans
      (rectanglePositiveQuotientEquiv f a b F G UX UY g h AX AY m)

/-- Transport along an actual equality of opens preserves the original
cohomology scalar action. -/
def rhOpenCongr {Z : TopCat.{0}} {A : CechRes.Sh Z} (ρ : SheafRAction R A)
    (n : ℕ) {U V : Opens Z} (hUV : U = V) : RH ρ n U ≃ₗ[R] RH ρ n V := by
  subst V
  exact LinearEquiv.refl R _

/-- Genuine global sheaf cohomology is computed by the original rectangle
complex in every degree, over the original base ring. -/
def rectangleGlobalHomologyEquiv (n : ℕ) :
    (rectangleComplex f a b F G UX UY).homology n ≃ₗ[R]
      RH (ProductCechComparison.rectangleAction f a b F G) n ⊤ :=
  (rectangleHomologyEquiv f a b F G UX UY g h AX AY n).trans
    (rhOpenCongr (ProductCechComparison.rectangleAction f a b F G) n
      (emptyRectangle_eq_top a b UX UY))

end ArithCoh.Mumford.ProductDoubleCohomology
