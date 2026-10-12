module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence
public import RequestProject.Archimedean.ComplexFibreScalarUnitFormL2Equivalence
public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph

/-!
# The literal scalar closed graph and the original integrated unit-line graph

The scalar graph is independently defined as the closure of pairs consisting
of an actual scalar area-L2 class and the actual global scalar dbar embedded
in the coherent-form Hilbert completion. The genuine scalar/unit equivalences
map its smooth graph onto the original smooth integrated graph. Continuity
then proves equality of the closed graphs. The partition and area density
remain arbitrary; no canonical probability measure or scalar PDE is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarClosedGraphPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreScalarClosedGraphPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreScalarClosedGraphPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

abbrev ComplexFibreScalarGraphAmbient :=
  WithLp 2 (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ×
    ComplexFibreScalarFormL2 C σ hSmooth P)

/-- Literal smooth scalar pairs, using the existing scalar differential and
the actual a.e.-class map, before any comparison with the unit-line graph. -/
def complexFibreScalarGraphCoordinates :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ]
      ComplexFibreScalarGraphAmbient C σ hSmooth P A :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((complexFibreSmoothScalarToAreaL2 C σ hSmooth P A).prod
      ((complexFibreSmoothScalarFormToL2 C σ hSmooth P).comp
        (complexFibreGlobalScalarDbar C σ hSmooth)))

/-- The closed scalar graph is the closure of its independently specified
literal smooth pairs, not a graph defined by transport. -/
def complexFibreScalarClosedGraph :
    Submodule ℂ (ComplexFibreScalarGraphAmbient C σ hSmooth P A) :=
  (LinearMap.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)).topologicalClosure

theorem complexFibreScalarClosedGraph_isClosed :
    IsClosed (complexFibreScalarClosedGraph C σ hSmooth P A :
      Set (ComplexFibreScalarGraphAmbient C σ hSmooth P A)) :=
  (LinearMap.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)).isClosed_topologicalClosure

/-- The actual scalar/unit coefficient equivalence expressed on the existing
integrated smooth energy carrier. -/
def complexFibreScalarUnitEnergyCoreEquiv :
    complexFibreSmoothScalarSubmodule C σ hSmooth ≃ₗ[ℂ]
      ComplexFibreLineEnergySection C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).trans
    (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)).symm

/-- Agreement of the two existing literal top-open smooth differentials. -/
theorem complexFibreScalarOpenUnitCore_dbar
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreOpenLineDbar C σ hSmooth O ⊤
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f) =
      complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) := by
  apply (complexFibreOpenLineOneTopEquiv C σ hSmooth O).injective
  have h := congrArg (fun T => T (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f))
    (complexFibreOpenLineDbar_top C σ hSmooth O)
  change complexFibreOpenLineOneTopEquiv C σ hSmooth O
      (complexFibreOpenLineDbar C σ hSmooth O ⊤
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) =
    complexFibreGlobalLineDbar C σ hSmooth O
      (complexFibreOpenLineZeroTopEquiv C σ hSmooth O
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) at h
  simp only [complexFibreScalarOpenUnitCoreEquiv, complexFibreScalarOpenUnitFormCoreEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.trans (congrArg (fun T => T f)
    (complexFibreScalarUnitFormCoreEquiv_dbar C σ hSmooth)).symm

/-- Product of the proved scalar/unit Hilbert isometries. -/
def complexFibreScalarUnitGraphAmbientEquiv :
    ComplexFibreScalarGraphAmbient C σ hSmooth P A ≃ₗᵢ[ℂ]
      ComplexFibreIntegratedGraphAmbient C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  LinearIsometryEquiv.withLpProdCongr (p := 2)
    (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm
    (complexFibreScalarUnitFormL2Equiv C σ hSmooth P)

/-- The comparison sends each literal scalar smooth pair to the original
integrated smooth pair of the corresponding genuine unit-line section. -/
theorem complexFibreScalarUnitGraphAmbientEquiv_ofSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A
        (complexFibreScalarGraphCoordinates C σ hSmooth P A f) =
      complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        (complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A f) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) = _
    apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f).symm
  · change complexFibreScalarUnitFormL2Equiv C σ hSmooth P
      (complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)) = _
    rw [complexFibreScalarUnitFormL2Equiv_ofSmooth]
    change complexFibreSmoothFormToL2 C σ hSmooth O P
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth
          (complexFibreGlobalScalarDbar C σ hSmooth f)) =
      complexFibreSmoothFormToL2 C σ hSmooth O P
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        (complexFibreOpenLineDbar C σ hSmooth O ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth O P A
            (complexFibreCanonicalUnitMetric C σ hSmooth)
            ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A
              (complexFibreCanonicalUnitMetric C σ hSmooth)).symm
              (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f))))
    rw [LinearEquiv.apply_symm_apply, complexFibreScalarOpenUnitCore_dbar]

theorem complexFibreScalarUnitGraphAmbientEquiv_smoothRange :
    complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A ''
        Set.range (complexFibreScalarGraphCoordinates C σ hSmooth P A) =
      Set.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth)) := by
  ext q
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A f,
      (complexFibreScalarUnitGraphAmbientEquiv_ofSmooth C σ hSmooth P A f).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨f, rfl⟩ := (complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A).surjective s
    exact ⟨complexFibreScalarGraphCoordinates C σ hSmooth P A f, ⟨f, rfl⟩,
      complexFibreScalarUnitGraphAmbientEquiv_ofSmooth C σ hSmooth P A f⟩

/-- The independently closed scalar graph equals the existing original
integrated graph under the proved product isometry. -/
theorem complexFibreScalarClosedGraph_map_unit :
    (complexFibreScalarClosedGraph C σ hSmooth P A).map
        (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).toLinearMap =
      complexFibreIntegratedGlobalGraph C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) := by
  apply SetLike.ext'
  change complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A ''
      closure (Set.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)) =
    closure (Set.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)))
  exact ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).toContinuousLinearEquiv.image_closure
    (Set.range (complexFibreScalarGraphCoordinates C σ hSmooth P A))).trans
      (congrArg closure (complexFibreScalarUnitGraphAmbientEquiv_smoothRange C σ hSmooth P A))

theorem complexFibreScalarUnitGraphAmbientEquiv_mem_iff
    (q : ComplexFibreScalarGraphAmbient C σ hSmooth P A) :
    complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A q ∈
        complexFibreIntegratedGlobalGraph C σ hSmooth O P A
          (complexFibreCanonicalUnitMetric C σ hSmooth) ↔
      q ∈ complexFibreScalarClosedGraph C σ hSmooth P A := by
  rw [← complexFibreScalarClosedGraph_map_unit]
  constructor
  · rintro ⟨r, hr, he⟩
    have hrq : r = q := (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).injective he
    exact hrq ▸ hr
  · intro hq
    exact ⟨q, hq, rfl⟩

end ArithCoh.Archimedean
