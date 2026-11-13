module

public import RequestProject.Archimedean.ComplexFibreScalarUnitCore

/-!
# Recovering actual global smooth scalars from the original unit-line core

An original smooth line section is evaluated in the canonical unit frame at
each genuine point. Its existing descent identity proves independence of
the chosen chart and local equality with its smooth representatives. This
constructs a genuinely global smooth scalar and the inverse linear map.
Together with the checked forward map it is an equivalence of the actual
pre-existing smooth cores, not an assumed trivialization or an abstract copy.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance : ChartedSpace ℂ (ComplexRationalPoint C σ) :=
  complexFibreChartedSpace C σ hSmooth

/-- Pointwise evaluation of an original section in the genuine unit frame. -/
def complexFibreUnitCoreScalarValue
    (s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O)
    (p : ComplexRationalPoint C σ) : ℂ :=
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  s.val i ⟨φ p, φ.map_source
    (complexFibreLineFrameChart_mem_source C σ hSmooth O i)⟩

/-- The existing descent law recovers every original coefficient from
the actual scalar value, at the same genuine geometric point. -/
theorem complexFibreUnitCoreScalarValue_frame
    (s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O)
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (p : ComplexRationalPoint C σ)
    (hp : p ∈ (complexFibreLineFrameChart C σ hSmooth O i).source) :
    s.val i ⟨complexFibreLineFrameChart C σ hSmooth O i p,
      (complexFibreLineFrameChart C σ hSmooth O i).map_source hp⟩ =
        complexLineTransitionAt C σ i.frame (complexFibreCanonicalUnitFrame C σ)
          p hp.2 (by trivial) * complexFibreUnitCoreScalarValue C σ hSmooth s p := by
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let j := complexFibreCanonicalUnitFrameChart C σ p
  have hpj : p ∈ (φ j).source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
  have hz : (φ i) p ∈ ((φ i).symm.trans (φ j)).source := by
    refine ⟨(φ i).map_source hp, ?_⟩
    change (φ i).symm ((φ i) p) ∈ (φ j).source
    rw [(φ i).left_inv hp]
    exact hpj
  have h := s.property.2 i j ((φ i) p) hz
  have harg :
      (⟨((φ i).symm.trans (φ j)) ((φ i) p), (φ j).map_source hz.2⟩ :
        {z : ℂ // z ∈ (φ j).target}) = ⟨(φ j) p, (φ j).map_source hpj⟩ := by
    apply Subtype.ext
    change (φ j) ((φ i).symm ((φ i) p)) = (φ j) p
    rw [(φ i).left_inv hp]
  rw [harg, complexFibreLineFrameCoefficient_apply C σ hSmooth O i j p hp hpj] at h
  exact h

/-- Any canonical unit chart gives the same genuine scalar value. -/
theorem complexFibreUnitCoreScalarValue_unitFrame
    (s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O)
    (q p : ComplexRationalPoint C σ)
    (hp : p ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)).source) :
    complexFibreUnitCoreScalarValue C σ hSmooth s p =
      s.val (complexFibreCanonicalUnitFrameChart C σ q)
        ⟨complexFibreLineFrameChart C σ hSmooth O
            (complexFibreCanonicalUnitFrameChart C σ q) p,
          (complexFibreLineFrameChart C σ hSmooth O
            (complexFibreCanonicalUnitFrameChart C σ q)).map_source hp⟩ := by
  have h := complexFibreUnitCoreScalarValue_frame C σ hSmooth s
    (complexFibreCanonicalUnitFrameChart C σ q) p hp
  have hc : complexLineTransitionAt C σ
      (complexFibreCanonicalUnitFrameChart C σ q).frame
      (complexFibreCanonicalUnitFrame C σ) p hp.2 (by trivial) = 1 :=
    complexLineTransitionAt_self C σ (complexFibreCanonicalUnitFrame C σ) p hp.2
  rw [hc, one_mul] at h
  exact h.symm

/-- On every unit chart target, the global scalar is precisely the
section's original smooth coefficient. -/
theorem complexFibreUnitCoreScalarValue_in_chart
    (s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O)
    (q : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)).target) :
    complexFibreUnitCoreScalarValue C σ hSmooth s
      ((complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q)).symm z) =
      s.val (complexFibreCanonicalUnitFrameChart C σ q) ⟨z, hz⟩ := by
  let i := complexFibreCanonicalUnitFrameChart C σ q
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  rw [complexFibreUnitCoreScalarValue_unitFrame C σ hSmooth s q (φ.symm z)
    (φ.map_target hz)]
  apply congrArg (s.val i)
  apply Subtype.ext
  exact φ.right_inv hz

/-- Descent and the already supplied smooth coefficient representatives
prove actual global manifold smoothness of the recovered scalar. -/
theorem complexFibreUnitCoreScalarValue_smooth
    (s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (complexFibreUnitCoreScalarValue C σ hSmooth s) := by
  letI := complexFibreChartedSpace C σ hSmooth
  intro p
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  obtain ⟨F, hF, hFs⟩ := s.property.1 i
  have hFpoint := hF.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))
  have hlocal : complexFibreUnitCoreScalarValue C σ hSmooth s =ᶠ[𝓝 p]
      (fun q => F (φ q)) := by
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    exact (complexFibreUnitCoreScalarValue_unitFrame C σ hSmooth s p q hq).trans
      (hFs ⟨φ q, φ.map_source hq⟩).symm
  have hcont : ContinuousAt (complexFibreUnitCoreScalarValue C σ hSmooth s) p :=
    (hFpoint.continuousAt.comp (φ.continuousAt hp)).congr_of_eventuallyEq hlocal
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hcont, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (complexFibreUnitCoreScalarValue C σ hSmooth s ∘ φ.symm)
    (Set.range (id : ℂ → ℂ)) (φ p)
  have heq : (complexFibreUnitCoreScalarValue C σ hSmooth s ∘ φ.symm)
      =ᶠ[𝓝 (φ p)] F := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with z hz
    exact (complexFibreUnitCoreScalarValue_in_chart C σ hSmooth s p z hz).trans
      (hFs ⟨z, hz⟩).symm
  exact (hFpoint.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The actual recovered global scalar, complex-linearly in the section. -/
def complexFibreUnitCoreToScalar :
    complexFibreSmoothLineZeroSubmodule C σ hSmooth O →ₗ[ℂ]
      complexFibreSmoothScalarSubmodule C σ hSmooth where
  toFun s := ⟨complexFibreUnitCoreScalarValue C σ hSmooth s,
    complexFibreUnitCoreScalarValue_smooth C σ hSmooth s⟩
  map_add' s t := by
    apply Subtype.ext
    funext p
    rfl
  map_smul' a s := by
    apply Subtype.ext
    funext p
    rfl

theorem complexFibreUnitCoreToScalar_leftInverse :
    Function.LeftInverse (complexFibreUnitCoreToScalar C σ hSmooth)
      (complexFibreScalarToUnitCore C σ hSmooth) := by
  intro f
  apply Subtype.ext
  funext p
  exact complexFibreScalarToUnitCore_unitFrame C σ hSmooth f p

theorem complexFibreUnitCoreToScalar_rightInverse :
    Function.RightInverse (complexFibreUnitCoreToScalar C σ hSmooth)
      (complexFibreScalarToUnitCore C σ hSmooth) := by
  intro s
  apply Subtype.ext
  funext i z
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  let p := φ.symm z.val
  have hp : p ∈ φ.source := φ.map_target z.property
  have h := complexFibreUnitCoreScalarValue_frame C σ hSmooth s i p hp
  have harg : (⟨φ p, φ.map_source hp⟩ : {w : ℂ // w ∈ φ.target}) = z := by
    apply Subtype.ext
    exact φ.right_inv z.property
  rw [harg] at h
  rw [complexFibreScalarToUnitCore_apply C σ hSmooth
    (complexFibreUnitCoreToScalar C σ hSmooth s) i z.val z.property,
    complexFibreCanonicalUnitCoefficient_eq_at C σ hSmooth i z.val z.property]
  exact h.symm

/-- The original scalar and canonical unit-line smooth cores are genuinely
complex-linearly equivalent; neither inverse is supplied as an assumption. -/
def complexFibreScalarUnitCoreEquiv :
    complexFibreSmoothScalarSubmodule C σ hSmooth ≃ₗ[ℂ]
      complexFibreSmoothLineZeroSubmodule C σ hSmooth O :=
  LinearEquiv.ofLinear (complexFibreScalarToUnitCore C σ hSmooth)
    (complexFibreUnitCoreToScalar C σ hSmooth)
    (LinearMap.ext (fun s => complexFibreUnitCoreToScalar_rightInverse C σ hSmooth s))
    (LinearMap.ext (fun f => complexFibreUnitCoreToScalar_leftInverse C σ hSmooth f))

end ArithCoh.Archimedean
