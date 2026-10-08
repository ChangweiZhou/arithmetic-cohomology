module

public import RequestProject.Archimedean.ComplexFibreOpenLineDbar
public import RequestProject.Archimedean.ComplexFibreLineDbarKernel
public import RequestProject.Archimedean.ComplexFibreLineDescentSheaves
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# The intrinsic holomorphic coefficient-line sheaf

On every actual analytic open, holomorphicity is defined by analytic ambient
representatives agreeing with the literal chart-target coefficients. The
Cauchy--Riemann theorem identifies this independently defined condition with
the kernel of the actual open dbar map. Restriction and genuine analytic gluing
construct the holomorphic coefficient-line sheaf. Its inclusion is the
categorical kernel of the constructed morphism of smooth line sheaves.
No local-surjectivity, GAGA, fineness, Hodge, or cohomology theorem is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace Opposite
open CategoryTheory.Limits
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance holomorphicLineSheafPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (Ω : ComplexFibreAnalyticOpen C σ)

/-- The map on an actual analytic open is zero precisely when all its literal local forms vanish
on the actual chart targets. -/
theorem complexFibreOpenLineDbar_eq_zero_iff_localDbarForm
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) :
    letI := complexRationalPointTopology C σ
    complexFibreOpenLineDbar C σ hSmooth L Ω f = 0 ↔
      ∀ i z, z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target →
        localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z = 0 := by
  letI := complexRationalPointTopology C σ
  constructor
  · intro h i z hz
    calc
      localDbarForm (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i) z =
          (complexFibreOpenLineDbar C σ hSmooth L Ω f).val i ⟨z, hz⟩ :=
        (complexFibreOpenLineDbar_apply C σ hSmooth L Ω f i z hz).symm
      _ = 0 := by rw [h]; rfl
  · intro h
    apply Subtype.ext
    funext i z
    exact h i z.val z.property

/-- The actual open dbar kernel consists exactly of coefficients that are
complex differentiable on every open chart target. -/
theorem complexFibreOpenLineDbar_eq_zero_iff_differentiableOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) :
    letI := complexRationalPointTopology C σ
    complexFibreOpenLineDbar C σ hSmooth L Ω f = 0 ↔
      ∀ i, DifferentiableOn ℂ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i)
        (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreOpenLineDbar_eq_zero_iff_localDbarForm]
  exact forall_congr' fun i => localDbarForm_eq_zero_on_iff_differentiableOn
    (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target
    ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).1.differentiableOn
      (by simp))

/-- Holomorphicity follows from the zero actual derivative, using smoothness
already belonging to the input section and the open chart targets. -/
theorem complexFibreOpenLineDbar_eq_zero_iff_analyticOnNhd
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) :
    letI := complexRationalPointTopology C σ
    complexFibreOpenLineDbar C σ hSmooth L Ω f = 0 ↔
      ∀ i, AnalyticOnNhd ℂ (complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i)
        (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreOpenLineDbar_eq_zero_iff_differentiableOn]
  exact forall_congr' fun i =>
    (Complex.analyticOnNhd_iff_differentiableOn
      (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target).symm

/-- Any ambient representatives of the same actual target coefficients give
the same holomorphic-kernel criterion. No extra smoothness assumption on these
representatives is needed, since equality is on an open target. -/
theorem complexFibreOpenLineDbar_eq_zero_iff_analyticOnNhd_of_representatives
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (F : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ) :
    letI := complexRationalPointTopology C σ
    (∀ i (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target}),
      F i z.val = f.val i z) →
    (complexFibreOpenLineDbar C σ hSmooth L Ω f = 0 ↔
      ∀ i, AnalyticOnNhd ℂ (F i) (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target) := by
  letI := complexRationalPointTopology C σ
  intro hF
  rw [complexFibreOpenLineDbar_eq_zero_iff_analyticOnNhd]
  apply forall_congr'
  intro i
  apply analyticOnNhd_congr (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target
  intro z hz
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 ⟨z, hz⟩).trans
    (hF i ⟨z, hz⟩).symm

/-- Intrinsic holomorphicity of the actual target-valued coefficient family:
every chart coefficient has an analytic representative on that chart target. -/
def ComplexFibreOpenLineZeroHolomorphic
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) : Prop := by
  letI := complexRationalPointTopology C σ
  exact ∀ i, ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target ∧
      ∀ z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).target},
        F z.val = f.val i z

/-- The representative-free analytic coefficient condition is precisely the
kernel condition for the constructed open line-valued differential. -/
theorem complexFibreOpenLineDbar_eq_zero_iff_holomorphic
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) :
    complexFibreOpenLineDbar C σ hSmooth L Ω f = 0 ↔
      ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L Ω f := by
  letI := complexRationalPointTopology C σ
  rw [complexFibreOpenLineDbar_eq_zero_iff_analyticOnNhd]
  constructor
  · intro h i
    exact ⟨complexFibreOpenLineZeroRepresentative C σ hSmooth L Ω f i, h i,
      (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2⟩
  · intro h i
    rcases h i with ⟨F, hFa, hFf⟩
    apply AnalyticOnNhd.congr (complexFibreOpenLineFrameChart C σ hSmooth L Ω i).open_target hFa
    intro z hz
    exact (hFf ⟨z, hz⟩).trans
      ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L Ω f i).2 ⟨z, hz⟩).symm

/-- The subspace whose carrier is actual holomorphic target coefficients. Its
closure under the vector-space operations follows from the proved criterion. -/
def complexFibreOpenHolomorphicLineSubmodule :
    Submodule ℂ (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω) where
  carrier := {f | ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L Ω f}
  zero_mem' := (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω 0).mp
    (map_zero _)
  add_mem' := by
    intro f g hf hg
    apply (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω (f + g)).mp
    exact (LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L Ω)).add_mem
      ((complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω f).mpr hf)
      ((complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω g).mpr hg)
  smul_mem' := by
    intro a f hf
    apply (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω (a • f)).mp
    exact (LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L Ω)).smul_mem a
      ((complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω f).mpr hf)

/-- Literal equality between the intrinsic analytic coefficient subspace and
the kernel of the actual line-valued dbar map. -/
theorem complexFibreOpenHolomorphicLineSubmodule_eq_ker :
    complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω =
      LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L Ω) := by
  ext f
  exact (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω f).symm


variable {Ω}

/-- Analytic representatives restrict to the smaller actual open chart targets. -/
theorem complexFibreOpenLineZeroHolomorphic_restrict
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L Ω)
    (hf : ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L Ω f) :
    ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L Ω'
      (complexFibreOpenLineZeroRestrict C σ hSmooth L h f) := by
  intro i
  obtain ⟨F, hF, hFf⟩ := hf i
  exact ⟨F, hF.mono (complexFibreOpenLineFrameChart_target_mono C σ hSmooth L h i),
    fun z => hFf ⟨z.val, complexFibreOpenLineFrameChart_target_mono C σ hSmooth L h i z.property⟩⟩

/-- Actual restriction of the intrinsic holomorphic coefficient subspaces. -/
def complexFibreOpenHolomorphicLineRestrict
    {Ω' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) :
    complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω →ₗ[ℂ]
      complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω' where
  toFun f := ⟨complexFibreOpenLineZeroRestrict C σ hSmooth L h f.val,
    complexFibreOpenLineZeroHolomorphic_restrict C σ hSmooth L h f.val f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Holomorphic restrictions are literally the identity on the same open. -/
@[simp] theorem complexFibreOpenHolomorphicLineRestrict_id :
    complexFibreOpenHolomorphicLineRestrict C σ hSmooth L (le_refl Ω) = LinearMap.id := by
  ext f i z
  rfl

/-- Holomorphic restrictions compose in the actual contravariant order. -/
theorem complexFibreOpenHolomorphicLineRestrict_comp
    {Ω' Ω'' : ComplexFibreAnalyticOpen C σ} (h : Ω' ≤ Ω) (h' : Ω'' ≤ Ω') :
    (complexFibreOpenHolomorphicLineRestrict C σ hSmooth L h').comp
        (complexFibreOpenHolomorphicLineRestrict C σ hSmooth L h) =
      complexFibreOpenHolomorphicLineRestrict C σ hSmooth L (h'.trans h) := by
  ext f i z
  rfl

/-- The intrinsic holomorphic coefficient presheaf on all actual analytic opens. -/
def complexFibreHolomorphicLinePresheaf :
    TopCat.Presheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)) where
  obj Ω := ModuleCat.of ℂ (complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω.unop)
  map h := ModuleCat.ofHom
    (complexFibreOpenHolomorphicLineRestrict C σ hSmooth L (leOfHom h.unop))
  map_id Ω := by
    apply ModuleCat.hom_ext
    exact complexFibreOpenHolomorphicLineRestrict_id C σ hSmooth L
  map_comp h h' := by
    apply ModuleCat.hom_ext
    exact (complexFibreOpenHolomorphicLineRestrict_comp C σ hSmooth L
      (leOfHom h.unop) (leOfHom h'.unop)).symm

/-- Forgetting analytic representatives gives the genuine scalar presheaf inclusion. -/
def complexFibreHolomorphicLinePresheafInclusion :
    complexFibreHolomorphicLinePresheaf C σ hSmooth L ⟶
      complexFibreSmoothLineZeroPresheaf C σ hSmooth L where
  app Ω := ModuleCat.ofHom (complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω.unop).subtype
  naturality := by intros; rfl

/-- Holomorphic compatibility implies compatibility in the checked smooth sheaf. -/
theorem complexFibreHolomorphicLine_compatibleSmooth {ι : Type*}
    (U : ι → ComplexFibreAnalyticOpen C σ)
    (sf : ∀ a, complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreHolomorphicLinePresheaf C σ hSmooth L) U sf) :
    TopCat.Presheaf.IsCompatible
      (complexFibreSmoothLineZeroPresheaf C σ hSmooth L) U (fun a => (sf a).val) := by
  intro a b
  exact congrArg Subtype.val (hc a b)

/-- The checked smooth gluing of holomorphic coefficients is analytically
holomorphic. The proof is local equality with analytic representatives on the
cover members, independent of the derivative-kernel characterization. -/
theorem complexFibreHolomorphicLine_glue_holomorphic {ι : Type*}
    (U : ι → ComplexFibreAnalyticOpen C σ)
    (sf : ∀ a, complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L (U a))
    (hc : TopCat.Presheaf.IsCompatible
      (complexFibreHolomorphicLinePresheaf C σ hSmooth L) U sf) :
    ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L (iSup U)
      (complexFibreLineZeroGlue C σ hSmooth L U (fun a => (sf a).val)
        (complexFibreHolomorphicLine_compatibleSmooth C σ hSmooth L U sf hc)) := by
  classical
  let hs := complexFibreHolomorphicLine_compatibleSmooth C σ hSmooth L U sf hc
  let s := complexFibreLineZeroGlue C σ hSmooth L U (fun a => (sf a).val) hs
  intro i
  let G : ℂ → ℂ := fun z =>
    if hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (iSup U) i).target
    then s.val i ⟨z, hz⟩ else 0
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hz.2
    have hza : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (U a) i).target :=
      ⟨hz.1, ha⟩
    obtain ⟨F, hF, hFsf⟩ := (sf a).property i
    apply (hF z hza).congr
    filter_upwards
      [(complexFibreOpenLineFrameChart C σ hSmooth L (U a) i).open_target.mem_nhds hza]
      with y hy
    have hyU := complexFibreOpenLineFrameChart_target_mono C σ hSmooth L (le_iSup U a) i hy
    change F y = G y
    dsimp only [G]
    rw [dif_pos hyU]
    exact (hFsf ⟨y, hy⟩).trans
      (complexFibreLineValuesGlue_eq C σ hSmooth L U (fun a => (sf a).val.val)
        (complexFibreLineZero_compatibleValues C σ hSmooth L U _ hs) a i ⟨y, hyU⟩ hy).symm
  · intro z
    exact dif_pos z.property

/-- The intrinsic analytic coefficient presheaf has genuine unique gluing. -/
theorem complexFibreHolomorphicLinePresheaf_isSheaf :
    (complexFibreHolomorphicLinePresheaf C σ hSmooth L).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let hs := complexFibreHolomorphicLine_compatibleSmooth C σ hSmooth L U sf hc
  refine ⟨⟨complexFibreLineZeroGlue C σ hSmooth L U (fun a => (sf a).val) hs,
    complexFibreHolomorphicLine_glue_holomorphic C σ hSmooth L U sf hc⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    exact complexFibreLineZeroGlue_restrict C σ hSmooth L U (fun a => (sf a).val) hs a
  · intro s hss
    apply Subtype.ext
    apply Subtype.ext
    funext i z
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp z.property.2
    have hza : z.val ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (U a) i).target :=
      ⟨z.property.1, ha⟩
    have hval := congrArg
      (fun t : complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L (U a) =>
        t.val.val i ⟨z.val, hza⟩) (hss a)
    exact hval.trans (complexFibreLineValuesGlue_eq C σ hSmooth L U (fun a => (sf a).val.val)
      (complexFibreLineZero_compatibleValues C σ hSmooth L U _ hs) a i z hza).symm

/-- The genuine holomorphic coefficient-line sheaf on the actual complex fibre. -/
def complexFibreHolomorphicLineSheaf :
    TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)) :=
  ⟨complexFibreHolomorphicLinePresheaf C σ hSmooth L,
    complexFibreHolomorphicLinePresheaf_isSheaf C σ hSmooth L⟩

/-- The standard preadditive structure transported across the TopCat sheaf
wrapper, enabling the actual zero morphism and categorical kernel statement. -/
instance complexFibreLineSheafPreadditive :
    Preadditive (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ))) := by
  unfold TopCat.Sheaf
  infer_instance

/-- The actual dbar natural transformation is a morphism of the checked sheaves. -/
def complexFibreLineDbarSheafHom :
    complexFibreSmoothLineZeroSheaf C σ hSmooth L ⟶
      complexFibreSmoothLineOneSheaf C σ hSmooth L :=
  ⟨complexFibreLineDbarPresheafHom C σ hSmooth L⟩

/-- The inclusion retains precisely the underlying actual smooth coefficient family. -/
def complexFibreHolomorphicLineSheafInclusion :
    complexFibreHolomorphicLineSheaf C σ hSmooth L ⟶
      complexFibreSmoothLineZeroSheaf C σ hSmooth L :=
  ⟨complexFibreHolomorphicLinePresheafInclusion C σ hSmooth L⟩

/-- The intrinsic holomorphic inclusion is annihilated by the actual sheaf dbar. -/
theorem complexFibreHolomorphicLineSheafInclusion_comp_dbar :
    complexFibreHolomorphicLineSheafInclusion C σ hSmooth L ≫
      complexFibreLineDbarSheafHom C σ hSmooth L = 0 := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω.unop f.val).mpr
    f.property

/-- Factor an arbitrary sheaf morphism killed by the actual dbar through the
independently defined holomorphic coefficient sheaf. -/
def complexFibreHolomorphicLineSheafLift
    {S : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ))}
    (g : S ⟶ complexFibreSmoothLineZeroSheaf C σ hSmooth L)
    (hg : g ≫ complexFibreLineDbarSheafHom C σ hSmooth L = 0) :
    S ⟶ complexFibreHolomorphicLineSheaf C σ hSmooth L := by
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro Ω
    refine ModuleCat.ofHom
      { toFun := fun x => ⟨g.val.app Ω x, ?_⟩
        map_add' := fun x y => Subtype.ext ((g.val.app Ω).hom.map_add x y)
        map_smul' := fun a x => Subtype.ext ((g.val.app Ω).hom.map_smul a x) }
    apply (complexFibreOpenLineDbar_eq_zero_iff_holomorphic C σ hSmooth L Ω.unop _).mp
    exact congrArg (fun k : S ⟶ complexFibreSmoothLineOneSheaf C σ hSmooth L =>
      k.val.app Ω x) hg
  · intro U V h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun k : S.val.obj U ⟶
      (complexFibreSmoothLineZeroSheaf C σ hSmooth L).val.obj V => k x)
      (g.val.naturality h)

/-- The factorization recovers the original morphism exactly. -/
theorem complexFibreHolomorphicLineSheafLift_fac
    {S : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ))}
    (g : S ⟶ complexFibreSmoothLineZeroSheaf C σ hSmooth L)
    (hg : g ≫ complexFibreLineDbarSheafHom C σ hSmooth L = 0) :
    complexFibreHolomorphicLineSheafLift C σ hSmooth L g hg ≫
      complexFibreHolomorphicLineSheafInclusion C σ hSmooth L = g := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Actual kernel inclusion is a monomorphism of sheaves. -/
instance complexFibreHolomorphicLineSheafInclusion_mono :
    Mono (complexFibreHolomorphicLineSheafInclusion C σ hSmooth L) where
  right_cancellation := by
    intro S g h heq
    apply CategoryTheory.Sheaf.Hom.ext
    apply NatTrans.ext
    funext Ω
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun k : S ⟶ complexFibreSmoothLineZeroSheaf C σ hSmooth L =>
      k.val.app Ω x) heq

/-- The actual sheaf dbar kernel is the intrinsic analytic coefficient-line sheaf,
with its literal inclusion and the full categorical universal property. -/
def complexFibreHolomorphicLineSheaf_isKernel :
    IsLimit (KernelFork.ofι (complexFibreHolomorphicLineSheafInclusion C σ hSmooth L)
      (complexFibreHolomorphicLineSheafInclusion_comp_dbar C σ hSmooth L)) :=
  KernelFork.IsLimit.ofι' _ _ (fun g hg =>
    ⟨complexFibreHolomorphicLineSheafLift C σ hSmooth L g hg,
      complexFibreHolomorphicLineSheafLift_fac C σ hSmooth L g hg⟩)

/-- At the top open, the intrinsic analytic condition is precisely the already
checked global holomorphic coefficient condition. -/
theorem complexFibreOpenLineZeroHolomorphic_top_iff
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    ComplexFibreOpenLineZeroHolomorphic C σ hSmooth L ⊤ f ↔
      ComplexFibreLineZeroHolomorphic C σ hSmooth L
        (complexFibreOpenLineZeroTopEquiv C σ hSmooth L f) := by
  constructor
  · intro hf i
    obtain ⟨F, hF, hFf⟩ := hf i
    exact ⟨F, hF.mono (fun _ hz => ⟨hz, Set.mem_univ _⟩),
      fun z => hFf ⟨z.val, z.property, Set.mem_univ _⟩⟩
  · intro hf i
    obtain ⟨F, hF, hFf⟩ := hf i
    exact ⟨F, hF.mono (fun _ hz => hz.1), fun z => hFf ⟨z.val, z.property.1⟩⟩

/-- Global sections of the genuine holomorphic sheaf are the previously checked
global holomorphic coefficients, by the actual top-section comparison. -/
def complexFibreHolomorphicLineSheaf_topEquiv :
    ((complexFibreHolomorphicLineSheaf C σ hSmooth L).val.obj (op ⊤)) ≃ₗ[ℂ]
      complexFibreHolomorphicLineZeroSubmodule C σ hSmooth L where
  toFun f := ⟨complexFibreOpenLineZeroTopEquiv C σ hSmooth L f.val,
    (complexFibreOpenLineZeroHolomorphic_top_iff C σ hSmooth L f.val).mp f.property⟩
  invFun f := ⟨(complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm f.val,
    (complexFibreOpenLineZeroHolomorphic_top_iff C σ hSmooth L _).mpr (by
      change ComplexFibreLineZeroHolomorphic C σ hSmooth L
        ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L)
          ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm f.val))
      rw [LinearEquiv.apply_symm_apply]
      exact f.property)⟩
  left_inv f := by apply Subtype.ext; exact (complexFibreOpenLineZeroTopEquiv C σ hSmooth L).left_inv f.val
  right_inv f := by apply Subtype.ext; exact (complexFibreOpenLineZeroTopEquiv C σ hSmooth L).right_inv f.val
  map_add' f g := Subtype.ext ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).map_add f.val g.val)
  map_smul' a f := Subtype.ext ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).map_smul a f.val)

end ArithCoh.Archimedean
