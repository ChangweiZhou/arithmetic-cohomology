import FaltingsRRComplexFibreConnectedIdentity
import FaltingsRRActualRestrictionMapNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison
import RequestProject.DRR.Divisor.PositiveTwistCommonFramesCore
import RequestProject.DRR.Divisor.AffineCommonFramesCore
import RequestProject.DRR.Divisor.TwistTensorCore
import RequestProject.DRR.Divisor.TwistLocalFramesCore
import RequestProject.ProjectiveFiniteness.ModuleSections

/-! A non-constant regular section with a pole at a single point.

Iterating the actual positive twist `N ↦ N(x)` (common-frame inverse ideal
cocycle) at an actual complex point `x` and the actual point insertion
sequence gives `χ(O(nx)) = χ(O) + n`. Since `h⁰(O) = 1` (derived), some
global section of `O(nx)`, `n = h¹(O) + 1`, is not in the image of the
constants. Away from `x` the iterated inclusion `O → O(nx)` is bijective on
sections, so the restriction of that section is a regular function on the
complement of `x`; it is not constant because sections of a line on the
integral fibre are determined on a nonempty open. Combined with the analytic
reduction and the identity principle this proves connectedness. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Topology
open TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.Projective ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology ArithCoh.TwistGeneration
open scoped Classical

local macro "unitConstantsP%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalUnitConstants
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Linear algebra of the six-term sequence -/

theorem finrank_six_term {A B Q A' B' : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ Q]
    [FiniteDimensional ℂ A'] [FiniteDimensional ℂ B']
    (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A') (f' : A' →ₗ[ℂ] B')
    (hf : Function.Injective f) (h1 : Function.Exact f g) (h2 : Function.Exact g δ)
    (h3 : Function.Exact δ f') (hf' : Function.Surjective f') :
    (Module.finrank ℂ B : ℤ) - Module.finrank ℂ B' =
      (Module.finrank ℂ A : ℤ) - Module.finrank ℂ A' + Module.finrank ℂ Q := by
  have eB := LinearMap.finrank_range_add_finrank_ker g
  have eQ := LinearMap.finrank_range_add_finrank_ker δ
  have eA' := LinearMap.finrank_range_add_finrank_ker f'
  rw [LinearMap.exact_iff.mp h1, LinearMap.finrank_range_of_inj hf] at eB
  rw [LinearMap.exact_iff.mp h2] at eQ
  rw [LinearMap.exact_iff.mp h3, LinearMap.range_eq_top.mpr hf', finrank_top] at eA'
  omega

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance connectedPolePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Euler characteristic of the original complex-fibre cohomology. -/
def complexFibreChi (M : (complexFibre C σ).Modules) : ℤ :=
  (Module.finrank ℂ (pointH C σ M 0) : ℤ) - Module.finrank ℂ (pointH C σ M 1)

theorem complexFibreChi_congr {M M' : (complexFibre C σ).Modules} (e : M ≅ M') :
    complexFibreChi C σ M = complexFibreChi C σ M' := by
  unfold complexFibreChi
  rw [(cohomologyEquiv (baseHom (complexFibreMap C σ)) e 0).finrank_eq,
    (cohomologyEquiv (baseHom (complexFibreMap C σ)) e 1).finrank_eq]

/-- The actual point insertion raises the Euler characteristic by one. -/
theorem complexFibreChi_twistDown (p : ComplexRationalPoint C σ)
    (M : (complexFibre C σ).Modules) (hM : LocallyRankOne M)
    (hMd : LocallyRankOne (twistDown p.val M)) :
    complexFibreChi C σ M = complexFibreChi C σ (twistDown p.val M) + 1 := by
  letI : FiniteDimensional ℂ (pointH C σ M 0) := complexFibre_line_cohomology_finite C σ M hM 0
  letI : FiniteDimensional ℂ (pointH C σ M 1) := complexFibre_line_cohomology_finite C σ M hM 1
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val M) 0) :=
    complexFibre_line_cohomology_finite C σ _ hMd 0
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val M) 1) :=
    complexFibre_line_cohomology_finite C σ _ hMd 1
  letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val M) 0) :=
    supportedH0PointFibre_finite (complexFibreMap C σ) p.val p.property M hM
  have hQ : Module.finrank ℂ (pointH C σ (restrictQuot p.val M) 0) = 1 :=
    supportedH0PointFibre_finrank_one (complexFibreMap C σ) p.val p.property M hM
  have h := finrank_six_term (pointInclusion C σ p M 0) (pointRestriction C σ p M 0)
    (pointConnecting C σ p M hM) (pointInclusion C σ p M 1)
    (pointInclusion_zero_injective C σ p M hM)
    (pointInclusion_restriction_exact C σ p M hM 0)
    (pointRestriction_connecting_exact C σ p M hM)
    (pointConnecting_inclusion_exact C σ p M hM)
    (pointInclusion_one_surjective C σ p M hM)
  unfold complexFibreChi
  rw [h, hQ]
  push_cast
  ring

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

theorem complexFibreUnit_locallyRankOne :
    LocallyRankOne (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : (complexFibre C σ).Opens).ι⟩⟩

include hSmooth in
/-- The actual ideal sheaf of a complex point is a line. -/
theorem complexPointIdealSheaf_locallyRankOne (x : ComplexRationalPoint C σ) :
    LocallyRankOne (immersionIdealSheaf x.val) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : IsClosedImmersion x.val := by
    haveI : IsClosedImmersion (x.val ≫ complexFibreMap C σ) := by
      rw [x.property]
      infer_instance
    exact IsClosedImmersion.of_comp x.val (complexFibreMap C σ)
  exact locallyRankOne_of_iso (originalClosedImmersion_idealModulesIso x.val)
    (invertibleIdeal_toModules_locallyRankOne x.val.ker
      (smoothCurveSection_idealIsInvertible (complexFibreMap C σ) x.val x.property))

/-! ### The tower `O(nx)` -/

/-- The tower of actual positive twists at `x`. -/
def complexPointTower (x : ComplexRationalPoint C σ) :
    ℕ → {N : (complexFibre C σ).Modules // LocallyRankOne N}
  | 0 => ⟨SheafOfModules.unit (complexFibre C σ).ringCatSheaf,
      complexFibreUnit_locallyRankOne C σ⟩
  | k + 1 =>
    ⟨(commonFrames (complexPointTower x k).1 (immersionIdealSheaf x.val)
        (complexPointTower x k).2 (complexPointIdealSheaf_locallyRankOne C σ hSmooth x)).invGF,
      CommonFrames.invGF_locallyRankOne _⟩

/-- `N(x)(-x) ≅ N` on the tower. -/
def complexPointTowerDownIso (x : ComplexRationalPoint C σ) (k : ℕ) :
    twistDown x.val (complexPointTower C σ hSmooth x (k + 1)).1 ≅
      (complexPointTower C σ hSmooth x k).1 :=
  (twistDownIdealTensorIso x.val _ (complexPointTower C σ hSmooth x (k + 1)).2).symm ≪≫
    CommonFrames.tensorInvGFIso _

/-- The actual inclusion `N ⟶ N(x)`. -/
def complexPointTowerUp (x : ComplexRationalPoint C σ) (k : ℕ) :
    (complexPointTower C σ hSmooth x k).1 ⟶ (complexPointTower C σ hSmooth x (k + 1)).1 :=
  (complexPointTowerDownIso C σ hSmooth x k).inv ≫ kernel.ι _

/-- The iterated inclusion `O ⟶ O(nx)`. -/
def complexPointTowerIncl (x : ComplexRationalPoint C σ) :
    ∀ n : ℕ, (SheafOfModules.unit (complexFibre C σ).ringCatSheaf : (complexFibre C σ).Modules) ⟶
      (complexPointTower C σ hSmooth x n).1
  | 0 => 𝟙 _
  | n + 1 => complexPointTowerIncl x n ≫ complexPointTowerUp C σ hSmooth x n

theorem complexPointTower_chi (x : ComplexRationalPoint C σ) (n : ℕ) :
    complexFibreChi C σ (complexPointTower C σ hSmooth x n).1 =
      complexFibreChi C σ (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) + n := by
  induction n with
  | zero => simp [complexPointTower]
  | succ k ih =>
    have hd : LocallyRankOne (twistDown x.val (complexPointTower C σ hSmooth x (k + 1)).1) :=
      locallyRankOne_of_iso (complexPointTowerDownIso C σ hSmooth x k)
        (complexPointTower C σ hSmooth x k).2
    rw [complexFibreChi_twistDown C σ x _ (complexPointTower C σ hSmooth x (k + 1)).2 hd,
      complexFibreChi_congr C σ (complexPointTowerDownIso C σ hSmooth x k), ih]
    push_cast
    ring

variable (hGI : GeometricallyIrreducible (genericFibreMap C))

include hGI in
/-- Some global section of `O(nx)` is not in the image of the constants. -/
theorem complexPointTower_exists_nonconstant (x : ComplexRationalPoint C σ) :
    ∃ n : ℕ, ∃ s : Γ((complexPointTower C σ hSmooth x n).1, ⊤),
      s ∉ Set.range (Scheme.Modules.Hom.app (complexPointTowerIncl C σ hSmooth x n) ⊤) := by
  let O := SheafOfModules.unit (complexFibre C σ).ringCatSheaf
  obtain ⟨g, hg⟩ : ∃ g, Module.finrank ℂ (pointH C σ O 1) = g := ⟨_, rfl⟩
  refine ⟨g + 1, ?_⟩
  let N := (complexPointTower C σ hSmooth x (g + 1)).1
  have hN := (complexPointTower C σ hSmooth x (g + 1)).2
  have hO : Module.finrank ℂ (pointH C σ O 0) = 1 :=
    (unitConstantsP% originalComplexUnitH0_finrank) C σ hSmooth hGI
  letI : FiniteDimensional ℂ (pointH C σ O 0) :=
    complexFibre_line_cohomology_finite C σ O (complexFibreUnit_locallyRankOne C σ) 0
  letI : FiniteDimensional ℂ (pointH C σ N 0) := complexFibre_line_cohomology_finite C σ N hN 0
  have hchi : complexFibreChi C σ N = complexFibreChi C σ O + ((g + 1 : ℕ) : ℤ) :=
    complexPointTower_chi C σ hSmooth x (g + 1)
  have hge : 2 ≤ Module.finrank ℂ (pointH C σ N 0) := by
    unfold complexFibreChi at hchi
    rw [hO, hg] at hchi
    have : (0 : ℤ) ≤ Module.finrank ℂ (pointH C σ N 1) := Int.natCast_nonneg _
    have h2 : (2 : ℤ) ≤ Module.finrank ℂ (pointH C σ N 0) := by
      push_cast at hchi
      omega
    exact_mod_cast h2
  let J := cohomologyLinearMap (baseHom (complexFibreMap C σ))
    (complexPointTowerIncl C σ hSmooth x (g + 1)) 0
  have hrange : Module.finrank ℂ (LinearMap.range J) ≤ 1 :=
    (LinearMap.finrank_range_le J).trans hO.le
  have hne : LinearMap.range J ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hrange
    change Module.finrank ℂ (pointH C σ N 0) ≤ 1 at hrange
    omega
  obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range J := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.mpr fun y _ => h y)
  refine ⟨H0AddEquiv (modAb N) ⊤ y, ?_⟩
  rintro ⟨u, hu⟩
  apply hy
  refine ⟨(H0AddEquiv (modAb O) ⊤).symm u, ?_⟩
  apply (H0AddEquiv (modAb N) ⊤).injective
  rw [actualRRH0Map_sections, AddEquiv.apply_symm_apply]
  exact hu

/-! ### Sections away from the point -/

theorem modulesHom_app_resL {M N : (complexFibre C σ).Modules} (φ : M ⟶ N)
    {V W : (complexFibre C σ).Opens} (h : W ≤ V) (y : Γ(M, V)) :
    φ.app W (resL M h y) = resL N h (φ.app V y) := by
  have := φ.mapPresheaf.naturality (homOfLE h).op
  exact ConcreteCategory.congr_hom this y

theorem modulesIso_inv_hom_app {M N : (complexFibre C σ).Modules} (e : M ≅ N)
    (U : (complexFibre C σ).Opens) (y : Γ(M, U)) : e.inv.app U (e.hom.app U y) = y := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
  rfl

/-- The complement of a complex point, as an algebraic open. -/
def complexPointComplement (x : ComplexRationalPoint C σ) : (complexFibre C σ).Opens :=
  ⟨{y | y ≠ x.val default}, by
    have hcl : IsClosed (Set.range x.val.base) := by
      letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
      haveI : IsClosedImmersion x.val := by
        haveI : IsClosedImmersion (x.val ≫ complexFibreMap C σ) := by
          rw [x.property]
          infer_instance
        exact IsClosedImmersion.of_comp x.val (complexFibreMap C σ)
      exact x.val.isClosedEmbedding.isClosed_range
    have heq : {y | y ≠ x.val default} = (Set.range x.val.base)ᶜ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_range, not_exists]
      constructor
      · intro hy z hz
        apply hy
        rw [← hz]
        exact congrArg _ (Subsingleton.elim _ _)
      · intro hy hyx
        exact hy default hyx.symm
    rw [heq]
    exact hcl.isOpen_compl⟩

theorem complexPointComplement_preimage (x : ComplexRationalPoint C σ)
    {W : (complexFibre C σ).Opens} (hW : W ≤ complexPointComplement C σ x) :
    x.val ⁻¹ᵁ W ≤ ⊥ := by
  intro y hy
  have h := hW hy
  exact absurd (congrArg x.val.base (Subsingleton.elim y default)) h

/-- Sections of the supported quotient vanish off the point. -/
theorem complexPoint_restrictQuot_sections_eq (x : ComplexRationalPoint C σ)
    (M : (complexFibre C σ).Modules) {W : (complexFibre C σ).Opens}
    (hW : W ≤ complexPointComplement C σ x) (a b : Γ(restrictQuot x.val M, W)) : a = b := by
  let F := (Scheme.Modules.pullback x.val).obj M
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩ (fun i : Empty => i.elim)
    (x.val ⁻¹ᵁ W) (fun i => i.elim)
    (fun y hy => absurd (complexPointComplement_preimage C σ x hW hy) (by simp)) a b
    (fun i => i.elim)

theorem complexPointTowerUp_surjective (x : ComplexRationalPoint C σ) (k : ℕ)
    {W : (complexFibre C σ).Opens} (hW : W ≤ complexPointComplement C σ x)
    (y : Γ((complexPointTower C σ hSmooth x (k + 1)).1, W)) :
    ∃ z, (complexPointTowerUp C σ hSmooth x k).app W z = y := by
  obtain ⟨t, ht⟩ := ArithCoh.ProjectiveFiniteness.exists_kernel_section
    ((Scheme.Modules.pullbackPushforwardAdjunction x.val).unit.app
      (complexPointTower C σ hSmooth x (k + 1)).1) W y
    (complexPoint_restrictQuot_sections_eq C σ x _ hW _ _)
  refine ⟨(complexPointTowerDownIso C σ hSmooth x k).hom.app W t, ?_⟩
  rw [complexPointTowerUp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    modulesIso_inv_hom_app]
  exact ht

theorem complexPointTowerIncl_surjective (x : ComplexRationalPoint C σ) (n : ℕ)
    {W : (complexFibre C σ).Opens} (hW : W ≤ complexPointComplement C σ x)
    (y : Γ((complexPointTower C σ hSmooth x n).1, W)) :
    ∃ f, Scheme.Modules.Hom.app (complexPointTowerIncl C σ hSmooth x n) W f = y := by
  induction n with
  | zero => exact ⟨y, rfl⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := complexPointTowerUp_surjective C σ hSmooth x k hW y
    obtain ⟨f, hf⟩ := ih z
    refine ⟨f, ?_⟩
    change Scheme.Modules.Hom.app ((complexPointTowerIncl C σ hSmooth x k) ≫
      complexPointTowerUp C σ hSmooth x k) W f = y
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hf, hz]

/-- Sections of a line on the integral fibre are determined on any nonempty open. -/
theorem line_section_eq_zero_of_res [IsIntegral (complexFibre C σ)]
    (M : (complexFibre C σ).Modules) (hM : LocallyRankOne M)
    {U W : (complexFibre C σ).Opens} (hWU : W ≤ U) (hW : (W : Set (complexFibre C σ)).Nonempty)
    (a : Γ(M, U)) (ha : resL M hWU a = 0) : a = 0 := by
  have hloc : ∀ y : U, ∃ (T : (complexFibre C σ).Opens) (hTU : T ≤ U), y.val ∈ T ∧
      resL M hTU a = resL M hTU 0 := by
    intro y
    obtain ⟨V, hyV, ⟨e⟩⟩ := hM y.val
    let A := lineCoordinatesOfRestrictionIso e
    let T := U ⊓ V
    have hTU : T ≤ U := inf_le_left
    refine ⟨T, hTU, ⟨y.property, hyV⟩, ?_⟩
    rw [map_zero]
    obtain ⟨z, hzT, hzW⟩ := nonempty_preirreducible_inter T.isOpen W.isOpen
      ⟨y.val, y.property, hyV⟩ hW
    haveI : Nonempty (T ⊓ W : (complexFibre C σ).Opens) := ⟨⟨z, hzT, hzW⟩⟩
    have hTW : T ⊓ W ≤ T := inf_le_left
    have hc : resO hTW (A.e T inf_le_right (resL M hTU a)) = 0 := by
      rw [← A.res T (T ⊓ W) inf_le_right hTW]
      change A.e (T ⊓ W) _ (resL M hTW (resL M hTU a)) = 0
      rw [resL_resL]
      have : resL M (hTW.trans hTU) a = resL M (inf_le_right : T ⊓ W ≤ W) (resL M hWU a) := by
        rw [resL_resL]
      rw [this, ha, map_zero, map_zero]
    have hc0 : A.e T inf_le_right (resL M hTU a) = 0 := by
      apply map_injective_of_isIntegral (complexFibre C σ) (homOfLE hTW)
      exact hc.trans (map_zero _).symm
    exact (A.e T inf_le_right).injective (hc0.trans (map_zero _).symm)
  choose T hTU hyT he using hloc
  have hcover : U ≤ ⨆ y, T y := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyT ⟨y, hy⟩⟩
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ T U
    (fun y => homOfLE (hTU y)) hcover a 0 he

/-- Distinct genuine complex points have distinct underlying scheme points. -/
theorem complexRationalPoint_eq_of_val_default (q x : ComplexRationalPoint C σ)
    (h : q.val default = x.val default) : q = x := by
  obtain ⟨_, ⟨D, hD, rfl⟩, hxD, -⟩ :=
    (complexFibre C σ).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (x.val default)) isOpen_univ
  have hqD : q.val default ∈ D := h ▸ hxD
  let r := complexRationalPointLift C σ D q hqD
  let r' := complexRationalPointLift C σ D x hxD
  have hrr : r = r' := by
    apply complexAffinePoint_eq_of_eval C σ D hD
    intro a
    let c := AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r' a
    let b := a - (affineSectionScalarMap (complexFibreMap C σ) D).hom c
    have hb' : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r' b = 0 := by
      rw [complexPointEval_sub]
      change c - AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r'
        ((affineSectionScalarMap (complexFibreMap C σ) D) c) = 0
      rw [sectionEvaluation_affineSectionScalarMap, sub_self]
    have hb : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r b = 0 := by
      by_contra hne
      have h1 := (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen
        (complexFibreMap C σ) r b).mp hne
      rw [complexRationalPointLift_val_comp] at h1
      have h2 : (r'.1 ≫ Scheme.Opens.ι (X := complexFibre C σ) D) default ∈ (complexFibre C σ).basicOpen b := by
        rw [complexRationalPointLift_val_comp, ← h]
        exact h1
      exact (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen
        (complexFibreMap C σ) r' b).mpr h2 hb'
    rw [complexPointEval_sub] at hb
    change AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a -
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r
        ((affineSectionScalarMap (complexFibreMap C σ) D) c) = 0 at hb
    rw [sectionEvaluation_affineSectionScalarMap] at hb
    exact sub_eq_zero.mp hb
  rw [← complexRationalPointLift_inclusion C σ D q hqD,
    ← complexRationalPointLift_inclusion C σ D x hxD]
  exact congrArg _ hrr

theorem complexUnitLineConst_res (c : ℂ) {W : (complexFibre C σ).Opens} :
    resL (complexUnitLine C σ) (le_top : W ≤ ⊤) (complexUnitLineConst C σ ⊤ c) =
      complexUnitLineConst C σ W c := by
  apply ((complexUnitLineFrame C σ).e W le_top).injective
  have hr := (complexUnitLineFrame C σ).res ⊤ W le_top le_top (complexUnitLineConst C σ ⊤ c)
  refine Eq.trans hr ?_
  rw [complexUnitLineConst, complexUnitLineConst, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  rw [← affineSectionScalarMap_restrict (complexFibreMap C σ) (le_top : W ≤ ⊤)]
  rfl

include hSmooth hGI in
/-- **The algebraic pole input**: a non-constant regular section on the
complement of each complex point. -/
theorem complexRationalPoint_exists_pole (x : ComplexRationalPoint C σ) :
    ∃ W : (complexFibre C σ).Opens,
      (∀ q : ComplexRationalPoint C σ, q ≠ x → q.val default ∈ W) ∧
        ∃ s : Γ(complexUnitLine C σ, W), ∀ c : ℂ, s ≠ complexUnitLineConst C σ W c := by
  haveI := complexFibre_isIntegral_of_smooth_geometricallyIrreducible C σ hSmooth hGI
  let W := complexPointComplement C σ x
  refine ⟨W, fun q hq h => hq (complexRationalPoint_eq_of_val_default C σ q x h), ?_⟩
  obtain ⟨n, s, hs⟩ := complexPointTower_exists_nonconstant C σ hSmooth hGI x
  let N := (complexPointTower C σ hSmooth x n).1
  let j := complexPointTowerIncl C σ hSmooth x n
  let P := pullbackUnitIso (complexFibreι C σ)
  have hWtop : W ≤ ⊤ := le_top
  obtain ⟨f, hf⟩ := complexPointTowerIncl_surjective C σ hSmooth x n (le_refl W)
    (resL N hWtop s)
  refine ⟨P.inv.app W f, fun c hc => hs ?_⟩
  refine ⟨P.hom.app ⊤ (complexUnitLineConst C σ ⊤ c), ?_⟩
  -- the difference restricts to zero on the nonempty open `W`
  have hWne : (W : Set (complexFibre C σ)).Nonempty := by
    obtain ⟨q, hq⟩ : ∃ q : ComplexRationalPoint C σ, q ≠ x := by
      by_contra hall
      push_neg at hall
      apply complexRationalPoint_singleton_not_mem_nhds C σ hSmooth x
      have : ({x} : Set (ComplexRationalPoint C σ)) = Set.univ :=
        Set.eq_univ_of_forall (fun q => hall q)
      rw [this]
      exact Filter.univ_mem
    exact ⟨q.val default, fun h => hq (complexRationalPoint_eq_of_val_default C σ q x h)⟩
  have hfc : f = P.hom.app W (complexUnitLineConst C σ W c) := by
    rw [← hc, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, P.inv_hom_id]
    rfl
  have hzero : resL N hWtop (Scheme.Modules.Hom.app j ⊤ (P.hom.app ⊤ (complexUnitLineConst C σ ⊤ c)) - s) = 0 := by
    rw [map_sub, ← modulesHom_app_resL, ← modulesHom_app_resL]
    erw [complexUnitLineConst_res C σ c (W := W)]
    rw [← hfc]
    erw [hf]
    rw [sub_self]
  have := line_section_eq_zero_of_res C σ N (complexPointTower C σ hSmooth x n).2 hWtop hWne _
    hzero
  exact sub_eq_zero.mp this

include hSmooth hGI in
/-- **Connectedness of the complex points**, from the fixed generic smooth and
geometrically irreducible hypotheses. -/
theorem complexRationalPoint_preconnected :
    PreconnectedSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_preconnected_of_pole C σ hSmooth hGI
    (complexRationalPoint_exists_pole C σ hSmooth hGI)

end ArithCoh.Faltings.RiemannRochConstruction
