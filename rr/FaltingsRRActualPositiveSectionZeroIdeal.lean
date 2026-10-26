import FaltingsRRActualPositiveSectionEquation
import FaltingsRRActualRestrictionDegree
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.ThetaFamily.OriginalFramedPullback
import RequestProject.TwistGeneration.InverseLineNativeIdealIsoCore
import RequestProject.Faltings.Calculus.IdealSheafAffinePullbackKernel

/-! SOURCE ONLY / UNCOMPILED. The zero ideal of the SAME positive singleton
section is the pullback of the SAME original prime ideal. The singleton word
retains both of its unit factors. The proof uses the original insertion
coordinate, actual pullback adjunction and chart isomorphism, and existing
affine ideal-sheaf comap formula. It does not assume the section is nonzero,
that the two primes differ, or any equation for its zero scheme. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Faltings.Calculus ArithCoh.TwistGeneration
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "positiveZeroLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "positiveZeroSection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "positiveZeroCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

/- The right-unit instance of the existing originalKernelLeftUnit_tmul body.
Only leftUnitor/rightUnitor and the argument order are changed. -/
private noncomputable local instance positiveZeroPresheafMonoidal {X : Scheme.{0}} :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

private theorem positiveZeroRightUnit_tmul {X : Scheme.{0}}
    (M : X.Modules) (W : X.Opens) (m : Γ(M, W)) (a : Γ(X, W)) :
    (sheafTensorRightUnitIso M).hom.app W
      (sheafTensorSection M (SheafOfModules.unit X.ringCatSheaf) W
        (m ⊗ₜ[Γ(X, W)] a)) = a • m := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  have h :
      sheafTensorHomEquiv M (SheafOfModules.unit X.ringCatSheaf) M
        (sheafTensorRightUnitIso M).hom =
      (MonoidalCategory.rightUnitor M.val).hom := by
    change A.homEquiv _ M
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (MonoidalCategory.rightUnitor M.val).hom ≫ A.counit.app M) = _
    exact (A.homEquiv _ M).apply_symm_apply
      (MonoidalCategory.rightUnitor M.val).hom
  rw [sheafTensorSection_post, h]
  change (MonoidalCategory.rightUnitor (M.val.obj (op W))).hom
      (m ⊗ₜ[Γ(X, W)] a) = a • m
  exact ModuleCat.MonoidalCategory.rightUnitor_hom_apply m a

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (q : (positiveZeroLines% actualRRPrime) C)

local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local notation "iq" => (positiveZeroLines% actualRRPrimeImmersion) C q
local notation "Iq" => (positiveZeroLines% actualRRPrimeNegative) C q
local notation "hIq" => (positiveZeroLines% actualRRPrimeNegative_locallyRankOne)
  C hregular hdim q
local notation "Pq" => (positiveZeroLines% actualRRPrimePositive) C hregular hdim q
local notation "Wq" => (positiveZeroLines% actualRRDivisorSheaf) C hregular hdim
  (finitePrime ((positiveZeroLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "sq" => (positiveZeroSection% actualRRPrimeSingletonCanonicalSection)
  C hregular hdim q
local notation "cI" => commonFrames Iq Iq hIq hIq
local notation "gI" => cocycleInv (cI).cocG
local notation "cancelU" => (positiveZeroCancel% actualRRPositiveCancellationCover)
  C hregular hdim q One (locallyRankOne_unit C.X)

/-- The exact word comparison removes its two original right units in order. -/
private def positiveZeroWordIso : Wq ≅ Pq :=
  (positiveZeroSection% actualRRPrimeSingletonWordIso) C hregular hdim q ≪≫
    sheafTensorRightUnitIso (sheafTensor Pq One) ≪≫ sheafTensorRightUnitIso Pq

private theorem positiveZeroWordIso_section :
    sq ≫ (positiveZeroWordIso C hregular hdim q).hom =
      actualRRFixedPositiveInsertion C hregular hdim q One (locallyRankOne_unit C.X) ≫
        (sheafTensorRightUnitIso Pq).hom := by
  simp only [positiveZeroSection% actualRRPrimeSingletonCanonicalSection,
    positiveZeroWordIso, actualRRFixedPositiveInsertion, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The literal singleton section has the original ideal generator as coordinate. -/
private theorem positiveZeroWord_coordinate
    (j t : C.X) (V : C.X.Opens) (hV : V ≤ (cI).U j) (hVc : V ≤ cancelU t) :
    chartSections gI j hV
      ((positiveZeroWordIso C hregular hdim q).hom.app V (sq.app V 1)) =
      (show Γ(C.X, V) from (immersionIdealInclusion iq).app V
        ((((cI).B j).e V hV).symm 1)) := by
  have hs := congrArg (fun a => a.app V (1 : Γ(C.X, V)))
    (positiveZeroWordIso_section C hregular hdim q)
  change (positiveZeroWordIso C hregular hdim q).hom.app V (sq.app V 1) =
    (sheafTensorRightUnitIso Pq).hom.app V
      ((actualRRFixedPositiveInsertion C hregular hdim q One
        (locallyRankOne_unit C.X)).app V 1) at hs
  rw [hs, actualRRFixedPositiveInsertion_section_equation
    C hregular hdim q One (locallyRankOne_unit C.X) j t V hV hVc 1,
    map_smul, positiveZeroRightUnit_tmul, one_smul, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The same generator spans the literal immersion kernel on sections. -/
private theorem positiveZero_originalKernel
    (j : C.X) (V : C.X.Opens) (hV : V ≤ (cI).U j) :
    RingHom.ker (iq.app V).hom =
      Ideal.span {(show Γ(C.X, V) from (immersionIdealInclusion iq).app V
        ((((cI).B j).e V hV).symm 1))} := by
  let A := ((cI).B j).e V hV
  let E := (immersionIdealSectionsIso iq V).toLinearEquiv
  let g : Γ(Iq, V) := A.symm 1
  apply le_antisymm
  · intro a ha
    let z : Γ(Iq, V) := E.symm ⟨a, ha⟩
    have hz : z = (A z) • g := by
      apply A.injective
      simp only [g, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have ha' : (show Γ(C.X, V) from (immersionIdealInclusion iq).app V z) = a := by
      rw [immersionIdealInclusion_app_eq]
      change (E (E.symm ⟨a, ha⟩) : Γ(C.X, V)) = a
      rw [LinearEquiv.apply_symm_apply]
    have he := congrArg ((immersionIdealInclusion iq).app V) hz
    rw [ha', map_smul] at he
    exact Ideal.mem_span_singleton'.mpr ⟨A z, he.symm⟩
  · apply Ideal.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    rw [immersionIdealInclusion_app_eq]
    exact ((immersionIdealSectionsIso iq V).hom g).property

section Pullback
variable {Y : Scheme.{0}} (f : Y ⟶ C.X)

/-- This is the original canonical section's actual pullback-unit lift, not
a replacement section selected from its zero divisor. -/
def actualRRPrimeSingletonPullbackSection :
    Γ((Scheme.Modules.pullback f).obj Wq, ⊤) :=
  ((pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map sq).app ⊤ 1

private theorem positiveZero_pullbackSection_on_preimage (V : C.X.Opens) :
    moduleRes ((Scheme.Modules.pullback f).obj Wq) le_top
      (actualRRPrimeSingletonPullbackSection C hregular hdim q f) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Wq).app V
      (sq.app V 1) := by
  let a := (pullbackUnitIso f).inv ≫ (Scheme.Modules.pullback f).map sq
  have hres := app_moduleRes a (le_top : f ⁻¹ᵁ V ≤ ⊤) (1 : Γ(Y, ⊤))
  have hone : moduleRes (SheafOfModules.unit Y.ringCatSheaf)
      (le_top : f ⁻¹ᵁ V ≤ ⊤) (1 : Γ(Y, ⊤)) = 1 := by
    exact map_one (Y.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)).op).hom
  rw [hone] at hres
  have hunit : (pullbackUnitIso f).inv.app (f ⁻¹ᵁ V) 1 =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app One).app V 1 := by
    apply (ConcreteCategory.bijective_of_isIso
      ((pullbackUnitIso f).hom.app (f ⁻¹ᵁ V))).1
    have hi := congrArg (fun z => z.app (f ⁻¹ᵁ V) (1 : Γ(Y, f ⁻¹ᵁ V)))
      (pullbackUnitIso f).inv_hom_id
    change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ V)
      ((pullbackUnitIso f).inv.app (f ⁻¹ᵁ V) 1) = 1 at hi
    rw [hi, originalPullbackUnit_scalar, map_one]
  change moduleRes ((Scheme.Modules.pullback f).obj Wq) le_top (a.app ⊤ 1) = _
  rw [← hres]
  change ((Scheme.Modules.pullback f).map sq).app (f ⁻¹ᵁ V)
    ((pullbackUnitIso f).inv.app (f ⁻¹ᵁ V) 1) = _
  rw [hunit, pullbackUnit_naturality]

/-- The chart isomorphism is the original pullback comparison applied after
the exact two-unit word comparison. -/
private def positiveZeroPullbackChartIso :
    (Scheme.Modules.pullback f).obj Wq ≅
      chartModule (fun j => f ⁻¹ᵁ (cI).U j) (pullbackCocycle f gI) :=
  (Scheme.Modules.pullback f).mapIso (positiveZeroWordIso C hregular hdim q) ≪≫
    pullbackChartIso f gI (cI).iSup_eq_top

private def positiveZeroPullbackFrame (j : C.X) :
    ModuleTrivialOn ((Scheme.Modules.pullback f).obj Wq) (f ⁻¹ᵁ (cI).U j) where
  e V hV := (((SheafOfModules.evaluation Y.ringCatSheaf (op V)).mapIso
      (positiveZeroPullbackChartIso C hregular hdim q f)).toLinearEquiv).trans
        (chartSections (pullbackCocycle f gI) j hV)
  res V V' hV h z := by
    change chartSections (pullbackCocycle f gI) j (h.trans hV)
      ((positiveZeroPullbackChartIso C hregular hdim q f).hom.app V'
        (moduleRes ((Scheme.Modules.pullback f).obj Wq) h z)) = _
    rw [app_moduleRes, chartSections_res]

private theorem positiveZeroPullbackFrame_coordinate
    (j t : C.X) (V : C.X.Opens) (hV : V ≤ (cI).U j) (hVc : V ≤ cancelU t) :
    (positiveZeroPullbackFrame C hregular hdim q f j).e
      (f ⁻¹ᵁ V) (f.preimage_mono hV)
      (moduleRes ((Scheme.Modules.pullback f).obj Wq) le_top
        (actualRRPrimeSingletonPullbackSection C hregular hdim q f)) =
      f.app V ((immersionIdealInclusion iq).app V
        ((((cI).B j).e V hV).symm 1)) := by
  rw [positiveZero_pullbackSection_on_preimage]
  change chartSections (pullbackCocycle f gI) j (f.preimage_mono hV)
    ((pullbackChartIso f gI (cI).iSup_eq_top).hom.app (f ⁻¹ᵁ V)
      (((Scheme.Modules.pullback f).map
        (positiveZeroWordIso C hregular hdim q).hom).app (f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Wq).app V
          (sq.app V 1)))) = _
  rw [pullbackUnit_naturality, pullbackChartIso_unit_coordinate,
    positiveZeroWord_coordinate C hregular hdim q j t V hV hVc]

variable [Y.IsSeparated] [IsAffineHom f]
  (𝔘 : FiniteAffineCover Y)
  (A : LineBundleAtlas ((Scheme.Modules.pullback f).obj Wq) 𝔘)

private theorem positiveZero_ideal_on_small_affine
    (k : 𝔘.ι) (j t : C.X) (V : C.X.Opens) (hVa : IsAffineOpen V)
    (hV : V ≤ (cI).U j) (hVc : V ≤ cancelU t)
    (W : Y.Opens) (hWa : IsAffineOpen W) (hWA : W ≤ 𝔘.U k)
    (hWV : W ≤ f ⁻¹ᵁ V) :
    (finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback f).obj Wq) 𝔘 A
      (actualRRPrimeSingletonPullbackSection C hregular hdim q f)).ker.ideal
        ⟨W, hWa⟩ = (iq.ker.comap f).ideal ⟨W, hWa⟩ := by
  let L := (Scheme.Modules.pullback f).obj Wq
  let s := actualRRPrimeSingletonPullbackSection C hregular hdim q f
  let B := positiveZeroPullbackFrame C hregular hdim q f j
  let Z := finiteFrameSectionZeroImmersion L 𝔘 A s
  letI : IsClosedImmersion Z := finiteFrameSectionZeroImmersion_isClosed L 𝔘 A s
  letI : IsClosedImmersion iq :=
    (positiveZeroLines% actualRRPrimeImmersion_isClosedImmersion) C q
  rw [Scheme.Hom.ker_apply,
    finiteFrameSectionZeroImmersion_kernel_on_affine L 𝔘 A s k W hWa hWA]
  change lineSectionCoordinateIdeal L (A k) W hWA s = _
  rw [lineSectionCoordinateIdeal_eq L (A k) B hWA
    (hWV.trans (f.preimage_mono hV)) s]
  rw [← lineSectionCoordinateIdeal_map L B (f.preimage_mono hV) hWV s,
    ← (iq.ker.comap f).map_ideal (U := ⟨W, hWa⟩)
      (V := ⟨f ⁻¹ᵁ V, hVa.preimage f⟩) hWV,
    idealSheaf_comap_ideal_on_affinePreimage f iq.ker V hVa,
    Scheme.Hom.ker_apply, positiveZero_originalKernel C hregular hdim q j V hV,
    Ideal.map_span, Set.image_singleton]
  congr 1
  change Ideal.span {B.e (f ⁻¹ᵁ V) (f.preimage_mono hV)
    (moduleRes L le_top s)} = _
  rw [positiveZeroPullbackFrame_coordinate C hregular hdim q f j t V hV hVc]

/-- Exact actual-section zero ideal, for an affine restriction of the original
surface. In particular this applies both to the original prime closure and to
its native vertical-component immersion, without identifying their schemes. -/
theorem actualRRPrimeSingletonPullback_zeroIdeal :
    (finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback f).obj Wq) 𝔘 A
      (actualRRPrimeSingletonPullbackSection C hregular hdim q f)).ker =
        iq.ker.comap f := by
  have hlocal : ∀ y : Y, ∃ (W : Y.Opens) (hW : IsAffineOpen W), y ∈ W ∧
      (finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback f).obj Wq) 𝔘 A
        (actualRRPrimeSingletonPullbackSection C hregular hdim q f)).ker.ideal
          ⟨W, hW⟩ = (iq.ker.comap f).ideal ⟨W, hW⟩ := by
    intro y
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp
      (𝔘.covers.ge (show y ∈ (⊤ : Y.Opens) from trivial))
    have hc : f y ∈ cancelU (f y) := by
      exact ⟨(commonFrames Iq Pq hIq
        ((positiveZeroLines% actualRRPrimePositive_locallyRankOne)
          C hregular hdim q)).mem (f y),
        (localFrames_of_locallyRankOne One (locallyRankOne_unit C.X) (f y)).choose_spec.1⟩
    obtain ⟨V, hVa, hyV, hV⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (cI).U (f y) ⊓ cancelU (f y) from ⟨(cI).mem (f y), hc⟩)
    obtain ⟨W, hWa, hyW, hW⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ 𝔘.U k ⊓ f ⁻¹ᵁ V from ⟨hk, hyV⟩)
    exact ⟨W, hWa, hyW,
      positiveZero_ideal_on_small_affine C hregular hdim q f 𝔘 A k (f y) (f y)
        V hVa (hV.trans inf_le_left) (hV.trans inf_le_right)
        W hWa (hW.trans inf_le_left) (hW.trans inf_le_right)⟩
  choose W hWa hmem heq using hlocal
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun y => ⟨W y, hWa y⟩) ?_ heq
  apply top_unique
  intro y _
  exact Opens.mem_iSup.mpr ⟨y, hmem y⟩

end Pullback

/-- The requested original p-by-q receiver. The zero scheme is that of the
fixed canonical singleton word, and the right hand side is the original q
ideal comapped along the original p immersion. No nonzero-section premise. -/
theorem actualRRPrimeRestrictionCanonicalSection_zeroIdeal
    (p : (positiveZeroLines% actualRRPrime) C)
    (𝔘 : FiniteAffineCover ((positiveZeroLines% actualRRPrimeClosure) C p))
    (A : LineBundleAtlas
      ((Scheme.Modules.pullback ((positiveZeroLines% actualRRPrimeImmersion) C p)).obj Wq) 𝔘) :
    (finiteFrameSectionZeroImmersion
      ((Scheme.Modules.pullback ((positiveZeroLines% actualRRPrimeImmersion) C p)).obj Wq)
      𝔘 A
      (actualRRPrimeSingletonPullbackSection C hregular hdim q
        ((positiveZeroLines% actualRRPrimeImmersion) C p))).ker =
      iq.ker.comap ((positiveZeroLines% actualRRPrimeImmersion) C p) := by
  let ip := (positiveZeroLines% actualRRPrimeImmersion) C p
  letI : IsClosedImmersion ip :=
    (positiveZeroLines% actualRRPrimeImmersion_isClosedImmersion) C p
  letI := C.proper
  letI : C.X.IsSeparated := ⟨by
    rw [← terminal.comp_from C.f]
    infer_instance⟩
  letI : ((positiveZeroLines% actualRRPrimeClosure) C p).IsSeparated := ⟨by
    rw [← terminal.comp_from ip]
    infer_instance⟩
  exact actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q ip 𝔘 A

end ArithCoh.Faltings.RiemannRochConstruction
