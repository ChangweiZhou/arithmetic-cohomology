import FaltingsRRActualSignedDivisorLines
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.TwistGeneration.AffineLocalIsomorphismCore

/- Private literal vertical-complex unit application. No donor proof changes. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

open ArithCoh.Archimedean Opposite TopologicalSpace

private theorem actualRRComplexImage_generic (σ : K →+* ℂ)
    (z : complexFibre C σ) :
    (C.f (complexFibreι C σ z)).asIdeal = ⊥ := by
  have hb (w : Spec (CommRingCat.of ℂ)) :
      (complexArithmeticBaseMap K σ w).asIdeal = ⊥ := by
    rw [complexArithmeticBaseMap_eq_spec]
    change Ideal.comap (σ.comp (algebraMap (𝓞 K) K)) w.asIdeal = ⊥
    letI := w.isPrime
    rw [Ideal.eq_bot_of_prime w.asIdeal]
    exact Ideal.comap_bot_of_injective _
      (σ.injective.comp (IsFractionRing.injective (𝓞 K) K))
  have he := congrArg (fun f : complexFibre C σ ⟶ Spec (CommRingCat.of (𝓞 K)) => f z)
    (complexFibre_arithmetic_condition C σ)
  change C.f (complexFibreι C σ z) =
    complexArithmeticBaseMap K σ (complexFibreMap C σ z) at he
  rw [he]
  exact hb _

private theorem actualRRVerticalComplexImage_away
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) (σ : K →+* ℂ)
    (z : complexFibre C σ) :
    complexFibreι C σ z ∉ closure ({p.1} : Set C.X) := by
  intro hz
  have hspec : p.1 ⤳ complexFibreι C σ z := specializes_iff_mem_closure.mpr hz
  have hbase := hspec.map C.f.continuous
  have hle : (C.f p.1).asIdeal ≤ (C.f (complexFibreι C σ z)).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr hbase
  rw [actualRRComplexImage_generic C σ z] at hle
  exact hp (bot_unique hle)

/-- Empty actual scheme-theoretic support, not a new generic-fibre premise. -/
private theorem actualRRVerticalComplexSupport_isEmpty
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) (σ : K →+* ℂ) :
    IsEmpty ↥(pullback (complexFibreι C σ)
      ((actualLines% actualRRPrimeImmersion) C p) : Scheme) := by
  rw [Scheme.isEmpty_pullback_iff]
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ hz
  rw [(actualLines% actualRRPrimeImmersion_range) C p] at hz
  exact actualRRVerticalComplexImage_away C p hp σ z hz

/-- On the actual complement, the ORIGINAL ideal inclusion, not merely
an unnormalized frame, is an isomorphism. The only local input is the
already-proved native affine unit ideal and its inclusion-preserving
section-kernel comparison. -/
private theorem actualRRVerticalIdealInclusion_restrict_isIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    let U : C.X.Opens := ⟨(closure ({p.1} : Set C.X))ᶜ,
      isClosed_closure.isOpen_compl⟩
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p))) := by
  let U : C.X.Opens := ⟨(closure ({p.1} : Set C.X))ᶜ,
    isClosed_closure.isOpen_compl⟩
  let i := (actualLines% actualRRPrimeImmersion) C p
  apply sheafMap_isIso_of_nonempty_affine_cover (fun _ : Unit => (⊤ : U.toScheme.Opens))
    (by simp)
  intro _ W hW _ _
  let V := U.ι ''ᵁ W
  have hV : IsAffineOpen V := hW.image_of_isOpenImmersion U.ι
  have haway : Disjoint (V : Set C.X) (closure ({p.1} : Set C.X)) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨w, _, rfl⟩ hy
    exact w.2 hy
  have htop : i.ker.ideal ⟨V, hV⟩ = ⊤ := by
    rw [(actualLines% actualRRPrimeImmersion_kernel), (actualLines% actualRRPrimeClosureIdeal_eq_verticalKernel) C p hp]
    exact originalVerticalComponent_idealOn_away_eq_top C p
      ((actualLines% actualRRVerticalPlace) C p hp) ((actualLines% actualRRVerticalPlace_image) C p hp) V hV haway
  have hker : RingHom.ker (i.app V).hom = ⊤ := by
    apply top_le_iff.mp
    rw [← htop]
    exact Scheme.Hom.ideal_ker_le i ⟨V, hV⟩
  let e := immersionIdealSectionsIso i V
  have hcomp : Function.Bijective
      ((e.inv ≫ (SheafOfModules.evaluation C.X.ringCatSheaf (op V)).map
        (immersionIdealInclusion i)).hom) := by
    rw [immersionIdealSectionsIso_inv_inclusion]
    change Function.Bijective (fun x : RingHom.ker (i.app V).hom => (x : Γ(C.X, V)))
    refine ⟨Subtype.val_injective, ?_⟩
    intro a
    exact ⟨⟨a, by rw [hker]; trivial⟩, rfl⟩
  exact (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso e.inv)).mp hcomp

/-- The literal complex vertical inclusion followed by the original
pullback-unit comparison. This is the shared map for degree and norms. -/
private def actualRRVerticalComplexUnitMap (p : (actualLines% actualRRPrime) C) (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)) ⟶
    SheafOfModules.unit (complexFibre C σ).ringCatSheaf :=
  (Scheme.Modules.pullback (complexFibreι C σ)).map
      (immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p)) ≫
    (pullbackUnitIso (complexFibreι C σ)).hom

private theorem actualRRVerticalComplexUnitMap_isIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) (σ : K →+* ℂ) :
    IsIso (actualRRVerticalComplexUnitMap C p σ) := by
  let U : C.X.Opens := ⟨(closure ({p.1} : Set C.X))ᶜ,
    isClosed_closure.isOpen_compl⟩
  let f := complexFibreι C σ
  let a := immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p)
  have hRange : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨f z, actualRRVerticalComplexImage_away C p hp σ z⟩, rfl⟩
  let l := IsOpenImmersion.lift U.ι f hRange
  letI : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a) :=
    actualRRVerticalIdealInclusion_restrict_isIso C p hp
  letI : IsIso ((Scheme.Modules.pullback U.ι).map a) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) a).mp
      inferInstance
  haveI : IsIso ((Scheme.Modules.pullback l).map
      ((Scheme.Modules.pullback U.ι).map a)) := inferInstance
  haveI : IsIso ((Scheme.Modules.pullback (l ≫ U.ι)).map a) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp l U.ι) a).mp
      (show IsIso ((Scheme.Modules.pullback l).map
        ((Scheme.Modules.pullback U.ι).map a)) from inferInstance)
  haveI : IsIso ((Scheme.Modules.pullback f).map a) :=
    (NatIso.isIso_map_iff
      (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac U.ι f hRange)) a).mp
        inferInstance
  change IsIso ((Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom)
  infer_instance

private def actualRRVerticalComplexUnitIso
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)) ≅
    SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
  letI := actualRRVerticalComplexUnitMap_isIso C p hp σ
  exact asIso (actualRRVerticalComplexUnitMap C p σ)

/-- The exact adjunction mate fixes the original inclusion evaluation.
No isomorphism chosen from mere existence can replace this identity. -/
private theorem actualRRVerticalComplexUnitMap_mate
    (p : (actualLines% actualRRPrime) C) (σ : K →+* ℂ) :
    (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).homEquiv
      (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p))
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)
      (actualRRVerticalComplexUnitMap C p σ) =
    immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p) ≫
      structureSheafMap (complexFibreι C σ) := by
  rw [actualRRVerticalComplexUnitMap,
    (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).homEquiv_naturality_left]
  exact congrArg (fun t => immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p) ≫ t)
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (complexFibreι C σ).toRingCatSheafHom)

#print axioms actualRRVerticalComplexSupport_isEmpty
#print axioms actualRRVerticalIdealInclusion_restrict_isIso
#print axioms actualRRVerticalComplexUnitMap_isIso
#print axioms actualRRVerticalComplexUnitMap_mate

end ArithCoh.Faltings.RiemannRochConstruction
