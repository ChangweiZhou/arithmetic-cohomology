module

public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSixTermEuler
public import RequestProject.Faltings.Calculus.OriginalComponentCohomologyFiniteCore
public import RequestProject.Faltings.Calculus.FiniteSchemeH0DegreeCore
public import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.InsertionKernel
public import RequestProject.TwistGeneration.KernelLinearSequencesCore
public import RequestProject.PNCohomology.LESFinitenessCore
public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! Actual finite-zero-scheme insertion on the original component.

The first term is the literal kernel of the actual restriction unit. Its H0
and H1 are proved finite from the canonical exact sequence. Only the supported
quotient has vanishing H1, because its actual support is finite and affine.
No component H1 or H2 vanishing and no line-structure claim for the kernel is
used. The independent right-hand side is coordinate-algebra dimension over
the same arithmetic base residue field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 5000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.ClosedImmersion ArithCoh.ProjectiveFiniteness
open ArithCoh.TwistGeneration ArithCoh.DRR.Divisor

local instance (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual finite supported quotient has the independent coordinate-algebra H0. -/
private def finiteClosedQuotientH0EquivCoordinate
    {k : Type} [Field k] [Finite k] {X Z : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : Z ⟶ X)
    [IsClosedImmersion a] [IsFinite (a ≫ p)]
    (L : X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
    HR (baseHom p) (restrictQuot a L) 0 ≃ₗ[k] Γ(Z, ⊤) := by
  let N := (Scheme.Modules.pullback a).obj L
  have hN : LocallyRankOne N := pullback_locallyRankOne a L hL
  letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
  exact (closedImmersion_sheafH_overBase_linearEquiv a N 0 p).trans
    (finiteScheme_lineH0EquivRing (k := k) (a ≫ p) N hN)

/-- Only the quotient H1 vanishes: its actual finite support is affine. -/
private theorem finiteClosedQuotientH1_subsingleton
    {k : Type} [Field k] {X Z : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : Z ⟶ X)
    [IsClosedImmersion a] [IsFinite (a ≫ p)]
    (L : X.Modules) (hL : LocallyRankOne L) :
    Subsingleton (HR (baseHom p) (restrictQuot a L) 1) := by
  let N := (Scheme.Modules.pullback a).obj L
  letI : IsAffine Z := isAffine_of_isAffineHom (a ≫ p)
  letI : CompactSpace Z := inferInstance
  have hN : LocallyRankOne N := pullback_locallyRankOne a L hL
  letI : N.IsQuasicoherent := by
    have hLocal (z : Z) :
        ∃ U : Z.Opens, z ∈ U ∧ Nonempty (ModuleTrivialOn N U) := by
      obtain ⟨U, hz, ⟨e⟩⟩ := hN z
      exact ⟨U, hz, ⟨lineCoordinatesOfRestrictionIso e⟩⟩
    obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas N hLocal
    exact lineBundle_isQuasicoherent A
  letI : Subsingleton (HR (baseHom (a ≫ p)) N 1) :=
    affine_Hq_subsingleton_of_isQuasicoherent N (isAffineOpen_top Z) 1 (by decide)
  exact (closedImmersion_sheafH_overBase_linearEquiv a N 1 p).toEquiv.subsingleton

/-- The canonical kernel row supplies finiteness and its own Euler identity. -/
private theorem canonicalKernel_finite_euler
    {k : Type} [Field k] {X : Scheme.{0}}
    (φ : k →+* Γ(X, ⊤)) (L Q : X.Modules) (f : L ⟶ Q) [Epi f]
    [Module.Finite k (HR φ L 0)] [Module.Finite k (HR φ L 1)]
    [Module.Finite k (HR φ Q 0)] [Subsingleton (HR φ Q 1)] :
    (Module.finrank k (HR φ L 0) : ℤ) -
        (Module.finrank k (HR φ L 1) : ℤ) =
      ((Module.finrank k (HR φ (kernel f) 0) : ℤ) -
        (Module.finrank k (HR φ (kernel f) 1) : ℤ)) +
      (Module.finrank k (HR φ Q 0) : ℤ) := by
  have hS := abelianKernelSequence_shortExact f
  let ρB := baseAction φ (kernel f)
  let ρL := baseAction φ L
  let ρQ := baseAction φ Q
  have hf (r : k) :
      ρB.act r ≫ (abelianKernelSequence f).f =
        (abelianKernelSequence f).f ≫ ρL.act r :=
    module_baseAct_naturality φ (kernel.ι f) r
  have hg (r : k) :
      ρL.act r ≫ (abelianKernelSequence f).g =
        (abelianKernelSequence f).g ≫ ρQ.act r :=
    module_baseAct_naturality φ f r
  let f0 : HR φ (kernel f) 0 →ₗ[k] HR φ L 0 :=
    H'mapR ρB ρL (abelianKernelSequence f).f hf 0 ⊤
  let g0 : HR φ L 0 →ₗ[k] HR φ Q 0 :=
    H'mapR ρL ρQ (abelianKernelSequence f).g hg 0 ⊤
  let δ0 : HR φ Q 0 →ₗ[k] HR φ (kernel f) 1 :=
    extConnR hS ρB ρL ρQ hf hg 0 ⊤
  let f1 : HR φ (kernel f) 1 →ₗ[k] HR φ L 1 :=
    H'mapR ρB ρL (abelianKernelSequence f).f hf 1 ⊤
  let g1 : HR φ L 1 →ₗ[k] HR φ Q 1 :=
    H'mapR ρL ρQ (abelianKernelSequence f).g hg 1 ⊤
  have hinj : Function.Injective f0 :=
    ArithCoh.DRR.H'mapR_f_zero_injective hS ρB ρL hf ⊤
  have hfg : LinearMap.range f0 = LinearMap.ker g0 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρB ρL ρQ hf hg 0 ⊤
  have hgδ : LinearMap.range g0 = LinearMap.ker δ0 :=
    range_H'mapR_g_eq_ker_extConnR hS ρB ρL ρQ hf hg 0 ⊤
  have hδf : LinearMap.range δ0 = LinearMap.ker f1 :=
    ArithCoh.DRR.range_extConnR_eq_ker_H'mapR_f hS ρB ρL ρQ hf hg ⊤ 0
  have hfg1 : LinearMap.range f1 = LinearMap.ker g1 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρB ρL ρQ hf hg 1 ⊤
  letI : Module.Finite k (HR φ Q 1) := inferInstance
  letI : Module.Finite k (HR φ (kernel f) 0) := FiniteDimensional.of_injective f0 hinj
  letI : Module.Finite k (HR φ (kernel f) 1) := module_finite_of_exact δ0 f1 hδf
  have hsurj : Function.Surjective g1 := fun y => ⟨0, Subsingleton.elim _ _⟩
  have hEuler := originalFiniteField_sixTerm_eulerRank (k := k)
    f0 g0 δ0 f1 g1 hinj hfg hgδ hδf hfg1 hsurj
  have hQ1rank : Module.finrank k (HR φ Q 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hQ1rank, Nat.cast_zero, sub_zero] at hEuler
  exact hEuler

/-- The actual restriction kernel has the correct Euler increment for a
genuine finite closed zero-scheme on the literal original component.
Both component H1 terms remain in the identity. -/
theorem originalVerticalComponent_finiteZeroInsertion_euler_eq_coordinateDegree
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a]
    [IsFinite (a ≫ originalVerticalComponentToResidueField C x v hx)]
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := kappaV v
    let p := originalVerticalComponentToResidueField C x v hx
    letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
    ((Module.finrank k (HR (baseHom p) L 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) L 1) : ℤ)) -
      ((Module.finrank k (HR (baseHom p) (twistDown a L) 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) (twistDown a L) 1) : ℤ)) =
      (Module.finrank k Γ(Z, ⊤) : ℤ) := by
  let k := kappaV v
  let p := originalVerticalComponentToResidueField C x v hx
  let φ : k →+* Γ(originalVerticalComponentScheme C x v hx, ⊤) := baseHom p
  let Q := restrictQuot a L
  let f : L ⟶ Q := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app L
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Epi f := closedImmersion_unit_epi a L hL
  letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
  letI : Module.Finite k Γ(Z, ⊤) := finiteScheme_sections_moduleFinite (k := k) (a ≫ p)
  let e0 : HR φ Q 0 ≃ₗ[k] Γ(Z, ⊤) :=
    finiteClosedQuotientH0EquivCoordinate (k := k) p a L hL
  letI : Module.Finite k (HR φ Q 0) := Module.Finite.equiv e0.symm
  letI : Subsingleton (HR φ Q 1) :=
    finiteClosedQuotientH1_subsingleton (k := k) p a L hL
  letI : Module.Finite k (HR φ L 0) :=
    originalVerticalComponent_cohomology_finite_over_baseResidueField C x v hx L hL 0
  letI : Module.Finite k (HR φ L 1) :=
    originalVerticalComponent_cohomology_finite_over_baseResidueField C x v hx L hL 1
  have hEuler := canonicalKernel_finite_euler φ L Q f
  have hdegree : Module.finrank k (HR φ Q 0) = Module.finrank k Γ(Z, ⊤) :=
    e0.finrank_eq
  rw [hdegree] at hEuler
  change ((Module.finrank k (HR φ L 0) : ℤ) -
      (Module.finrank k (HR φ L 1) : ℤ)) -
    ((Module.finrank k (HR φ (kernel f) 0) : ℤ) -
      (Module.finrank k (HR φ (kernel f) 1) : ℤ)) =
    (Module.finrank k Γ(Z, ⊤) : ℤ)
  omega

end ArithCoh.Faltings.Calculus
