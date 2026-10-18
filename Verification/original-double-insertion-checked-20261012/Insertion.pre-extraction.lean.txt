module

public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.SheafLambdaExact
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.SerreLambda.FibreCohomologyVanishing
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# CUBE-H2: divisor insertion for effective relative Cartier divisors finite flat over the base

Let `p : X ⟶ S = Spec R` be a scheme over a Dedekind domain `R`, and let `D ⊂ X` be an effective
relative Cartier divisor which is finite and flat over `S` (`RelEffCartierDivisor p`). For a line
bundle `N` on `X` (`LocallyRankOne N`), put `N(-D) := ker(N ⟶ ι_* ι^* N)`.

* `insertionSequence_shortExact`: `0 ⟶ N(-D) ⟶ N ⟶ ι_* ι^* N ⟶ 0` is short exact. This is the
  actual kernel sequence of the actual unit `N ⟶ ι_* ι^* N`, an epimorphism by
  `closedImmersion_unit_epi`.
* `restrictQuot_linearEquiv`: `H^q(X, ι_* ι^* N) ≃ₗ[R] H^q(D, ι^* N)`, by the existing all-degree
  closed-immersion transport.
* `restrictQuot_H_subsingleton`: `H^q(X, ι_* ι^* N) = 0` for `q > 0`. The divisor `D` is affine,
  being finite over the affine `S`, and `ι^* N` is quasi-coherent.
* `finite_restrict_H0`: `H⁰(D, N|_D)` is a finite `R`-module once `H⁰(X, N)` and `H¹(X, N(-D))` are.
* **`lambdaClass_insertion` (class-level divisor insertion).**
  `λ(N) = λ(N(-D)) · Det_R H⁰(D, N|_D)` in `Pic R`. This is `sheafLambdaClass_exact_of_H1_subsingleton`
  applied to the insertion sequence: no Čech complex and no vanishing of `H²(X, N(-D))` is used.

This is CUBE-H. The identification of `N(-D)` with `𝒪(-D) ⊗ N`, needed to read the cross-effect as a
statement about tensor products of line bundles, is not part of this file.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

section Sequence

variable {X D : Scheme.{u}} (ι : D ⟶ X)

/-- **`N(-D)`**: the kernel of the restriction map `N ⟶ ι_* ι^* N`. -/
abbrev twistDown (N : X.Modules) : X.Modules :=
  kernel ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)

/-- The quotient `ι_* ι^* N`, supported on `D`. -/
abbrev restrictQuot (N : X.Modules) : X.Modules :=
  (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj N)

/-- **The insertion sequence** `0 ⟶ N(-D) ⟶ N ⟶ ι_* ι^* N ⟶ 0`: the actual kernel sequence of
the unit of the pullback/pushforward adjunction. -/
abbrev insertionSequence (N : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.kernelSequence ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)

/-- **The insertion sequence is short exact** for a closed immersion and a module locally
isomorphic to `𝒪_X`. -/
theorem insertionSequence_shortExact [IsClosedImmersion ι] (N : X.Modules)
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    (insertionSequence ι N).ShortExact := by
  haveI := closedImmersion_unit_epi ι N hN
  exact ArithCoh.TwistGeneration.kernelSequence_shortExact _

/-- The insertion sequence after forgetting to abelian sheaves is short exact. -/
theorem abelianInsertionSequence_shortExact [IsClosedImmersion ι] (N : X.Modules)
    (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N)).ShortExact := by
  haveI := closedImmersion_unit_epi ι N hN
  exact ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _

end Sequence

section Quotient

variable {X D : Scheme.{u}} (ι : D ⟶ X) [IsClosedImmersion ι] {R : Type u} [CommRing R]
  (p : X ⟶ Spec (CommRingCat.of R))

/-- **Cohomology of the supported quotient is cohomology on `D`**, `R`-linearly, in every
degree. -/
def restrictQuot_linearEquiv (N : X.Modules) (q : ℕ) :
    HR (baseHom p) (restrictQuot ι N) q ≃ₗ[R]
      HR (baseHom (ι ≫ p)) ((Scheme.Modules.pullback ι).obj N) q :=
  ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv ι _ q p

/-- **`H^q(X, ι_* ι^* N) = 0` for `q > 0`** when `D` is affine and `ι^* N` is quasi-coherent. -/
theorem restrictQuot_H_subsingleton [IsAffine D] (N : X.Modules)
    [((Scheme.Modules.pullback ι).obj N).IsQuasicoherent] (q : ℕ) (hq : 0 < q) :
    Subsingleton (HR (baseHom p) (restrictQuot ι N) q) := by
  haveI : Subsingleton (HR (baseHom (ι ≫ p)) ((Scheme.Modules.pullback ι).obj N) q) :=
    ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent _
      (isAffineOpen_top D) q hq
  exact (restrictQuot_linearEquiv ι p N q).toEquiv.subsingleton

end Quotient

/-- A subsingleton module is finite. -/
theorem module_finite_of_subsingleton {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Subsingleton M] : Module.Finite R M :=
  ⟨by rw [show (⊤ : Submodule R M) = ⊥ from Subsingleton.elim _ _]; exact Submodule.fg_bot⟩

section Divisor

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- **An effective relative Cartier divisor finite flat over `S = Spec R`**: a closed subscheme
`D ⊂ X`, finite and flat over `S`, whose ideal sheaf is invertible. -/
structure RelEffCartierDivisor (p : X ⟶ Spec (CommRingCat.of R)) where
  /-- The divisor, as a scheme. -/
  D : Scheme.{0}
  /-- Its closed immersion into `X`. -/
  ι : D ⟶ X
  [isClosedImmersion : IsClosedImmersion ι]
  /-- `D` is finite over `S`. -/
  [isFinite : IsFinite (ι ≫ p)]
  /-- `D` is flat over `S`. -/
  [flat : Flat (ι ≫ p)]
  /-- The ideal sheaf of `D` is invertible: `D` is an effective Cartier divisor. -/
  cartier : LocallyRankOne (immersionIdealSheaf ι)

attribute [instance] RelEffCartierDivisor.isClosedImmersion RelEffCartierDivisor.isFinite
  RelEffCartierDivisor.flat

namespace RelEffCartierDivisor

variable {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

/-- The divisor is affine, being finite over the affine base. -/
instance isAffine : IsAffine E.D := isAffine_of_isAffineHom (E.ι ≫ p)

/-- The restriction of a line bundle to the divisor is quasi-coherent. -/
theorem restrict_isQuasicoherent (N : X.Modules) (hN : LocallyRankOne N) :
    ((Scheme.Modules.pullback E.ι).obj N).IsQuasicoherent :=
  ArithCoh.SerreLambda.locallyRankOne_isQuasicoherent _ (pullback_locallyRankOne E.ι N hN)

/-- **`H¹` of the supported quotient vanishes**: `H^q(X, ι_* ι^* N) = 0` for `q > 0`. -/
theorem restrictQuot_H_subsingleton (N : X.Modules) (hN : LocallyRankOne N) (q : ℕ)
    (hq : 0 < q) : Subsingleton (HR (baseHom p) (restrictQuot E.ι N) q) := by
  haveI := E.restrict_isQuasicoherent N hN
  exact Divisor.restrictQuot_H_subsingleton E.ι p N q hq

end RelEffCartierDivisor

end Divisor

section ClassLevel

variable {R : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type) [Field K]
  [Algebra R K] [IsFractionRing R K] {X : Scheme.{0}}

/-- The λ-class `Det H⁰(X, L) · (Det H¹(X, L))⁻¹ ∈ Pic R` of an `𝒪_X`-module over `S = Spec R`. -/
abbrev lambdaClass (p : X ⟶ Spec (CommRingCat.of R)) (L : X.Modules)
    [Module.Finite R (HR (baseHom p) L 0)] [Module.Finite R (HR (baseHom p) L 1)] :
    CommRing.Pic R :=
  sheafLambdaClass K (baseAction (baseHom p) L) ⊤

variable {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

omit [IsDomain R] [IsDedekindDomain R] in
/-- The base-ring action commutes with `N(-D) ⟶ N`. -/
theorem insertion_comm₁ (N : X.Modules) (r : R) :
    baseAct (baseHom p) (twistDown E.ι N) r ≫
        (ArithCoh.TwistGeneration.abelianKernelSequence
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      (ArithCoh.TwistGeneration.abelianKernelSequence
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f ≫
        baseAct (baseHom p) N r :=
  ArithCoh.TwistGeneration.module_baseAct_naturality (baseHom p) (kernel.ι _) r

omit [IsDomain R] [IsDedekindDomain R] in
/-- The base-ring action commutes with `N ⟶ ι_* ι^* N`. -/
theorem insertion_comm₂ (N : X.Modules) (r : R) :
    baseAct (baseHom p) N r ≫
        (ArithCoh.TwistGeneration.abelianKernelSequence
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g =
      (ArithCoh.TwistGeneration.abelianKernelSequence
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g ≫
        baseAct (baseHom p) (restrictQuot E.ι N) r :=
  ArithCoh.TwistGeneration.module_baseAct_naturality (baseHom p) _ r

/-- **`H⁰(D, N|_D)` is a finite `R`-module** once `H⁰(X, N)` and `H¹(X, N(-D))` are: it sits in the
exact sequence `H⁰(X, N) ⟶ H⁰(X, ι_* ι^* N) ⟶ H¹(X, N(-D))` over the Noetherian ring `R`. -/
theorem finite_restrict_H0 (N : X.Modules) (hN : LocallyRankOne N)
    [Module.Finite R (HR (baseHom p) N 0)] [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1)] :
    Module.Finite R (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  have hS := abelianInsertionSequence_shortExact E.ι N hN
  haveI : Module.Finite R (HR (baseHom p) (restrictQuot E.ι N) 0) :=
    module_finite_of_exact
      (H'mapR (baseAction (baseHom p) N) (baseAction (baseHom p) (restrictQuot E.ι N)) _
        (insertion_comm₂ E N) 0 ⊤)
      (extConnR hS (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
        (baseAction (baseHom p) (restrictQuot E.ι N)) (insertion_comm₁ E N)
        (insertion_comm₂ E N) 0 ⊤)
      (range_H'mapR_g_eq_ker_extConnR hS _ _ _ (insertion_comm₁ E N) (insertion_comm₂ E N) 0 ⊤)
  exact Module.Finite.equiv (restrictQuot_linearEquiv E.ι p N 0)

/-- **CUBE-H2. Class-level divisor insertion.** For an effective relative Cartier divisor `D`
finite flat over `S = Spec R` and a line bundle `N` on `X` whose `N` and `N(-D)` have finite
`H⁰`, `H¹`,

`λ(N) = λ(N(-D)) · Det_R H⁰(D, N|_D)` in `Pic R`. -/
theorem lambdaClass_insertion (N : X.Modules) (hN : LocallyRankOne N)
    [Module.Finite R (HR (baseHom p) N 0)] [Module.Finite R (HR (baseHom p) N 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1)] :
    haveI := finite_restrict_H0 E N hN
    lambdaClass K p N = lambdaClass K p (twistDown E.ι N) *
      modDet K (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := finite_restrict_H0 E N hN
  have hS := abelianInsertionSequence_shortExact E.ι N hN
  haveI h31 := E.restrictQuot_H_subsingleton N hN 1 one_pos
  haveI : Module.Finite R (HR (baseHom p) (restrictQuot E.ι N) 0) :=
    Module.Finite.equiv (restrictQuot_linearEquiv E.ι p N 0).symm
  haveI : Module.Finite R (HR (baseHom p) (restrictQuot E.ι N) 1) :=
    module_finite_of_subsingleton
  have h := sheafLambdaClass_exact_of_H1_subsingleton hS
    (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (baseAction (baseHom p) (restrictQuot E.ι N)) (insertion_comm₁ E N) (insertion_comm₂ E N)
    ⊤ K h31
  rw [lambdaClass, lambdaClass, h, modDet_congr K (restrictQuot_linearEquiv E.ι p N 0)]

end ClassLevel

end ArithCoh.DRR.Divisor
