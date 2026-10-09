module

public import RequestProject.ClosedImmersion.ProjectivePushforward
public import RequestProject.TwistGeneration.KernelLinearSequences

/-!
# Coefficient naturality of the actual base-linear closed-immersion comparison

The maps are the existing module-sheaf cohomology maps. The square follows
from actual derived Ext naturality, including the transported base action.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})

local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

local instance (X : TopCat.{0}) : Abelian (X.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology X)
    (D := AddCommGrpCat.{0})

local instance (X : TopCat.{0}) : HasExt.{0} (X.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0}))

namespace ArithCoh.ClosedImmersion

variable {S T : Scheme.{0}} {R : Type} [CommRing R]
  (i : S ⟶ T) [IsClosedImmersion i] {M N : S.Modules} (f : M ⟶ N) (q : ℕ)

/-- The actual base-linear closed-immersion comparison commutes with coefficient maps. -/
theorem closedImmersion_sheafH_linearEquiv_naturality (φ : R →+* Γ(T, ⊤))
    (x : HR φ (pushforward i M) q) :
    closedImmersion_sheafH_linearEquiv i N q φ
      (cohomologyLinearMap φ ((Scheme.Modules.pushforward i).map f) q x) =
    cohomologyLinearMap (i.appTop.hom.comp φ) f q
      (closedImmersion_sheafH_linearEquiv i M q φ x) := by
  change closedImmersion_sheafH_equiv i N q
    (H'map ((moduleSheafToAb T).map ((Scheme.Modules.pushforward i).map f)) q ⊤ x) =
    H'map ((moduleSheafToAb S).map f) q ⊤ (closedImmersion_sheafH_equiv i M q x)
  have hm : (moduleSheafToAb T).map ((Scheme.Modules.pushforward i).map f) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base).map
        ((moduleSheafToAb S).map f) := by
    apply Sheaf.hom_ext
    ext U s
    rfl
  rw [hm]
  have h := closedEmbedding_sheafH'_equiv_naturality i.base i.isClosedEmbedding
    ((moduleSheafToAb S).map f) q ⊤ x
  change closedImmersion_sheafH_equiv i N q
    (H'map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base).map
      ((moduleSheafToAb S).map f)) q ⊤ x) =
    H'map ((moduleSheafToAb S).map f) q ⊤ (closedImmersion_sheafH_equiv i M q x) at h
  exact h

/-- The same naturality square over specified, genuinely commuting structure maps. -/
theorem closedImmersion_sheafH_over_linearEquiv_naturality
    (pS : S ⟶ Spec (CommRingCat.of R)) (pT : T ⟶ Spec (CommRingCat.of R))
    (hi : i ≫ pT = pS) (x : HR (baseHom pT) (pushforward i M) q) :
    closedImmersion_sheafH_over_linearEquiv i N q pS pT hi
      (cohomologyLinearMap (baseHom pT) ((Scheme.Modules.pushforward i).map f) q x) =
    cohomologyLinearMap (baseHom pS) f q
      (closedImmersion_sheafH_over_linearEquiv i M q pS pT hi x) := by
  subst pS
  simpa only [closedImmersion_sheafH_over_linearEquiv,
    closedImmersion_sheafH_overBase_linearEquiv,baseHom_comp] using
      closedImmersion_sheafH_linearEquiv_naturality i f q (baseHom pT) x

open NumberField
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules} (g : L ⟶ L')

/-- The original arithmetic-curve transport is natural for the actual sheaf maps. -/
theorem arithmeticCurve_sheafH_linearEquiv_naturality (q : ℕ)
    (x : HR (baseHom (ArithCoh.Projective.structureMap (𝓞 K) C.dimension))
      (pushforward C.embedding L) q) :
    arithmeticCurve_sheafH_linearEquiv C L' q
      (cohomologyLinearMap (baseHom (ArithCoh.Projective.structureMap (𝓞 K) C.dimension))
        ((Scheme.Modules.pushforward C.embedding).map g) q x) =
    cohomologyLinearMap (baseHom C.f) g q
      (arithmeticCurve_sheafH_linearEquiv C L q x) := by
  haveI := C.closed
  exact closedImmersion_sheafH_over_linearEquiv_naturality C.embedding g q C.f
    (ArithCoh.Projective.structureMap (𝓞 K) C.dimension) C.overBase x

end ArithCoh.ClosedImmersion
