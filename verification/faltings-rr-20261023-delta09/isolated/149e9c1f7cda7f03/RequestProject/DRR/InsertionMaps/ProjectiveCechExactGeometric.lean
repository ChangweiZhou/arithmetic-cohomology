module

public import RequestProject.DRR.InsertionMaps.SmartTruncationExact
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.TwistGeneration.KernelSequences
public import RequestProject.Projective.QcohAffineVanishing
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.ProjectiveFiniteness.StandardIntersectionAcyclicCore
public import RequestProject.PNSerreDuality.ConcentratedTerms
public import RequestProject.SerreLambda.FullCechCohomology

/-!
# Actual projective Čech exact rows and smart truncation

The actual maps of a short exact module-sheaf sequence give exact rows on the
standard projective Čech cover. Quasicoherence of the kernel supplies the
local quotient lifts. Kernel H² vanishing supplies the global correction
needed for exactness of the actual smart truncations. No map is reconstructed
from abstract cohomology groups.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.SheafCoh
  ArithCoh.CechSys ArithCoh.ProjectiveFiniteness

local instance projectiveCechHasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})

local instance projectiveCechHasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.DRR.InsertionMaps.ProjectiveCech

variable {R : Type} [CommRing R] {N : ℕ}
  (S : ShortComplex (space R N).Modules) (hS : S.ShortExact)


include hS in
/-- The actual abelian sheaf sequence is short exact by the proved exact
forgetful functor, including actual sheafification colimits. -/
theorem abelianSequence_shortExact :
    (S.map (ArithCoh.TwistGeneration.moduleSheafToAb (space R N))).ShortExact := by
  haveI := ArithCoh.ClosedImmersion.modulesToAb_preservesFiniteColimits (space R N)
  exact hS.map_of_exact _


include hS in
/-- Injectivity comes from the actual section map on every intersection. -/
theorem cochain_injective (q : ℕ) : Function.Injective (moduleCechLinearMap S.f q) := by
  intro x y h
  apply Subtype.ext
  funext I
  exact sections_f_injective (abelianSequence_shortExact S hS) (stdInter R N I)
    (congrFun (congrArg Subtype.val h) I)

variable [S.X₁.IsQuasicoherent]


include hS in
/-- Affine kernel acyclicity gives actual sectionwise quotient lifts. -/
theorem sections_surjective {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    Function.Surjective (S.g.app (stdInter R N I)) := by
  have hU := isAffineOpen_stdInter (R := R) hI
  exact sections_g_surjective_of_cechRefinable (abelianSequence_shortExact S hS) _
    (cechRefinable_of_localizesOn hU (localizesOn_of_isQuasicoherent S.X₁ hU))


include hS in
/-- The actual quotient lifts assemble into all Čech degrees. -/
theorem cochain_surjective (q : ℕ) : Function.Surjective (moduleCechLinearMap S.g q) := by
  classical
  intro x
  let A := baseCechSystem (baseAction (pnBase R N) S.X₂) (pnSys R N)
  let B := baseCechSystem (baseAction (pnBase R N) S.X₃) (pnSys R N)
  have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = q + 1},
      ∃ y : A.M I.1, S.g.app (stdInter R N I.1) y = x.1 I.1 := by
    intro I
    apply sections_surjective S hS
    exact Finset.card_pos.mp (by rw [I.2]; omega)
  choose y hy using hlift
  let c := (concentratedCochainsEquiv A (q + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv B (q + 1)).injective
  funext I
  change S.g.app (stdInter R N I.1) (c.1 I.1) = x.1 I.1
  have hc : c.1 I.1 = y I :=
    congrFun ((concentratedCochainsEquiv A (q + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I


include hS in
/-- Exactness uses the actual section maps and no splitting on cohomology. -/
theorem cochain_exact (q : ℕ) :
    Function.Exact (moduleCechLinearMap S.f q) (moduleCechLinearMap S.g q) := by
  classical
  intro x
  constructor
  · intro hx
    let A := baseCechSystem (baseAction (pnBase R N) S.X₁) (pnSys R N)
    let B := baseCechSystem (baseAction (pnBase R N) S.X₂) (pnSys R N)
    have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = q + 1},
        ∃ y : A.M I.1, S.f.app (stdInter R N I.1) y = x.1 I.1 := by
      intro I
      exact sections_exact (abelianSequence_shortExact S hS) _ _
        (congrFun (congrArg Subtype.val hx) I.1)
    choose y hy using hlift
    let c := (concentratedCochainsEquiv A (q + 1)).symm y
    refine ⟨c, ?_⟩
    apply (concentratedCochainsEquiv B (q + 1)).injective
    funext I
    change S.f.app (stdInter R N I.1) (c.1 I.1) = x.1 I.1
    have hc : c.1 I.1 = y I :=
      congrFun ((concentratedCochainsEquiv A (q + 1)).apply_symm_apply y) I
    rw [hc]
    exact hy I
  · rintro ⟨y,rfl⟩
    change ((moduleCechLinearMap S.g q).comp (moduleCechLinearMap S.f q)) y = 0
    rw [moduleCechLinearMap_comp, S.zero, moduleCechLinearMap_zero]
    rfl


/-- Degreewise exact rows of the actual ambient projective Čech complexes. -/
def cochainRow (q : ℕ) :
    ExactRow R (actualModuleCochains S.X₁ q) (actualModuleCochains S.X₂ q)
      (actualModuleCochains S.X₃ q) where
  i := moduleCechLinearMap S.f q
  q := moduleCechLinearMap S.g q
  injective := cochain_injective S hS q
  surjective := cochain_surjective S hS q
  exact := cochain_exact S hS q


/-- The actual projective Čech differential. -/
abbrev differential (F : (space R N).Modules) (q : ℕ) :=
  concentratedDifferential (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)) (q + 1)


/-- Consecutive genuine Čech differentials compose to zero. -/
theorem differential_comp (F : (space R N).Modules) (q : ℕ) :
    differential F (q + 1) ∘ₗ differential F q = 0 := by
  apply LinearMap.ext
  intro c
  exact Subtype.ext ((baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)).d_d c.val)


/-- Actual neighboring exact cochain rows and their actual differentials. -/
def consecutiveRows (q : ℕ) : ExactTwoTerm
    (differential S.X₁ q) (differential S.X₂ q) (differential S.X₃ q) where
  row0 := cochainRow S hS q
  row1 := cochainRow S hS (q + 1)
  square_i := by apply LinearMap.ext; intro c; exact moduleCechLinearMap_d S.f q c
  square_q := by apply LinearMap.ext; intro c; exact moduleCechLinearMap_d S.g q c

variable [Subsingleton (HR (pnBase R N) S.X₁ 2)]


/-- Actual sheaf H² vanishing fills the actual Čech cycle obstruction. -/
theorem kernel_H2_boundary (a2 : actualModuleCochains S.X₁ 2)
    (ha2 : differential S.X₁ 2 a2 = 0) : a2 ∈ LinearMap.range (differential S.X₁ 1) := by
  let ρ := baseAction (pnBase R N) S.X₁
  let O := pnSys R N
  let z : baseCechCycles ρ O 3 := ⟨a2,ha2⟩
  haveI : Subsingleton (RH ρ 2 (O.O ∅)) := by
    change Subsingleton (HR (pnBase R N) S.X₁ 2)
    infer_instance
  let e := baseCechCohomologyEquiv ρ O pnSys_cov (projective_acyclic S.X₁) 1
  have hz : (Submodule.Quotient.mk z :
      baseCechCycles ρ O 3 ⧸ LinearMap.range (baseCechBoundary ρ O 2)) = 0 := by
    apply e.injective
    exact Subsingleton.elim _ _
  obtain ⟨a1,ha1⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  exact ⟨a1,congrArg Subtype.val ha1⟩


/-- The actual smart-truncation differential used by S6. -/
abbrev smartDifferential (F : (space R N).Modules) :=
  baseCechBoundary (baseAction (pnBase R N) F) (pnSys R N) 1


/-- Actual sheaf exactness and kernel H² vanishing produce a genuine exact
sequence of the original smart truncations. -/
def smartExact : ExactTwoTerm
    (smartDifferential S.X₁) (smartDifferential S.X₂) (smartDifferential S.X₃) :=
  SmartTruncation.exactTwoTerm (consecutiveRows S hS 1)
    (differential S.X₁ 2) (differential S.X₂ 2) (moduleCechLinearMap S.f 3)
    (cochain_injective S hS 3)
    (by apply LinearMap.ext; intro c; exact moduleCechLinearMap_d S.f 2 c)
    (differential_comp S.X₂ 1) (kernel_H2_boundary S)
    (cochainRow S hS 0) (differential S.X₁ 0) (differential S.X₂ 0)
    (differential S.X₃ 0) (differential_comp S.X₁ 0)
    (differential_comp S.X₂ 0) (differential_comp S.X₃ 0)
    (by apply LinearMap.ext; intro c; exact moduleCechLinearMap_d S.f 0 c)
    (by apply LinearMap.ext; intro c; exact moduleCechLinearMap_d S.g 0 c)


@[simp] theorem smartExact_row0_i :
    (smartExact S hS).row0.i = moduleCechLinearMap S.f 0 := rfl


@[simp] theorem smartExact_row0_q :
    (smartExact S hS).row0.q = moduleCechLinearMap S.g 0 := rfl

end ArithCoh.DRR.InsertionMaps.ProjectiveCech

