module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Transport
public import RequestProject.DRR.Divisor.SheafLambdaExact
public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.TwistGeneration.KernelLinearSequences

/-!
# The ORIGINAL two-Cartier supported quotient: exact H0 and vanishing H1

The original E/F supported sheaf sequence was constructed as an actual
`ShortExact` in `OriginalDoubleSupportedShortExact`:

  0 → Q_E(N(-F)) → Q_{E,F}(N) → Q_F(N) → 0.

There is a KNOWN exact functor from O_X-module sheaves to abelian sheaves
(`TwistGeneration.moduleSheafToAb`). Apply that exact functor to the
UNCHANGED original sequence, retaining the original base-ring action.

The original finite-flat E and F supports have ZERO H1 in their
respective one-divisor supported quotient sheaves. Thus the actual
R-linear Ext long exact sequence yields:

  0 → H0(Q_E(N(-F))) → H0(Q_{E,F}(N))
       → H0(Q_F(N)) → 0,

and H1(Q_{E,F}(N)) = 0, WITHOUT assuming that H1(N) or H1(N(-E))
or H1(N(-F)) vanish.

This is a geometric/cohomological original-producer: the actual H0 maps
are the ones compared to the original S6 `commonCechTruncationH0` in
`OriginalDoubleSupportedH0Transport`. No arbitrary affine restriction is
assumed finite over the arithmetic base.

The corresponding total-H0 finiteness/projectivity and integral
determinant exchange are still separate obligations. This source
is NOT Lean-compiled or kernel/axiom-certified.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original global double-supported sheaf short complex, with
exactness preserved by the ALREADY CONSTRUCTED module-sheaf-to-abelian-
sheaf exact functor. All three are literally the original sheaves
under the canonical functor; no alternate Čech model appears. -/
def originalDoubleSupportedAbelianShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex
      (Sheaf (Opens.grothendieckTopology C.X) AddCommGrpCat.{0}) :=
  (originalDoubleSupportedShortComplex C E F N hN).map
    (moduleSheafToAb C.X)

/-- The ORIGINAL sequence remains short exact after forgetting from
module sheaves to abelian sheaves. This is Mathlib's genuine exact
functor theorem, not an assumed cohomological exactness statement. -/
theorem originalDoubleSupportedAbelianShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedAbelianShortComplex C E F N hN).ShortExact :=
  (originalDoubleSupportedShortExact C E F N hN).map_of_exact
    (moduleSheafToAb C.X)

/-- The first arrow is R-linear on the ORIGINAL base-action sheaves.
It is induced by the actual Cartier-supported inclusion. -/
theorem originalDoubleSupportedAbelian_first_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (restrictQuot E.ι (twistDown F.ι N))).act r ≫
      (originalDoubleSupportedAbelianShortComplex C E F N hN).f =
      (originalDoubleSupportedAbelianShortComplex C E F N hN).f ≫
        (baseAction (baseHom C.f)
          (originalDoubleSupportedQuotient C E F N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalInnerSupportToDoubleQuotient C E F N hN) r

/-- The last arrow is R-linear on the ORIGINAL base-action sheaves.
It is induced by the genuine total-quotient-to-F restriction. -/
theorem originalDoubleSupportedAbelian_last_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N)).act r ≫
      (originalDoubleSupportedAbelianShortComplex C E F N hN).g =
      (originalDoubleSupportedAbelianShortComplex C E F N hN).g ≫
        (baseAction (baseHom C.f) (restrictQuot F.ι N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalDoubleSupportedQuotientToLast C E F N) r

/-- Mathlib's ORIGINAL Ext long exact sequence: if H1 of the two
END supported sheaves vanish, H1 of the middle sheaf vanishes too.
This works for any R-linear short exact abelian sheaf sequence,
with the actual connecting maps and H1 cohomology modules. -/
theorem middleH1_subsingleton_of_supportedEnds
    {R : Type} [CommRing R] {X : TopCat.{0}}
    [HasExt.{0}
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    {S : ShortComplex
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact)
    (ρA : SheafRAction R S.X₁) (ρB : SheafRAction R S.X₂)
    (ρC : SheafRAction R S.X₃)
    (hf : ∀ r, ρA.act r ≫ S.f = S.f ≫ ρB.act r)
    (hg : ∀ r, ρB.act r ≫ S.g = S.g ≫ ρC.act r)
    (U : Opens X)
    [Subsingleton (RH ρA 1 U)]
    [Subsingleton (RH ρC 1 U)] :
    Subsingleton (RH ρB 1 U) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : RH ρB 1 U, z = 0 := by
    intro z
    have hz : z ∈ LinearMap.ker (H'mapR ρB ρC S.g hg 1 U) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← range_H'mapR_f_eq_ker_H'mapR_g
      hS ρA ρB ρC hf hg 1 U] at hz
    obtain ⟨a, ha⟩ := hz
    calc
      z = H'mapR ρA ρB S.f hf 1 U a := ha.symm
      _ = 0 := by
        have h : a = 0 := Subsingleton.elim _ _
        rw [h, map_zero]
  exact (hzero x).trans (hzero y).symm

/-- H0 of a genuine R-linear short exact abelian sheaf sequence
is a genuine R-linear EXACT ROW if H1 of the FIRST sheaf vanishes.
No H1 vanishing of a source or ambient LINE bundle is assumed. -/
def supportedH0ExactRowOfAcyclicFirst
    {R : Type} [CommRing R] {X : TopCat.{0}}
    [HasExt.{0}
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    {S : ShortComplex
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact)
    (ρA : SheafRAction R S.X₁) (ρB : SheafRAction R S.X₂)
    (ρC : SheafRAction R S.X₃)
    (hf : ∀ r, ρA.act r ≫ S.f = S.f ≫ ρB.act r)
    (hg : ∀ r, ρB.act r ≫ S.g = S.g ≫ ρC.act r)
    (U : Opens X) [Subsingleton (RH ρA 1 U)] :
    ExactRow R (RH ρA 0 U) (RH ρB 0 U) (RH ρC 0 U) where
  i := H'mapR ρA ρB S.f hf 0 U
  q := H'mapR ρB ρC S.g hg 0 U
  injective := H'mapR_f_zero_injective hS ρA ρB hf U
  surjective := by
    intro z
    have hz : z ∈ LinearMap.ker
      (extConnR hS ρA ρB ρC hf hg 0 U) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← range_H'mapR_g_eq_ker_extConnR
      hS ρA ρB ρC hf hg 0 U] at hz
    exact hz
  exact := LinearMap.exact_iff.mpr
    (range_H'mapR_f_eq_ker_H'mapR_g
      hS ρA ρB ρC hf hg 0 U)

end ArithCoh.DRR.Divisor
