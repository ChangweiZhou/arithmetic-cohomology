module

public import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
public import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore

/-! The original Ext exact-row receiving helpers on the original cohomology maps. -/
@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.DRR.InsertionMaps
namespace ArithCoh.DRR.Divisor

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
      hS ρA ρB ρC hf hg 0 U).symm

end ArithCoh.DRR.Divisor
