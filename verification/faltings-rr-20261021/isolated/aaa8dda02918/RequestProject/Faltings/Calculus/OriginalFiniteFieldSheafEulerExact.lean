module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSixTermEuler
public import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
public import RequestProject.PNCohomology.LESFinitenessCore


/-!
# Derived sheaf Euler DIMENSION additivity (not just determinant class)

The DRR donor already constructs the actual base-linear six-term
cohomology sequence of a short exact sequence of abelian sheaves:
H⁰(F1)→H⁰(F2)→H⁰(F3)→H¹(F1)→H¹(F2)→H¹(F3)→H²(F1).

Its Picard-class result is not enough for the ORIGINAL vertical
Euler dimension, which must ultimately be multiplied by log Norm(v).

This module reuses all four pinned DRR and SheafCoh exactness
results and the preceding independent rank-nullity theorem, to
obtain the genuine integer Euler-dimension additivity whenever
H²(F1)=0 and H⁰,H¹ of the three terms are finite-dimensional.

The proof does not assume any Euler/rank equality, nor erase
H¹(F3). In particular no finite-flat horizontal divisor record
or arbitrary curve degree exists at this layer.

Source-only candidate. No Lean kernel certification.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

/-- The genuine k-linear DRR long exact cohomology sequence
has the correct alternating finite-dimensional Euler identity.
Only H²(F1) vanishes; H¹(F3) may be nonzero. -/
theorem originalFiniteField_sheafEuler_exact
    {X : TopCat.{0}} {k : Type} [Field k]
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact)
    (ρ₁ : SheafRAction k S.X₁)
    (ρ₂ : SheafRAction k S.X₂)
    (ρ₃ : SheafRAction k S.X₃)
    (hf : ∀ a, ρ₁.act a ≫ S.f = S.f ≫ ρ₂.act a)
    (hg : ∀ a, ρ₂.act a ≫ S.g = S.g ≫ ρ₃.act a)
    [Module.Finite k (RH ρ₁ 0 ⊤)]
    [Module.Finite k (RH ρ₂ 0 ⊤)]
    [Module.Finite k (RH ρ₃ 0 ⊤)]
    [Module.Finite k (RH ρ₁ 1 ⊤)]
    [Module.Finite k (RH ρ₂ 1 ⊤)]
    [Module.Finite k (RH ρ₃ 1 ⊤)]
    (h2 : Subsingleton (RH ρ₁ 2 ⊤)) :
    (Module.finrank k (RH ρ₂ 0 ⊤) : ℤ) -
        (Module.finrank k (RH ρ₂ 1 ⊤) : ℤ) =
      ((Module.finrank k (RH ρ₁ 0 ⊤) : ℤ) -
        (Module.finrank k (RH ρ₁ 1 ⊤) : ℤ)) +
      ((Module.finrank k (RH ρ₃ 0 ⊤) : ℤ) -
        (Module.finrank k (RH ρ₃ 1 ⊤) : ℤ)) := by
  let f0 := H'mapR ρ₁ ρ₂ S.f hf 0 ⊤
  let g0 := H'mapR ρ₂ ρ₃ S.g hg 0 ⊤
  let δ0 := extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  let f1 := H'mapR ρ₁ ρ₂ S.f hf 1 ⊤
  let g1 := H'mapR ρ₂ ρ₃ S.g hg 1 ⊤
  have hinj : Function.Injective f0 :=
    ArithCoh.DRR.H'mapR_f_zero_injective hS ρ₁ ρ₂ hf ⊤
  have hfg : LinearMap.range f0 = LinearMap.ker g0 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  have hgδ : LinearMap.range g0 = LinearMap.ker δ0 :=
    range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  have hδf : LinearMap.range δ0 = LinearMap.ker f1 :=
    ArithCoh.DRR.range_extConnR_eq_ker_H'mapR_f
      hS ρ₁ ρ₂ ρ₃ hf hg ⊤ 0
  have hfg1 : LinearMap.range f1 = LinearMap.ker g1 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 1 ⊤
  have hsurj : Function.Surjective g1 := by
    rw [← LinearMap.range_eq_top]
    change LinearMap.range
      (H'mapR ρ₂ ρ₃ S.g hg 1 ⊤) = ⊤
    rw [range_H'mapR_g_eq_ker_extConnR
      hS ρ₁ ρ₂ ρ₃ hf hg 1 ⊤,
      LinearMap.ker_eq_top]
    ext a
    exact Subsingleton.elim _ _
  exact originalFiniteField_sixTerm_eulerRank
    f0 g0 δ0 f1 g1 hinj hfg hgδ hδf hfg1 hsurj

end ArithCoh.Faltings.Calculus
