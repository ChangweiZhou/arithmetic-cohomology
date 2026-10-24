module

public import RequestProject.Curves.FiniteAffineCover
public import RequestProject.SheafCohomology.MayerVietorisNaturalityActionCompatible

/-!
# Round 4C (C3, C4): general two-open Mayer–Vietoris

**(C3)** `mayerVietoris_exact`: for *any* abelian sheaf `F` on *any* topological space and *any*
two opens `U`, `V`, Mathlib's Mayer–Vietoris sequence

  `Hⁿ(U ⊔ V) → Hⁿ(U) ⊞ Hⁿ(V) → Hⁿ(U ⊓ V) → Hⁿ⁺¹(U ⊔ V) → Hⁿ⁺¹(U) ⊞ Hⁿ⁺¹(V)`

of derived-functor cohomology groups is exact, for every `n`.  Together with
`mayerVietoris_H0_left_exact` (`0 → F(U ⊔ V) → F(U) × F(V)`, the sheaf axiom, with `H⁰ = sections`)
this is the full long exact sequence starting with `0`.  This is the strongest scope available:
it is Mathlib's theorem `MayerVietorisSquare.sequence_exact` instantiated at the square of opens.

**(C4)** `mayerVietoris_H0_equiv`, `mayerVietoris_H1_equiv`, `mayerVietoris_H2_eq_zero`: for an
`𝒪_X`-module `L` on a scheme, trivialised on affine opens `U` and `V`,

  `H⁰(U ⊔ V, L) ≃+ ker δ`,   `H¹(U ⊔ V, L) ≃+ coker δ`,

with `δ : L(U) × L(V) → L(U ⊓ V)`, `(s, t) ↦ t|_{U⊓V} - s|_{U⊓V}`; if moreover `U ⊓ V` is affine
(automatic when `X` is separated, by C1) then `H²(U ⊔ V, L) = 0`.  The required affine vanishing is
proved (C2), not assumed.  No polynomial ring appears.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

section General

variable {X : TopCat.{u}} [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U V : Opens X)

/-- **(C3) The Mayer–Vietoris long exact sequence** of derived-functor sheaf cohomology, for any
abelian sheaf `F` and any two opens `U`, `V`, in every degree. -/
theorem mayerVietoris_exact (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    ((Opens.mayerVietorisSquare U V).sequence F n₀ n₁ h).Exact :=
  (Opens.mayerVietorisSquare U V).sequence_exact F n₀ n₁ h

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- **(C3), the initial `0`.** Restriction `F(U ⊔ V) → ker(F(U) × F(V) → F(U ⊓ V))` is bijective
(sheaf axiom); in particular `0 → H⁰(U ⊔ V) → H⁰(U) × H⁰(V)` is exact. -/
theorem mayerVietoris_H0_left_exact : Function.Bijective (twoOpenRestrict F U V) :=
  twoOpenRestrict_bijective F U V

end General

section Schemes

variable {X : Scheme.{u}} (L : X.Modules) {U V : X.Opens}

/-- **(C4), degree 0.** `H⁰(U ⊔ V, L) ≃+ ker δ`, unconditionally. -/
def mayerVietoris_H0_equiv :
    (modAb L).H' 0 (U ⊔ V) ≃+ (twoOpenD (X := X.toTopCat) (modAb L) U V).ker :=
  H0_union_equiv (X := X.toTopCat) (modAb L) U V

/-- **(C4), degree 1.** If `L` is trivialised on the affine opens `U` and `V`, then
`H¹(U ⊔ V, L) ≃+ coker δ`. -/
def mayerVietoris_H1_equiv (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (tU : ModuleTrivialOn L U) (tV : ModuleTrivialOn L V) :
    (modAb L).H' 1 (U ⊔ V) ≃+
      ((modAb L).val.obj (op (U ⊓ V)) ⧸ (twoOpenD (X := X.toTopCat) (modAb L) U V).range) :=
  H1_union_equiv (X := X.toTopCat) (modAb L) U V (affine_vanishing_H1 hU tU)
    (affine_vanishing_H1 hV tV)

/-- **(C4), degree 2.** If `L` is trivialised on the affine opens `U`, `V` and `U ⊓ V` is affine,
then `H²(U ⊔ V, L) = 0`. -/
theorem mayerVietoris_H2_eq_zero (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) (tU : ModuleTrivialOn L U) (tV : ModuleTrivialOn L V) :
    Subsingleton ((modAb L).H' 2 (U ⊔ V)) :=
  H2_union_subsingleton (X := X.toTopCat) (modAb L) U V
    (affine_vanishing_H1 hUV (tU.mono inf_le_left)) (affine_vanishing_H2 hU tU)
    (affine_vanishing_H2 hV tV)

/-- **(C4), degree 2, separated case.** On a separated scheme, an `𝒪_X`-module trivialised on two
affine opens `U`, `V` has `H²(U ⊔ V, L) = 0`. -/
theorem mayerVietoris_H2_eq_zero_of_isSeparated [X.IsSeparated] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (tU : ModuleTrivialOn L U) (tV : ModuleTrivialOn L V) :
    Subsingleton ((modAb L).H' 2 (U ⊔ V)) :=
  mayerVietoris_H2_eq_zero L hU hV (isAffineOpen_inf_of_isSeparated hU hV) tU tV

end Schemes

end ArithCoh.Curves
