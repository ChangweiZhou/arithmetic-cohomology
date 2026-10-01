module

public import RequestProject.SheafCohomology.P1SheafCohomology
public import RequestProject.Geometry.P1KaehlerSheaf
public import RequestProject.Geometry.P1Cohomology

/-!
# Round 3B corollaries: explicit sheaf cohomology of `O(n)` and of `Ω` on `ℙ¹_R`

All statements are about Mathlib's derived-functor sheaf cohomology `Sheaf.H'`, i.e. `Ext` in
abelian sheaves, of the actual sheaves on `Proj R[X₀,X₁]`:

* `P1Twist_sheafH0_free`: `H⁰(ℙ¹, O(n)) ≃+ R^{max(n+1,0)}`;
* `P1Twist_sheafH1_free`: `H¹(ℙ¹, O(n)) ≃+ R^{max(-n-1,0)}`;
* `P1Twist_sheafH0_eq_zero`: `H⁰(ℙ¹, O(n)) = 0` for `n ≤ -1`;
* `P1Twist_sheafH1_eq_zero`: `H¹(ℙ¹, O(n)) = 0` for `n ≥ -1`;
* `P1Kaehler_sheafH1_equiv`: `H¹(ℙ¹, Ω) ≃+ R` for the glued Kähler sheaf, via T9.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- `H⁰(ℙ¹_R, O(n)) ≃+ R^{max(n+1, 0)}` (actual sheaf cohomology). -/
def P1Twist_sheafH0_free (n : ℤ) :
    (twistAb R n).H' 0 ⊤ ≃+ (Fin (P1Cech.h0rank n) → R) :=
  (P1Twist_sheafH0_equiv R n).trans (P1Cech.h0Equiv R R n).toAddEquiv

/-- `H¹(ℙ¹_R, O(n)) ≃+ R^{max(-n-1, 0)}` (actual sheaf cohomology). -/
def P1Twist_sheafH1_free (n : ℤ) :
    (twistAb R n).H' 1 ⊤ ≃+ (Fin (P1Cech.h1rank n) → R) :=
  (P1Twist_sheafH1_equiv R n).trans (P1Cech.h1Equiv R R n).toAddEquiv

/-- `H⁰(ℙ¹_R, O(n)) = 0` for `n ≤ -1`. -/
theorem P1Twist_sheafH0_eq_zero {n : ℤ} (hn : n ≤ -1) : Subsingleton ((twistAb R n).H' 0 ⊤) := by
  have h := P1Cech.H0_eq_bot R R hn
  refine (P1Twist_sheafH0_equiv R n).toEquiv.subsingleton_congr.2 ⟨fun a b => ?_⟩
  exact Subtype.ext (((Submodule.eq_bot_iff _).1 h _ a.2).trans
    ((Submodule.eq_bot_iff _).1 h _ b.2).symm)

/-- `H¹(ℙ¹_R, O(n)) = 0` for `n ≥ -1`. -/
theorem P1Twist_sheafH1_eq_zero {n : ℤ} (hn : -1 ≤ n) : Subsingleton ((twistAb R n).H' 1 ⊤) :=
  (P1Twist_sheafH1_equiv R n).toEquiv.subsingleton_congr.2 (P1Cech.H1_subsingleton R R hn)

/-- The abelian sheaf underlying the glued Kähler sheaf. -/
abbrev kaehlerAb : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).obj (P1KaehlerSheaf R)

/-- An isomorphism of abelian sheaves induces an isomorphism on sheaf cohomology. -/
def sheafH'_congr {F G : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u}}
    (e : F ≅ G) (q : ℕ) (W : (P1Proj R).Opens) : F.H' q W ≃+ G.H' q W :=
  (((Sheaf.cohomologyPresheafFunctor _ q).mapIso e).app (op W)).addCommGroupIsoToAddEquiv

/-- `H¹(ℙ¹_R, Ω) ≃+ H¹(ℙ¹_R, O(-2))`, induced by the T9 isomorphism `Ω ≅ O(-2)`. -/
def P1Kaehler_sheafH1_equiv_twist :
    (kaehlerAb R).H' 1 ⊤ ≃+ (twistAb R (-2)).H' 1 ⊤ :=
  sheafH'_congr R ((SheafOfModules.toSheaf _).mapIso (P1Kaehler_iso_twist R)) 1 ⊤

/-- **`H¹(ℙ¹_R, Ω) ≃+ R`** (actual sheaf cohomology of the glued Kähler sheaf). -/
def P1Kaehler_sheafH1_equiv : (kaehlerAb R).H' 1 ⊤ ≃+ (Fin 1 → R) :=
  (P1Kaehler_sheafH1_equiv_twist R).trans (P1Twist_sheafH1_free R (-2))

/-- `H⁰(ℙ¹_R, Ω) = 0`. -/
theorem P1Kaehler_sheafH0_eq_zero : Subsingleton ((kaehlerAb R).H' 0 ⊤) :=
  (sheafH'_congr R ((SheafOfModules.toSheaf _).mapIso (P1Kaehler_iso_twist R)) 0 ⊤).toEquiv.subsingleton_congr.2
    (P1Twist_sheafH0_eq_zero R (by norm_num))

end ArithCoh.P1Geom
