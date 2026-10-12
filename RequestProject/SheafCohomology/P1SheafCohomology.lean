module

public import RequestProject.SheafCohomology.SchemeCech
public import RequestProject.SheafCohomology.MayerVietorisSections
public import RequestProject.Geometry.P1ActualCech
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# Round 3B: actual sheaf cohomology of `O(n)` on `ℙ¹_R = Proj R[X₀,X₁]`

Let `𝒪(n)ᵃᵇ` be the abelian sheaf underlying the Round-3A twisting sheaf `P1Twist R n`. We use
Mathlib's derived-functor sheaf cohomology `Sheaf.H'`, i.e. `Ext` in the category of abelian
sheaves on `ℙ¹_R`. We prove:

* `P1Twist_H1_U₀_eq_zero`, `P1Twist_H1_U₁_eq_zero`: `H¹(U_i, O(n)) = 0` for the standard affine
  charts. This is a genuine affine-vanishing argument: injective embedding, local lifting, and the
  partition-of-unity Čech computation on basic opens. It is not circular.
* `P1Twist_sheafH0_equiv : H⁰(ℙ¹, O(n)) ≃+ P1Cech.H0 R R n`;
* `P1Twist_sheafH1_equiv : H¹(ℙ¹, O(n)) ≃+ P1Cech.H1 R R n`.

Combined with Round 2 this computes the actual sheaf cohomology `H⁰`, `H¹` of `O(n)` on `ℙ¹_R`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh

/-- The category of abelian groups `AddCommGrpCat.{u}` is a Grothendieck abelian category. This is
transported from `ModuleCat.{u} (ULift ℤ)`. It provides injective resolutions (and hence
`HasExt`) for abelian sheaves. -/
instance ArithCoh.SheafCoh.addCommGrpCat_isGrothendieckAbelian :
    IsGrothendieckAbelian.{u} AddCommGrpCat.{u} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence)

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- The abelian sheaf underlying the twisting sheaf `O(n)` on `ℙ¹_R`. -/
abbrev twistAb (n : ℤ) : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).obj (P1Twist R n)

/-- The frame `e₀` trivialises `O(n)` on the opens inside `U₀`. -/
def trivialOn₀ (n : ℤ) : TrivialOn (twistAb R n) (U₀ R) where
  e _ hW := (twoChartSecLeft (twistUnit R n) hW).toAddEquiv
  res _ _ hW h s := twoChartSecLeft_res (twistUnit R n) hW h s

/-- The frame `e₁` trivialises `O(n)` on the opens inside `U₁`. -/
def trivialOn₁ (n : ℤ) : TrivialOn (twistAb R n) (U₁ R) where
  e _ hW := (twoChartSecRight (twistUnit R n) hW).toAddEquiv
  res _ _ hW h s := twoChartSecRight_res (twistUnit R n) hW h s

lemma isAffineOpen_U₀ : IsAffineOpen (U₀ R) :=
  Proj.isAffineOpen_basicOpen (P1Grading R) (Xc 0) (Xc_mem 0) one_pos

lemma isAffineOpen_U₁ : IsAffineOpen (U₁ R) :=
  Proj.isAffineOpen_basicOpen (P1Grading R) (Xc 1) (Xc_mem 1) one_pos

/-- **Affine vanishing on the chart `U₀`**: `H¹(U₀, O(n)) = 0` (derived-functor cohomology). -/
theorem P1Twist_H1_U₀_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 1 (U₀ R)) :=
  H1_subsingleton_of_trivialOn_affine.{u} (X := P1Proj R) (F := twistAb R n)
    (isAffineOpen_U₀ R) (trivialOn₀ R n)

/-- **Affine vanishing on the chart `U₁`**: `H¹(U₁, O(n)) = 0` (derived-functor cohomology). -/
theorem P1Twist_H1_U₁_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 1 (U₁ R)) :=
  H1_subsingleton_of_trivialOn_affine.{u} (X := P1Proj R) (F := twistAb R n)
    (isAffineOpen_U₁ R) (trivialOn₁ R n)

/-- Transport of sheaf cohomology along an equality of opens. -/
def H'congr (F : Sheaf (Opens.grothendieckTopology (P1Proj R)) AddCommGrpCat.{u}) (q : ℕ)
    {A B : (P1Proj R).Opens} (h : A = B) : F.H' q A ≃+ F.H' q B := by
  subst h
  exact AddEquiv.refl _

/-- The Čech differential of the abelian sheaf is the Round-3A geometric Čech differential. -/
lemma twoOpenD_eq_geometricCechD (n : ℤ) :
    twoOpenD (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R) = geometricCechD R n := rfl

/-- **`H⁰(ℙ¹_R, O(n)) ≃+ P1Cech.H0 R R n`**, for Mathlib's derived-functor sheaf cohomology. -/
def P1Twist_sheafH0_equiv (n : ℤ) : (twistAb R n).H' 0 ⊤ ≃+ P1Cech.H0 R R n :=
  (H'congr R (twistAb R n) 0 (P1_cover R).symm).trans
    ((H0_union_equiv (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R)).trans
      (actualH0Equiv R n))

/-- **`H¹(ℙ¹_R, O(n)) ≃+ P1Cech.H1 R R n`**, for Mathlib's derived-functor sheaf cohomology.
The proof uses Mayer–Vietoris for `ℙ¹ = U₀ ∪ U₁` and the affine vanishing theorems
`P1Twist_H1_U₀_eq_zero` and `P1Twist_H1_U₁_eq_zero`. -/
def P1Twist_sheafH1_equiv (n : ℤ) : (twistAb R n).H' 1 ⊤ ≃+ P1Cech.H1 R R n :=
  (H'congr R (twistAb R n) 1 (P1_cover R).symm).trans
    ((H1_union_equiv (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R)
      (P1Twist_H1_U₀_eq_zero R n) (P1Twist_H1_U₁_eq_zero R n)).trans
      (actualH1Equiv R n))

end ArithCoh.P1Geom
