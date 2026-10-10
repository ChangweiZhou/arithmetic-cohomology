module

public import RequestProject.Mumford.DoubleCechInjectiveTotal
public import RequestProject.Mumford.DoubleCechExtAcyclic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The actual double Čech class in abelian sheaf cohomology

The resolution stages and epimorphisms are produced from the original
rectangle free sheaves. Positive cohomology is computed by the original
signed total boundaries once the rectangle cohomology vanishes.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Finset
open ArithCoh.SheafCoh ArithCoh.SheafCech

namespace ArithCoh.Mumford.DoubleCechExtComparison

open DoubleCechFreeResolution DoubleCechAugmented DoubleCechExtAcyclic

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)
  [EnoughInjectives (CechRes.Sh X)]
  (hO : O.O ∅ ≤ ⨆ i, O.O {i}) (hV : V.O ∅ ≤ ⨆ j, V.O {j})

/-- A genuine morphism cocycle gives its iterated extension class. The
augmented degree-zero term is already the original free global sheaf. -/
def classHom (F : CechRes.Sh X) (m : ℕ)
    (c : freeTotal O V (m + 1) ⟶ F)
    (hc : totalBoundary O V (m + 1) ≫ c = 0) :
    F.H' (m + 1) (rectangle O V ∅ ∅) :=
  ExtRes.extMap (K O V) (d O V) (d_d O V)
    (DoubleCechInjectiveTotal.epi_π O V hO hV) m c hc

theorem classHom_add (F : CechRes.Sh X) (m : ℕ)
    (c c' : freeTotal O V (m + 1) ⟶ F)
    (hc : totalBoundary O V (m + 1) ≫ c = 0)
    (hc' : totalBoundary O V (m + 1) ≫ c' = 0) :
    classHom O V hO hV F m (c + c')
      (by rw [Preadditive.comp_add, hc, hc', add_zero]) =
      classHom O V hO hV F m c hc + classHom O V hO hV F m c' hc' :=
  ExtRes.extMap_add _ _ _ _ _ _ _ _ _

/-- Naturality is actual postcomposition of the free-sheaf morphism. -/
theorem classHom_comp (F G : CechRes.Sh X) (f : F ⟶ G) (m : ℕ)
    (c : freeTotal O V (m + 1) ⟶ F)
    (hc : totalBoundary O V (m + 1) ≫ c = 0) :
    classHom O V hO hV G m (c ≫ f)
      (by rw [← Category.assoc, hc, zero_comp]) =
      H'map f (m + 1) (rectangle O V ∅ ∅) (classHom O V hO hV F m c hc) := by
  exact ExtRes.extMap_comp _ _ _ _ _ _ _ _

variable (F : CechRes.Sh X)
  (hacyc : ∀ (I : Finset ι) (J : Finset κ), I.Nonempty → J.Nonempty →
    ∀ j, 0 < j → Subsingleton (F.H' j (rectangle O V I J)))

include hacyc in
/-- Every actual higher sheaf class is represented by the original free total. -/
theorem classHom_surjective (m : ℕ)
    (x : F.H' (m + 1) (rectangle O V ∅ ∅)) :
    ∃ (c : freeTotal O V (m + 1) ⟶ F)
      (hc : totalBoundary O V (m + 1) ≫ c = 0), classHom O V hO hV F m c hc = x :=
  ExtRes.extMap_surjective (K O V) (d O V) (d_d O V)
    (DoubleCechInjectiveTotal.epi_π O V hO hV)
    (freeTotal_ext_acyclic O V F hacyc) m x

include hacyc in
/-- A class vanishes precisely for an original signed total coboundary. -/
theorem classHom_eq_zero_iff (m : ℕ)
    (c : freeTotal O V (m + 1) ⟶ F)
    (hc : totalBoundary O V (m + 1) ≫ c = 0) :
    classHom O V hO hV F m c hc = 0 ↔
      ∃ b : freeTotal O V m ⟶ F, c = totalBoundary O V m ≫ b :=
  ExtRes.extMap_eq_zero_iff (K O V) (d O V) (d_d O V)
    (DoubleCechInjectiveTotal.epi_π O V hO hV)
    (freeTotal_ext_acyclic O V F hacyc) m c hc

/-- The actual morphism differential, with its canonical integer linearity. -/
def coefficientDifferential (n : ℕ) :
    (freeTotal O V n ⟶ F) →ₗ[ℤ] (freeTotal O V (n + 1) ⟶ F) :=
  (DoubleCechInjectiveTotal.totalCoboundary O V F n).toIntLinearMap

abbrev cycles (n : ℕ) := LinearMap.ker (coefficientDifferential O V F n)

/-- A genuine global free-sheaf morphism restricts to an original degree-zero cycle. -/
def zeroRestriction : (CechRes.fy (rectangle O V ∅ ∅) ⟶ F) →ₗ[ℤ] cycles O V F 0 :=
  AddMonoidHom.toIntLinearMap
    { toFun g := ⟨augmentation O V ≫ g, by
        change totalBoundary O V 0 ≫ (augmentation O V ≫ g) = 0
        rw [← Category.assoc, augmentation_condition, zero_comp]⟩
      map_zero' := Subtype.ext comp_zero
      map_add' g h := by
        apply Subtype.ext
        change augmentation O V ≫ (g + h) = augmentation O V ≫ g + augmentation O V ≫ h
        rw [Preadditive.comp_add] }

include hO hV in
/-- Degree-zero descent follows from the actual first two kernel-stage
epimorphisms, for every coefficient sheaf. -/
theorem zeroRestriction_bijective : Function.Bijective (zeroRestriction O V F) := by
  constructor
  · intro g h he
    haveI : Epi (augmentation O V) := DoubleCechInjectiveTotal.epi_π O V hO hV 0
    exact (cancel_epi (augmentation O V)).mp (congrArg Subtype.val he)
  · intro c
    have hi : ExtRes.ι (K O V) (d O V) (d_d O V) 0 ≫ c.val = 0 := by
      haveI := DoubleCechInjectiveTotal.epi_π O V hO hV 1
      apply (cancel_epi (ExtRes.π (K O V) (d O V) (d_d O V) 1)).mp
      rw [← Category.assoc, ExtRes.π_ι, comp_zero]
      exact c.property
    refine ⟨ExtRes.lift (K O V) (d O V) (d_d O V)
      (DoubleCechInjectiveTotal.epi_π O V hO hV) 0 c.val hi, ?_⟩
    apply Subtype.ext
    exact ExtRes.π_lift (K O V) (d O V) (d_d O V)
      (DoubleCechInjectiveTotal.epi_π O V hO hV) 0 c.val hi

/-- The original degree-zero cycles give the original `Ext⁰` sheaf cohomology. -/
def zeroCohomologyEquiv : cycles O V F 0 ≃ₗ[ℤ] F.H' 0 (rectangle O V ∅ ∅) :=
  (LinearEquiv.ofBijective (zeroRestriction O V F)
    (zeroRestriction_bijective O V hO hV F)).symm.trans
      Ext.addEquiv₀.symm.toIntLinearEquiv

theorem zeroCohomologyEquiv_restriction
    (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F) :
    zeroCohomologyEquiv O V hO hV F (zeroRestriction O V F g) = Ext.mk₀ g := by
  simp only [zeroCohomologyEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_symm_apply_apply]
  rfl

/-- Actual postcomposition preserves the original cycle equation. -/
def cyclePostcomp (G : CechRes.Sh X) (f : F ⟶ G) (n : ℕ) :
    cycles O V F n →+ cycles O V G n where
  toFun c := ⟨c.val ≫ f, by
    change totalBoundary O V n ≫ (c.val ≫ f) = 0
    rw [← Category.assoc, show totalBoundary O V n ≫ c.val = 0 from c.property, zero_comp]⟩
  map_zero' := Subtype.ext zero_comp
  map_add' c c' := by
    apply Subtype.ext
    change (c.val + c'.val) ≫ f = c.val ≫ f + c'.val ≫ f
    rw [Preadditive.add_comp]

theorem zeroRestriction_comp (G : CechRes.Sh X) (f : F ⟶ G)
    (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F) :
    zeroRestriction O V G (g ≫ f) =
      cyclePostcomp O V F G f 0 (zeroRestriction O V F g) := by
  apply Subtype.ext
  exact (Category.assoc _ _ _).symm

/-- The degree-zero comparison is natural for the genuine coefficient map. -/
theorem zeroCohomologyEquiv_comp (G : CechRes.Sh X) (f : F ⟶ G)
    (c : cycles O V F 0) :
    zeroCohomologyEquiv O V hO hV G (cyclePostcomp O V F G f 0 c) =
      H'map f 0 (rectangle O V ∅ ∅) (zeroCohomologyEquiv O V hO hV F c) := by
  obtain ⟨g, rfl⟩ := (zeroRestriction_bijective O V hO hV F).2 c
  rw [← zeroRestriction_comp, zeroCohomologyEquiv_restriction,
    zeroCohomologyEquiv_restriction, H'map_apply, Ext.mk₀_comp_mk₀]

/-- The boundary map lands in actual cycles by the original chain equation. -/
def boundary (n : ℕ) : (freeTotal O V n ⟶ F) →ₗ[ℤ] cycles O V F (n + 1) where
  toFun b := ⟨coefficientDifferential O V F n b,
    DoubleCechInjectiveTotal.totalCoboundary_squared O V F n b⟩
  map_add' b c := Subtype.ext ((coefficientDifferential O V F n).map_add b c)
  map_smul' r b := Subtype.ext ((coefficientDifferential O V F n).map_smul r b)

/-- The class map on original cycles; the coefficient action here is canonical ℤ. -/
def classLinearMap (m : ℕ) :
    cycles O V F (m + 1) →ₗ[ℤ] F.H' (m + 1) (rectangle O V ∅ ∅) :=
  AddMonoidHom.toIntLinearMap
    { toFun c := classHom O V hO hV F m c.val c.property
      map_zero' := (classHom_eq_zero_iff O V hO hV F hacyc m 0 (by simp)).2
        ⟨0, by simp⟩
      map_add' c c' := classHom_add O V hO hV F m c.val c'.val c.property c'.property }

theorem classLinearMap_surjective (m : ℕ) :
    Function.Surjective (classLinearMap O V hO hV F hacyc m) := by
  intro x
  obtain ⟨c, hc, hcx⟩ := classHom_surjective O V hO hV F hacyc m x
  exact ⟨⟨c, hc⟩, hcx⟩

theorem classLinearMap_ker (m : ℕ) :
    LinearMap.ker (classLinearMap O V hO hV F hacyc m) =
      LinearMap.range (boundary O V F m) := by
  ext c
  rw [LinearMap.mem_ker]
  change classHom O V hO hV F m c.val c.property = 0 ↔ _
  rw [classHom_eq_zero_iff O V hO hV F hacyc]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

/-- Actual positive-degree double Čech cohomology equals the original
abelian sheaf cohomology, through the genuine iterated extension class. -/
def cohomologyEquiv (m : ℕ) :
    (cycles O V F (m + 1) ⧸ LinearMap.range (boundary O V F m)) ≃ₗ[ℤ]
      F.H' (m + 1) (rectangle O V ∅ ∅) :=
  (Submodule.quotEquivOfEq _ _ (classLinearMap_ker O V hO hV F hacyc m).symm).trans
    ((classLinearMap O V hO hV F hacyc m).quotKerEquivOfSurjective
      (classLinearMap_surjective O V hO hV F hacyc m))

theorem cohomologyEquiv_mk (m : ℕ) (c : cycles O V F (m + 1)) :
    cohomologyEquiv O V hO hV F hacyc m (Submodule.Quotient.mk c) =
      classHom O V hO hV F m c.val c.property := by
  simp only [cohomologyEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end ArithCoh.Mumford.DoubleCechExtComparison
