module

public import FaltingsRRCechCohomologyCompatibility
public import RequestProject.PNCohomology.PNH0
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/

/-!
# Categorical homology of the existing full Čech complex

This small comparison identifies the categorical homology of the actual full
base-linear complex with the already proved cycle/boundary quotient and actual
sheaf cohomology. It makes no amplitude, derived-duality or finite-model claim.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SheafCoh
  ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
  {R : Type} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (O : OpenSys X ι)

/-- The three consecutive actual Čech terms and differentials. -/
def fullCechShortComplex (m : ℕ) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (concentratedDifferential (baseCechSystem ρ O) (m + 1))
    (concentratedDifferential (baseCechSystem ρ O) (m + 2)) (by
      apply LinearMap.ext
      intro c
      exact Subtype.ext ((baseCechSystem ρ O).d_d c.val))

/-- No change to the differential or its signs occurs in this comparison. -/
def fullCechShortComplexIso (m : ℕ) :
    (sheafCechComplex ρ O).sc' m (m + 1) (m + 2) ≅ fullCechShortComplex ρ O m := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [HomologicalComplex.sc', sheafCechComplex, systemCechComplex,
      fullCechShortComplex, CochainComplex.of, Nat.add_assoc]
  · simp [HomologicalComplex.sc', sheafCechComplex, systemCechComplex,
      fullCechShortComplex, CochainComplex.of, Nat.add_assoc]

/-- Categorical homology is the actual quotient of cycles by boundaries. -/
def fullCechPositiveHomologyQuotient (m : ℕ) :
    (sheafCechComplex ρ O).homology (m + 1) ≃ₗ[R]
      (baseCechCycles ρ O (m + 2) ⧸ LinearMap.range (baseCechBoundary ρ O (m + 1))) :=
  ((sheafCechComplex ρ O).homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (fullCechShortComplexIso ρ O m) ≪≫
    (fullCechShortComplex ρ O m).moduleCatHomologyIso).toLinearEquiv

variable [EnoughInjectives (Sh X)] [HasExt.{0} (Sh X)]
  (hcov : O.O ∅ ≤ ⨆ i, O.O {i})
  (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))

/-- The comparison retains the canonical base action in every positive degree. -/
def fullCechPositiveHomologyEquiv (m : ℕ) :
    (sheafCechComplex ρ O).homology (m + 1) ≃ₗ[R] RH ρ (m + 1) (O.O ∅) :=
  (fullCechPositiveHomologyQuotient ρ O m).trans
    (baseCechCohomologyEquiv ρ O hcov hacyc m)

/-- In degree zero there is no incoming boundary, so categorical homology
is the actual module of singleton cocycles. -/
def fullCechZeroHomologyCycles :
    (sheafCechComplex ρ O).homology 0 ≃ₗ[R] baseCechCycles ρ O 1 := by
  let e := ((asIso ((sheafCechComplex ρ O).homologyπ 0)).symm ≪≫
    (sheafCechComplex ρ O).cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    ((sheafCechComplex ρ O).sc' 0 0 1).moduleCatCyclesIso).toLinearEquiv
  refine e.trans (LinearEquiv.ofEq _ _ ?_)
  change LinearMap.ker ((sheafCechComplex ρ O).d 0 1).hom =
    LinearMap.ker (concentratedDifferential (baseCechSystem ρ O) 1)
  simp [sheafCechComplex, systemCechComplex, CochainComplex.of]

/-- The actual augmentation cochain, retaining its canonical base action. -/
def fullCechAugmentationCochain :
    RSec ρ (O.O ∅) →ₗ[R] (baseCechSystem ρ O).Cochain where
  toFun := at0 F O
  map_add' := at0_add F O
  map_smul' r s := by
    change at0 F O ((ρ.act r).val.app (op (O.O ∅)) s) =
      mapCochain (ρ.act r) O (at0 F O s)
    exact at0_map F O (ρ.act r) s

/-- Restrictions of a genuine section are an actual singleton cocycle. -/
def fullCechSectionCocycle : RSec ρ (O.O ∅) →ₗ[R] baseCechCycles ρ O 1 where
  toFun s := ⟨⟨(baseCechSystem ρ O).d (fullCechAugmentationCochain ρ O s),
    (at0_conc F O s).d⟩, by
      apply Subtype.ext
      exact (baseCechSystem ρ O).d_d _⟩
  map_add' s t := by
    apply Subtype.ext
    apply Subtype.ext
    change (baseCechSystem ρ O).d (fullCechAugmentationCochain ρ O (s + t)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r s := by
    apply Subtype.ext
    apply Subtype.ext
    change (baseCechSystem ρ O).d (fullCechAugmentationCochain ρ O (r • s)) = _
    rw [map_smul, map_smul]
    rfl

include hcov in
theorem fullCechSectionCocycle_bijective : Function.Bijective (fullCechSectionCocycle ρ O) := by
  constructor
  · intro s t h
    apply sub_eq_zero.mp
    apply at0_eq_zero hcov (s - t)
    have hz : fullCechSectionCocycle ρ O (s - t) = 0 := by rw [map_sub, h, sub_self]
    exact congrArg (fun c : baseCechCycles ρ O 1 => c.val.val) hz
  · intro c
    obtain ⟨s, hs⟩ := exists_at0 hcov c.val.val c.val.property (baseCechCycles_closed ρ O c)
    exact ⟨s, Subtype.ext (Subtype.ext hs)⟩

/-- The sheaf axiom is the degree-zero comparison, as an actual linear map. -/
def fullCechSectionsEquiv : RSec ρ (O.O ∅) ≃ₗ[R] baseCechCycles ρ O 1 :=
  LinearEquiv.ofBijective (fullCechSectionCocycle ρ O)
    (fullCechSectionCocycle_bijective ρ O hcov)

/-- The existing H⁰-to-sections map respects the same scalar action. -/
def fullCechH0Sections (U : Opens X) : RH ρ 0 U ≃ₗ[R] RSec ρ U :=
  { H0AddEquiv F U with
    map_smul' := fun r x => H0AddEquiv_comp_mk₀ U x (ρ.act r) }

/-- Categorical degree-zero homology equals actual sheaf H⁰. -/
def fullCechZeroHomologyEquiv :
    (sheafCechComplex ρ O).homology 0 ≃ₗ[R] RH ρ 0 (O.O ∅) :=
  (fullCechZeroHomologyCycles ρ O).trans
    ((fullCechSectionsEquiv ρ O hcov).symm.trans (fullCechH0Sections ρ (O.O ∅)).symm)

end ArithCoh.SerreLambda
